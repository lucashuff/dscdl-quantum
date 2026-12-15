"""Read a stock Lean 4.35 NDJSON export and recompute axiom dependencies.

This is a dependency check, not a proof checker. It uses neither Lean's
environment nor its stored axiom summaries. See reports/AXIOMS.md for
replay commands. For the exporter format see LeanExport/Basic.lean in
the pinned Lean source distribution. Python 3.10+, standard library only.
"""
from __future__ import annotations
from array import array
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parents[1]
AXIOMS = ("Classical.choice", "Quot.sound", "propext")


def require(test, issue):
    if not test:
        raise ValueError(issue)


def parse(stream):
    # Positive entries are one plus an expression index. Negative entries
    # are constant name ids with reversed sign. Zero is padding.
    names = [()]
    expr = array("i")
    marks = array("I")
    graph = {}
    kinds = {}
    h = sha256()
    levels = 1
    seen_names = set()

    def node(a=0,b=0,c=0):
        expr.extend((a,b,c))
        marks.append(0)

    def decl(kind,d):
        key = d["name"]
        require(0 < key < len(names) and key not in graph, "unknown or repeated declaration")
        require(names[key] not in seen_names,"duplicate kernel name")
        seen_names.add(names[key])
        require(not d.get("isUnsafe",False) and d.get("safety","safe") == "safe",
                "non-safe declaration "+str(names[key]))
        kinds[key] = kind
        refs = set()
        graph[key] = refs
        todo = [d["type"]+1]
        if kind in ("def","thm","opaque"):
            todo.append(d["value"]+1)
        elif kind == "types":
            refs.update(d["ctors"])
        elif kind == "ctors":
            refs.add(d["induct"])
        elif kind == "recs":
            refs.update(d["all"])
            for rule in d["rules"]:
                refs.add(rule["ctor"])
                todo.append(rule["rhs"]+1)
        # The name index stamps this walk. Other declarations may share
        # subterms. In particular a proof body counts even when opaque.
        while todo:
            p = todo.pop()
            if p < 0:
                refs.add(-p)
            elif p and marks[p-1] != key:
                marks[p-1] = key
                start = 3*(p-1)
                for i in range(start,start+3):
                    if expr[i]:
                        todo.append(expr[i])

    for line_num,line in enumerate(stream,1):
        h.update(line)
        obj=json.loads(line)
        if line_num==1:
            meta=obj["meta"]
            require(meta["format"]["version"]=="3.1.0","unexpected export format")
            require(meta["lean"]["version"]=="4.35.0","unexpected Lean version")
            print("Export metadata",meta)
        elif "in" in obj:
            require(obj["in"]==len(names),"out of order name")
            if "str" in obj:
                info = obj["str"]
                last = info["str"]
            else:
                info = obj["num"]
                last = info["i"]
            names.append(names[info["pre"]] + (last,))
        elif "il" in obj:
            require(obj["il"]==levels,"out of order universe level")
            levels += 1
        elif "ie" in obj:
            require(obj.pop("ie")==len(marks),"out of order expression")
            ((k,v),)=obj.items()
            if k in ("bvar","sort","natVal","strVal"):
                node()
            elif k=="app":
                node(v["fn"]+1,v["arg"]+1)
            elif k in ("lam","forallE"):
                node(v["type"]+1,v["body"]+1)
            elif k=="letE":
                node(v["type"]+1,v["value"]+1,v["body"]+1)
            elif k=="const":
                node(-v["name"])
            elif k=="proj":
                node(-v["typeName"],v["struct"]+1)
            elif k=="mdata":
                node(v["expr"]+1)
            else:
                raise ValueError("unknown expression variant "+k)
        else:
            ((k,v),)=obj.items()
            if k=="inductive":
                for group in ("types","ctors","recs"):
                    for rec in v[group]:
                        decl(group,rec)
            elif k in ("axiom","quot","def","thm","opaque"):
                decl(k,v)
            else:
                raise ValueError("unknown declaration variant "+k)

    require(all(link in graph for deps in graph.values() for link in deps),
            "a referenced declaration is missing")
    print("Export SHA-256",h.hexdigest())
    print(len(marks),"expressions,",len(graph),"declarations",dict(sorted(Counter(kinds.values()).items())))
    return names,kinds,graph

def reach(graph, start):
    seen = set()
    stack = [start]
    while stack:
        key=stack.pop()
        if key not in seen:
            seen.add(key)
            stack.extend(graph[key])
    return seen


def inspect(path):
    with path.open("rb") as f:
        names,kinds,graph = parse(f)
    full = {names[k]:k for k in graph}

    def key(s):
        return full[tuple(s.split("."))]

    axioms = {k for k,v in kinds.items() if v=="axiom"}
    require(axioms=={key(a) for a in AXIOMS}, "unexpected exported axiom set")
    print("Axioms",", ".join(AXIOMS))
    reverse = defaultdict(set)
    for n,deps in graph.items():
        for d in deps:
            reverse[d].add(n)
    # Reverse reachability handles cycles in inductive blocks.
    depends = {a:reach(reverse,key(a)) for a in AXIOMS}
    inventory = (HERE/"reports"/"DECLARATIONS.tsv").read_text(encoding="utf-8").splitlines()
    printed = (HERE/"lean"/"Audit.lean").read_text(encoding="utf-8").splitlines()
    targets = [l.split()[2] for l in printed if l.startswith("#print axioms ")]
    require(len(targets)==len(set(targets))==367, "unexpected target list")
    expected = {}
    for row in inventory[1:]:
        mod,num,kind,n,ax=row.split("\t")
        require(n not in expected, "duplicate inventory entry")
        expected[n] = {"theorem":"thm","lemma":"thm","inductive":"types",
                       "structure":"types","abbrev":"def","def":"def"}[kind]
        k=key(n)
        require(kinds[k]==expected[n], "wrong declaration kind for "+n)
        actual = ",".join(a for a in AXIOMS if k in depends[a]) or "none"
        require(actual==ax, "axiom list differs for "+n+": "+actual)
    require(set(expected)==set(targets),"inventory and roots disagree")
    print("All",len(targets),"declaration kinds and axiom lists agree.")

    # Check that three routes use different proof terms as intended.
    tiles = "BoundGame.tiles_perfect"
    exists = "BoundGame.exists_ppt_perfect"
    support = "PPTGame.Quantitative.explicit_bound_entanglement"
    selection = "PPTGame.SelectionGame.selection_bound_entanglement"
    exact = "PPTGame.SelectionGame.exact_classical"
    formula = "PPTGame.Direct.formula_perfect"
    direct = "PPTGame.Direct.direct_separation"
    for root in (tiles,exists,"PPTGame.tiles_strategy","PPTGame.exists_ppt_strategy",
                 "PPTGame.perfect_bound_entanglement",support,selection,exact,formula,direct):
        deps=reach(graph,key(root))
        ancestors = [s for s in (tiles,exists,support,selection,exact)
                     if s!=root and key(s) in deps]
        inherited=sum(1 for n in targets if n.startswith("BoundGame.") and key(n) in deps)
        print(root,len(deps),"reachable,",inherited,"named inherited declarations")
        if ancestors:
            print("  Designated antecedents",", ".join(ancestors))
        if root in (selection,exact,formula,direct):
            require(not ancestors, "unexpected route for "+root)
        if root in (formula,direct):
            for instance in ("BoundGame.cover","BoundGame.activate",
                             "PPTGame.Quantitative.split_at_121","PPTGame.SelectionGame.measurements",
                             "PPTGame.SelectionGame.of_assignment"):
                require(key(instance) not in deps,"unexpected grouping dependence on "+instance)
            for instance in ("PPTGame.Direct.telescope","PPTGame.Direct.report_cone",
                             "PPTGame.Direct.report_sum","PPTGame.Direct.entries","PPTGame.Direct.povm",
                             "PPTGame.Quantitative.reciprocal_bound","BoundGame.corners"):
                require(key(instance) in deps,"missing formula dependence on "+instance)
            if root==direct:
                require(key(formula) in deps and key("PPTGame.separable_bound") in deps,
                        "the concrete score proof is missing")
        if root==exact:
            require(key("PPTGame.density") not in deps,"classical lower strategy uses a state")
        if root==selection:
            require(key("PPTGame.SelectionGame.measurements") in deps,"missing measurements")
            require(key("PPTGame.SelectionGame.randomized") in deps,"missing randomized bound")
        if root=="PPTGame.tiles_strategy":
            require(key(tiles) in deps,"qualitative Tiles proof not used")
        if root=="PPTGame.exists_ppt_strategy":
            require(key(exists) in deps,"qualitative existence proof not used")


if __name__=="__main__":
    if len(sys.argv)!=2:
        sys.exit("Usage: python export_audit.py path-to-export.ndjson")
    inspect(Path(sys.argv[1]))
