"""Offline consistency checks for the review package.

This program does not run Lean. An optional argument is the text saved
from an independent successful execution of lake env lean Audit.lean.
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256
import sys, csv, re, json, codecs

root = Path(__file__).resolve().parent.parent
lean = root / "lean"
data = root / "verification"
allowed = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, *msg):
    if not ok:
        raise ValueError(*msg)

def lines(path):
    return path.read_text(encoding="utf-8").splitlines()

PAPER = "Exact Quantum Capacity of the Qubit Depolarizing Channel at Low Noise.pdf"


def manifest():
    paths = []
    for line in lines(root/"SHA256SUMS"):
        m = re.fullmatch(r"([0-9a-f]{64})  ([-a-zA-Z0-9_./]+|" + re.escape(PAPER) + r")", line)
        require(m, "malformed manifest line", line)
        name = m[2]
        p = PurePosixPath(name)
        require(not p.is_absolute() and ".." not in p.parts and str(p) == name, name)
        target = root / name
        require(target.resolve().is_relative_to(root), "file outside package", name)
        require(sha256(target.read_bytes()).hexdigest() == m[1], "digest mismatch", name)
        paths.append(name)
    require(paths and paths == sorted(set(paths)), "manifest order or duplicates")
    required = {"lean/Audit.lean", "lean/UnitaryCapacity.lean", "lean/lean-toolchain",
                "lean/lake-manifest.json", "lean/lakefile.toml", PAPER,
                "verification/types.txt", "verification/axioms.txt", "verification/review.py"}
    require(required <= set(paths), "missing core items")
    require({p.name for p in (lean/"UnitaryCapacity").glob("*.lean")} ==
            {PurePosixPath(p).name for p in paths if p.startswith("lean/UnitaryCapacity/")},
            "different Lean source files")
    print("Manifest digests checked", len(paths))

def pins():
    require(lines(lean/"lean-toolchain") == ["leanprover/lean4:v4.35.0"], "toolchain")
    packages = json.loads((lean/"lake-manifest.json").read_text(encoding="utf8"))["packages"]
    for entry in packages:
        require(entry["type"] == "git" and entry["url"].startswith("https://")
                and re.fullmatch("[0-9a-f]{40}",entry["rev"]), "pin", entry["name"])
    rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"
    require([p["rev"] for p in packages if p["name"]=="mathlib"] == [rev], "mathlib pin")
    print("Pinned public dependencies", len(packages))

def inventory():
    rows = list(csv.DictReader(lines(data/"declarations.tsv"),delimiter="\t"))
    names = [r["name"] for r in rows]
    require(names and len(set(names)) == len(names), "declaration duplicates")
    audit = lines(lean/"Audit.lean")
    for prefix in ("#check ", "#print axioms "):
        require([l[len(prefix):] for l in audit if l.startswith(prefix)] == names, prefix)
    source = {p.stem:lines(p) for p in (lean/"UnitaryCapacity").glob("*.lean")}
    present = set()
    for row in rows:
        m = row["module"]
        line = source[m][int(row["line"])-1]
        kind = row["kind"]
        key = row["name"].rsplit(".",1)[1]
        if kind == "constructor":
            require(line.startswith("structure ") and key=="mk", "constructor",line)
        elif kind == "projection":
            require(line.strip().lstrip("[").startswith(key+" :"), "projection",line)
        else:
            pat = r"^(?:noncomputable |protected )?"+kind+r"\s+(\S+)"
            hit = re.match(pat,line)
            require(hit and hit[1].split(".")[-1] == key, "source",row,line)
            present.add((m,int(row["line"])))
    discovered = {(m,i) for m,raw in source.items() for i,s in enumerate(raw,1)
                  if re.match(r"^(?:noncomputable |protected )?(?:lemma|theorem|def|abbrev|structure|inductive) ",s)}
    require(discovered==present,"source line mismatch",discovered^present)
    agg = lines(lean/"UnitaryCapacity.lean")
    public = [s.removeprefix("public import UnitaryCapacity.") for s in agg
              if s.startswith("public import UnitaryCapacity.")]
    require(len(public) == len(set(public)) and set(public) == set(source),"aggregate imports")
    edges = set()
    for m,raw in source.items():
        for line in raw:
            if line.startswith("public import UnitaryCapacity."):
                dep = line.rsplit(".",1)[1]
                require(dep in source and public.index(dep)<public.index(m), "import",m,dep)
                edges.add((m,dep))
        edges.add(("UnitaryCapacity",m))
    require("import UnitaryCapacity" in audit, "audit import")
    edges.add(("Audit","UnitaryCapacity"))
    graph = [tuple(s.split("\t")) for s in lines(data/"graph.tsv")[1:]]
    require(set(graph)==edges and len(graph)==len(edges),"graph")
    print("Source modules", len(source), "local edges", len(graph))
    print("Declarations", len(rows), "theorems and lemmas",
          sum(row["kind"] in ("theorem","lemma") for row in rows))
    return names

def supplied(names):
    info = lines(data/"axioms.txt")[1:]
    require(len(info)==len(names),"axiom table length")
    axioms = {}
    for name,row in zip(names,info):
        key, values = row.split("\t")
        a = [] if values=="(none)" else values.split(", ")
        require(key==name and set(a)<=allowed and sorted(set(a))==a,"axiom list",key,a)
        axioms[key]=a
    types = (data/"types.txt").read_text(encoding="utf-8").strip().split("\n\n")
    require(len(types)==len(names),"type list length")
    for n,ty in zip(names,types):
        require(re.match(re.escape(n)+r"(?:\s|\.{1}\{|$)",ty), "type heading",n)
    print("Checked supplied type headings and allowed axiom lists",len(types))
    return types,axioms

def independent(path,names,types,axioms):
    b = path.read_bytes()
    enc = "utf-16" if b.startswith((codecs.BOM_UTF16_LE,codecs.BOM_UTF16_BE)) else "utf-8-sig"
    raw = re.sub(r"\x1B\[[0-9;]*[a-zA-Z]", "", b.decode(enc)).replace("\r\n","\n")
    pat = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", re.M)
    hits = list(pat.finditer(raw))
    require([m[1] for m in hits]==names, "audit name list")
    pos=0
    for m,ty in zip(hits,types):
        name=m[1]
        a=sorted(x.strip() for x in (m[2] or "").split(",") if x.strip())
        require(a==axioms[name], "different axiom list",name,a)
        require(raw[pos:m.start()].split()==ty.split(), "type output differs",name)
        pos=m.end()
    require(not raw[pos:].strip(),"unexpected trailing diagnostics")
    print("Independent transcript matches, ignoring whitespace",len(hits))

if __name__=="__main__":
    require(len(sys.argv) in (1,2),"optional argument is the audit transcript path")
    manifest()
    pins()
    names=inventory()
    types,axs=supplied(names)
    if len(sys.argv)==2:
        independent(Path(sys.argv[1]),names,types,axs)
    print("Consistency checks complete. Read the statements and run Lean separately.")
