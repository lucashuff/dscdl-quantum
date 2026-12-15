"""Match the proof sources, declaration inventory and stock Lean audit output.

Run without arguments for a static check. Optionally pass the UTF-8 text
captured from "lake env lean Audit.lean" and "lake env lean Closure.lean".
This script never invokes Lean. A static pass alone cannot certify a proof.
"""
from __future__ import annotations
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
EXPECTED = {
    "BoundGame": "61e21ce8d9b30aa6dd11fe357446f60bf3a2d447f5b8fb86c0edc50b13c76725",
    "PPTGame": "2518a566a7b2c62ceec637ff22961ee0191a4aa7a5ed7c71e701c75ec6c9532f",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PRIMARY = {
    "BoundGame.tiles_perfect",
    "BoundGame.exists_ppt_perfect",
    "PPTGame.tiles_strategy",
    "PPTGame.exists_ppt_strategy",
    "PPTGame.perfect_bound_entanglement",
    "PPTGame.Quantitative.explicit_bound_entanglement",
    "PPTGame.SelectionGame.selection_bound_entanglement",
    "PPTGame.SelectionGame.exact_classical",
    "PPTGame.SelectionGame.deletion",
    "PPTGame.Direct.formula_perfect",
    "PPTGame.Direct.direct_separation",
    "PPTGame.Direct.formula_probability",
}
# This is a conservative source scan for these two files, not a Lean parser.
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|partial\s+def|native_decide|run_tac|run_cmd|"
    r"implemented_by|implementedBy|extern|opaque|ofReduceBool|ofReduceNat|"
    r"trustCompiler|evalExpr|addDecl|elab|syntax|macro|initialize|builtin_initialize|"
    r"axiom_ext|term_elab)\b|#(eval|reduce|compile)\b"
)
DECL = re.compile(r"^(theorem|lemma|def|abbrev|inductive|structure)\s+([\w.']+)")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def declaration_list():
    rows = []
    for mod, expected in EXPECTED.items():
        f = LEAN / (mod+".lean")
        data = f.read_bytes()
        require(sha256(data).hexdigest() == expected, "modified proof module " + mod)
        text = data.decode("utf-8-sig")
        require(not re.search(r"[\u202a-\u202e\u2066-\u2069\u200b-\u200f]", text),
                "review formatting controls")
        # Both modules have ordinary, non-nested comments, no syntax extensions,
        # and no string literals. Scan only code. One docstring uses the verb
        # "admit" in an English sentence about rank-one resolutions.
        code = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        require("/-" not in code and "-/" not in code, "review comments")
        m = FORBIDDEN.search(code)
        require(m is None, f"review token in {mod}: {m}")
        ns = []
        for i,l in enumerate(text.splitlines(),1):
            if l.startswith("namespace "):
                ns.append(l.split()[1])
            elif l.startswith("end ") and ns and ns[-1] == l.split()[1]:
                ns.pop()
            elif match := DECL.match(l):
                rows.append((mod, i, match[1], ".".join(ns+[match[2]])))
        require(not ns, "unclosed namespace")
    return rows


def static():
    rows = declaration_list()
    thm = [name for _,_,kind,name in rows if kind in ("theorem","lemma")]
    defs = [name for _,_,kind,name in rows if kind not in ("theorem","lemma")]
    names = defs + thm
    require((len(thm),len(defs),len(set(names))) == (242,125,367), "changed inventory")
    require(PRIMARY <= set(thm), "missing main theorem")
    text = (LEAN / "Audit.lean").read_text(encoding="utf-8-sig")
    directives = [l for l in text.splitlines() if l.startswith("#")]
    expected = (["#print "+n for n in defs]+["#check @"+n for n in thm]+
                ["#print axioms "+n for n in names])
    require(directives == expected, "Audit.lean requests different roots")
    require((LEAN/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
            "unexpected toolchain")
    packages = json.loads((LEAN/"lake-manifest.json").read_text())["packages"]
    require(len(packages)==9 and len({p["name"] for p in packages})==9, "package list")
    for p in packages:
        require(p["type"]=="git" and re.fullmatch("[a-f0-9]{40}",p["rev"]),
                "unlocked package " + p["name"])
    require(next(p["rev"] for p in packages if p["name"]=="mathlib") ==
            "56a005855ea17e0b0958f73ec801ae140b0a1679", "wrong mathlib")
    print("Static checks passed. Two source digests, 242 theorems, 125 other declarations,",
          "367 axiom requests, toolchain and nine Git revisions.")
    return names


def read_clean(path):
    s = path.read_text(encoding="utf-8-sig")
    require("\ufffd" not in s and "\0" not in s, "bad text encoding")
    require(not re.search(r"\b(?:warning|error|panic|uncaught exception):|"
                          r"\b(?:sorryAx|sorry|native_decide|ofReduceBool|ofReduceNat)\b",
                          s, re.IGNORECASE), "diagnostic or forbidden dependency in " + str(path))
    return s


AXIOMS = re.compile(r"^'([A-Za-z0-9_.]+)'\s+(?:does not depend on any axioms|"
                    r"depends on axioms:\s*\[([^\]]*)\])", re.M)


def check_output(path, names):
    source = read_clean(path)
    matches = AXIOMS.findall(source)
    require([n for n,_ in matches] == names, "missing, duplicate or reordered axiom output")
    groups = {}
    for name, ax in matches:
        parts = tuple(sorted(a.strip() for a in ax.split(",") if a.strip()))
        require(set(parts) <= ALLOWED, f"unexpected axiom for {name}: {parts}")
        groups[name] = parts
    for name in sorted(PRIMARY):
        require(set(groups[name]) == ALLOWED, "review change to " + name)
    print("All per-declaration reports matched. Axiom subsets and counts")
    for g,count in sorted(Counter(groups.values()).items()):
        print(count, ", ".join(g) if g else "none")
    return groups


# Verify every printed name as well as the axiom summaries. Lean may hide
# instance arguments and proof fields in this display; see the proof source.
DEF_HEADER = re.compile(r"^(?:@\[[^\]]+\]\s*)?(?:def|structure|inductive|abbrev) ([\w.]+)", re.M)
THM_HEADER = re.compile(r"^@?((?:BoundGame|PPTGame)\.[\w.]+) :", re.M)


def printed(source):
    declarations = source[:AXIOMS.search(source).start()]
    rows = declaration_list()
    defs = [n for _,_,k,n in rows if k not in ("lemma","theorem")]
    thms = [n for _,_,k,n in rows if k in ("lemma","theorem")]
    # The printed Cone inductive lists constructors at column zero. Keep
    # them with its definition, before the first requested theorem type.
    first = next(m.start() for m in THM_HEADER.finditer(declarations) if m[1] == thms[0])
    starts = [*DEF_HEADER.finditer(declarations,0,first), *THM_HEADER.finditer(declarations,first)]
    names = [m[1] for m in starts]
    require(names == defs+thms, "missing, duplicate or reordered definition or theorem type")
    lines = {}
    for i,start in enumerate(starts):
        end = starts[i+1].start() if i+1 < len(starts) else len(declarations)
        body = declarations[start.start():end].rstrip()
        require("..." not in body and "…" not in body, "truncated output for "+start[1])
        if start[1] in thms:
            require("⋯" not in body, "elided theorem type for "+start[1])
        lines[start[1]] = body
    return lines


def check_reports(groups, strings):
    # Canonical line endings for reader platforms. The report contains only
    # the formatted declaration text, no log headers or machine metadata.
    folder = ROOT/"reports"
    table = (folder/"DECLARATIONS.tsv").read_text(encoding="utf-8").splitlines()
    require(table[0]=="module\tline\tkind\tqualified_name\taxioms", "bad inventory header")
    for line,record in zip(table[1:], declaration_list(), strict=True):
        parts = line.split("\t")
        name = record[-1]
        require(parts == [*map(str,record), ",".join(groups[name]) or "none"], "inventory mismatch " + name)
    pretty = (folder/"ELABORATED.md").read_text(encoding="utf-8")
    blocks = re.findall(r"^~~~lean\n(.*?)\n~~~$", pretty, re.M | re.S)
    require(len(blocks)==len(strings), "changed number of declaration extracts")
    for (name, body),block in zip(strings.items(),blocks,strict=True):
        require(block.split()==body.split(), "printed declaration changed at "+name)
    print("Printed definitions, theorem types and per-name dependency inventory agree.")


def check_closure(path):
    s = read_clean(path)
    m = re.search(r"Checked (\d+) roots and a closure of (\d+) constants", s)
    require(m and int(m[2]) >= int(m[1]) >= 367, "no complete module closure result")
    a = re.search(r"Transitive axioms\s*#?\[([^\]]+)\]", s)
    require(a and {x.strip().lstrip(chr(96)) for x in a[1].split(",")} == ALLOWED,
            "unexpected closure result")
    print("Direct traversal reports", m[1], "roots and", m[2], "constants.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("audit_log", type=Path, nargs="?")
    cli.add_argument("closure_log", type=Path, nargs="?")
    opt = cli.parse_args()
    targets = static()
    if opt.audit_log:
        groups = check_output(opt.audit_log, targets)
        check_reports(groups, printed(read_clean(opt.audit_log)))
    if opt.closure_log:
        check_closure(opt.closure_log)
    if not opt.audit_log:
        print("No Lean output supplied. This was only a static source check.")

