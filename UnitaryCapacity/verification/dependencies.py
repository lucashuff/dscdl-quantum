"""Query the mathematical dependencies extracted from a Lean proof export.

python -I -B verification/dependencies.py
python -I -B verification/dependencies.py DiamondResult.unitary
python -I -B verification/dependencies.py DiamondResult.unitary Binary.comparison
"""
from pathlib import Path
from collections import deque
import csv
import sys

# A redirected Windows console can use a legacy code page. Lean
# identifiers such as Q₁ must survive in saved dependency reports.
if hasattr(sys.stdout, "reconfigure") and not sys.stdout.isatty():
    sys.stdout.reconfigure(encoding="utf-8")

data = Path(__file__).resolve().parent
prefix = "UnitaryCapacity."
examples = [
    "Binary.comparison", "Frames.finite_criterion", "Pauli.theta_psd",
    "Additivity.heterogeneous", "Strong.exponential", "IID.single_letter",
    "DiamondResult.unitary", "PauliOperational.exact_capacity",
    "Mixed.exact_capacity", "BoundedMixed.estimates",
    "OperatorCriterion.comparison", "DirectMap.unitary",
    "DirectProducts.unitary", "DirectPauli.exact_capacity",
]

def read_table(name):
    with (data / name).open("r", encoding="utf-8", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")

def load():
    entries = {r["name"]: r for r in read_table("declarations.tsv")}
    graph = {k: set() for k in entries}
    for r in read_table("proof-edges.tsv"):
        a, b = r["declaration"], r["uses"]
        if a not in graph or b not in graph or b in graph[a] or a == b:
            raise ValueError("Invalid proof edge", a, b)
        graph[a].add(b)
    roots = (data / "proof-roots.txt").read_text(encoding="utf-8").split()
    if len(set(roots)) != len(roots) or set(roots) - graph.keys():
        raise ValueError("Invalid export roots")
    if ancestors(graph, roots).keys() != graph.keys():
        raise ValueError("Export roots do not reach every inventoried declaration")
    return entries, graph, roots

def ancestors(graph, roots):
    parents = {r: None for r in roots}
    queue = deque(sorted(roots))
    while queue:
        a = queue.popleft()
        for b in sorted(graph[a]):
            if b not in parents:
                parents[b] = a
                queue.append(b)
    return parents

def locate(entries, key):
    if key in entries:
        return key
    if prefix + key in entries:
        return prefix + key
    raise KeyError("Check the full name against declarations.tsv", key)

def source(entries, name):
    line = entries[name]
    return name.removeprefix(prefix) + "   " + line["module"] + ".lean:" + line["line"]

def summary(entries, graph, name):
    visited = ancestors(graph, [name])
    theorems = sum(entries[x]["kind"] in ("theorem", "lemma") for x in visited)
    modules = len({entries[x]["module"] for x in visited})
    return f"{len(visited):5} {theorems:5} {modules:5}   {source(entries, name)}"

def main():
    entries, graph, roots = load()
    args = [locate(entries, a) for a in sys.argv[1:]]
    if not args:
        print(len(entries), "declarations covered by", len(roots), "export roots")
        print(sum(map(len, graph.values())), "edges between audited names, including paths through auxiliary names")
        print("Counts include the root. A theorem count includes lemmas.")
        print("  All   Thm  Mods   Source in lean/UnitaryCapacity/")
        for label in examples:
            print(summary(entries, graph, locate(entries, label)))
    elif len(args) == 1:
        start = args[0]
        print("  All   Thm  Mods   Source in lean/UnitaryCapacity/")
        print(summary(entries, graph, start))
        print("First audited dependencies")
        for name in sorted(graph[start]):
            print("  " + source(entries, name))
    elif len(args) == 2:
        a, b = args
        parents = ancestors(graph, [a])
        if b not in parents:
            print("No dependency path in this export.")
            return
        path = []
        while b is not None:
            path.append(b)
            b = parents[b]
        print("One shortest path in the projected dependency graph")
        for name in reversed(path):
            print("  " + source(entries, name))
    else:
        raise SystemExit("Pass zero, one or two names.")

if __name__ == "__main__":
    main()
