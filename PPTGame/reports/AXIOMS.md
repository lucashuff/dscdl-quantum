# Axiom and dependency audit

**Scope as of 13 December 2026.** The two proof modules built in a fresh ordinary Lake package. In the pinned Lean environment the only transitive axioms found were `propext`, `Classical.choice` and `Quot.sound`. These supply propositional extensionality, classical choice and soundness of quotient identification. No application-specific axiom was introduced. All of the endpoints below depend on all three.

| Endpoint | Scope |
|---|---|
| `BoundGame.tiles_perfect` | Rational Tiles certificate at some finite power |
| `BoundGame.exists_ppt_perfect` | Rational abstract existence |
| `PPTGame.tiles_strategy` | Normalized complex positive operators, entanglement, positive power |
| `PPTGame.exists_ppt_strategy` | Abstract complex interpretation |
| `PPTGame.perfect_bound_entanglement` | Qualitative game with a singlet obstruction |
| `PPTGame.Quantitative.explicit_bound_entanglement` | Coloring support game at 964 pairs |
| `PPTGame.SelectionGame.selection_bound_entanglement` | Fixed selection referee and complete operational separation |
| `PPTGame.SelectionGame.exact_classical` | Deterministic tables attaining the upper bound |
| `PPTGame.SelectionGame.deletion` | Deletion of a whole question on either side |
| `PPTGame.Direct.formula_perfect` | The two explicit POVMs, collision zeros, normalization, marginals and perfect scores |
| `PPTGame.Direct.formula_probability` | The full complex trace is a rational in the unit interval |
| `PPTGame.Direct.formula_realizes` | These operators witness the same fixed-game predicate |
| `PPTGame.Direct.direct_separation` | The particular Bell functional of the formula separates from the entire closed separable set |

## Coverage

The [inventory](DECLARATIONS.tsv) gives each source line, spelling, kind and axiom subset. [Printed declarations](ELABORATED.md) and [selected source statements](STATEMENTS.md) allow comparison with the [paper](../paper/Quantum%20Pseudo-Telepathy%20with%20Bound%20Entanglement.pdf). The [semantic review](SEMANTICS.md) and [correspondence](CORRESPONDENCE.md) interpret the quantifiers and record the scope of each theorem.

| Proof module | Explicit theorems | Explicit definitions and types | All module constants |
|---|---:|---:|---:|
| `BoundGame` | 64 | 44 | 195 |
| `PPTGame` | 178 | 81 | 384 |
| Total | 242 | 125 | 579 |

1. [Audit.lean](../lean/Audit.lean) imports the built proof modules, prints each definition or type, checks each named theorem with its implicit arguments exposed, and queries `#print axioms` on all 367 names. There were no missing, duplicate or unexpected requests. The display may suppress proofs of auxiliary fields or infer existential binder types. The source and the printed record are complementary.
2. Each output was compared with the source inventory. Exactly 23 names were axiom-free, 2 used only `Quot.sound`, 9 used `Quot.sound` with `propext`, and 333 used all three. The [comparison script](../checks/audit.py) checks both the per-name record and the actual printed declaration blocks. The four constructors printed inside `BoundGame.Cone` are part of that inductive declaration.
3. [Closure.lean](../lean/Closure.lean) starts with **all** 579 constants listed by the two modules, including generated declarations. It traverses types, bodies and inductive dependencies in the imported kernel environment using `ConstantInfo.getUsedConstantsAsSet`. It reached 44,017 distinct constants. No missing declaration, unsafe dependency or fourth axiom was found. This second test does not read the cached per-theorem axiom summaries.
4. Stock `leanchecker` separately replayed each built module from its imports. Both returned zero and explicitly reported the requested module. This is a replay with Lean's own kernel. Reusing imported libraries leaves a reason to check a standalone term export as well.

## Source checks and trust boundary

The proof files use no custom tactics, macros or source-generation drivers. A conservative scan and source review found no proof placeholders, additional axioms, unsafe code, external or native decision shortcuts, or unchecked numerical oracles. One use of the English verb “admit” is in the comment above the rational decomposition theorem in `PPTGame.lean`. It is not a tactic. The inherited proof ends with two existing axiom queries. The audit drivers add no premises to either proof module.

Ordinary tactics, finite case splits, algebraic normalization, `decide` and `decide +kernel` produce proof terms subject to kernel checking. The explicit heartbeat allowances budget elaboration work. No proof limit is a mathematical assumption. Use of `noncomputable`, notably for real and complex analysis and choosing from finite witnesses, does not skip term checking. The matrix calculations and Classical.choice do not require a Python file, a solver-produced answer or a measurement table as an assumption.

The formal meaning is limited to the displayed predicates and types. In particular the inference from product Kraus maps to the operational LOCC statement is explained in the paper and can also be made using the Horodeckis' theorem. The rank-four classification and the general and Pyramid results are separate paper arguments. None is postulated in Lean.


## Export and cross-check of dependencies

The stock `leanexport` command was given the same 367 names in the order in which the axiom requests appear. The observed format was lean4export 3.1.0, Lean 4.35.0, revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The resulting NDJSON file contained 4,824,468 expression nodes, 44,637 declarations and 277,181,965 bytes. The SHA-256 recorded for this run is `0650b1c940f2972ae9efe75a7039b478a2a62863cac06b3217688f615c87cce3`.

[export_audit.py](../checks/export_audit.py) reads that file as data. For every exported declaration it follows constant occurrences in types, bodies and projection expressions, constructors and eliminators, including recursor reduction rules. Traversing the reverse graph from each axiom computes all of the axiom lists without querying Lean. The declaration kinds and lists agreed on 367 of 367 names. The three axioms cited above were the only axiom declarations in the export. The export includes complete inductive blocks and the graph explicitly includes recursor fields. The closure driver uses a different set of starting points, the module data, and a different dependency traversal. Its aggregate count need not equal the export count.

| Entry point | Reachable declarations including itself | Explicit inherited names among them |
|---|---:|---:|
| `BoundGame.tiles_perfect` | 9,238 | 106 |
| `BoundGame.exists_ppt_perfect` | 9,239 | 107 |
| `PPTGame.tiles_strategy` | 43,168 | 106 |
| `PPTGame.exists_ppt_strategy` | 43,153 | 107 |
| `PPTGame.perfect_bound_entanglement` | 43,274 | 106 |
| `PPTGame.Quantitative.explicit_bound_entanglement` | 43,577 | 73 |
| `PPTGame.SelectionGame.selection_bound_entanglement` | 43,637 | 64 |
| `PPTGame.SelectionGame.exact_classical` | 13,575 | 2 |
| `PPTGame.Direct.formula_perfect` | 39,483 | 49 |
| `PPTGame.Direct.direct_separation` | 39,716 | 53 |

These paths answer several independence questions.

* Each qualitative complex interpretation actually uses its corresponding inherited theorem.
* The selection theorem uses the grouped measurement and the randomized classical bound. It reaches neither inherited existence theorem nor the quantitative support endpoint. The explicit optimal deterministic strategy has no dependency on `PPTGame.density`.
* The two direct proofs use `Direct.telescope`, `report_sum`, `report_cone`, `entries`, `povm`, the reciprocal estimate and `BoundGame.corners`. They do not reach `BoundGame.cover`, `BoundGame.activate`, `Quantitative.split_at_121`, `SelectionGame.of_assignment`, `SelectionGame.measurements` or the earlier selection and support conclusions. The separating theorem uses `formula_perfect` and `separable_bound`. These are distinct arguments for the measurements. They share the four-slot mathematics and much of the operator theory. Counting names does not allocate credit.

The graph check establishes syntactic dependency facts about this export. It cannot typecheck proof terms or independently determine the physical interpretation.

## Same export, several checkers

Each row used the same SHA-256 above and returned exit code zero. The binaries came from the pinned toolchain. The names and invocation conventions follow its bundled checker list. The default and paranoid tools both identify themselves as the default Lean kernel in their output. They are not two unrelated kernel implementations.

| Program | Observation |
|---|---|
| `leanchecker --from-export` | The default kernel accepted the export. |
| `leanchecker-paranoid --from-export` | The paranoid executable accepted it. |
| `nanoda_bin` | Silent successful return, hard error enabled for axioms outside the three-name allowlist. |
| `con-ron` | Reported acceptance of 42,697 declarations in verified mode. |
| `con-leche` | Reported acceptance of 42,697 declarations in verified mode. |
| `lean4lean --import` | Reported 42,694 declarations checked. Two timing lines concerned the question count and an auxiliary proof of the triple table. |

The counts are consistent under the observed treatment of inductive and quotient declarations. The graph lists 32,435 theorems, 9301 definitions, 35 opaque constants, 919 inductive types, 1019 constructors, 921 recursors, 3 axioms and 4 quotient constants. Counting constructors and recursors inside their inductive blocks removes 1940 names from 44,637, yielding 42,697. Counting `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` as a single kernel addition changes that total to 42,694. The pinned toolchain's `LeanChecker.lean` also explicitly treats `Quot` as introducing the other three when replaying the export, with a subsequent check of each quotient constant.

For `lake env leanexport Init -- propext Classical.choice` there are three inductive blocks and two axioms. `lean4lean` reported five. For `lake env leanexport Init -- Quot Quot.mk Quot.lift Quot.ind` there is one inductive block and the four quotient records. `lean4lean` reported two, and `con-ron` and `con-leche` each reported five. These totals are aggregate diagnostics. The per-name audit and the independent graph comparison are the checks of coverage of the 367 named declarations.

These checks test the exported proof terms and universe constraints under the respective implementations. They share the exporter and the same input mathematics. They do not independently establish the model, verify the Python examples or check the external literature.

## Recreate a demand-driven proof export

Run the stock build and audit described in the [README](../README.md) first. Use the stock binaries in the pinned toolchain. From the extracted `lean` directory the following optional Python 3.10+ snippet writes the binary stdout of `lake env leanexport` to a new file in the parent of the package. It refuses to overwrite that file. Reserve space for the export and working memory for each checker. The following commands are independent, and should be run serially.

~~~python
from pathlib import Path
import json
import subprocess

roots = [line.split()[2] for line in Path("Audit.lean").read_text(
    encoding="utf-8").splitlines() if line.startswith("#print axioms ")]
assert len(roots) == len(set(roots)) == 367
out = Path("../../PPTGame.ndjson").resolve()
with out.open("xb") as f:
    subprocess.run(["lake", "env", "leanexport", "PPTGame", "--", *roots],
                   stdout=f, check=True)
with out.with_suffix(".nanoda.json").open("x", encoding="utf-8") as cfg:
    json.dump(dict(use_stdin=False, export_file_path=str(out),
                   permitted_axioms=["propext","Classical.choice","Quot.sound"],
                   unpermitted_axiom_hard_error=True, num_threads=1,
                   nat_extension=True, string_extension=True), cfg)
~~~

The graph check requires only the Python standard library. Its format checks are specific to this export format. Use the binaries from the pinned installation for the replays below. Running through `lake env` locates the toolchain on a standard elan installation.

~~~sh
python -B ../checks/export_audit.py ../../PPTGame.ndjson
lake env leanchecker --from-export ../../PPTGame.ndjson
lake env leanchecker-paranoid --from-export ../../PPTGame.ndjson
lake env nanoda_bin ../../PPTGame.nanoda.json
lake env lean4lean --import ../../PPTGame.ndjson
lake env con-leche ../../PPTGame.ndjson
lake env con-ron ../../PPTGame.ndjson
~~~

Keep stderr separate. The parser expects NDJSON without terminal decoration or transcoding. The raw export contains transitive library material and is omitted from this distribution. Ordering, generated constants and bytes can vary with environment. Check the named targets and their dependencies even if reproducing the same digest.

