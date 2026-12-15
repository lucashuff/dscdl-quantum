# Quantum Pseudo-Telepathy with Bound Entanglement

**Preprint · December 14, 2026 · v1.0.1**  
Lucas Huff. See the [paper](paper/Quantum%20Pseudo-Telepathy%20with%20Bound%20Entanglement.pdf), [Author contributions and AI use](reports/CONTRIBUTIONS.md) and [notice](NOTICE.md).

Two players can win a finite game with certainty using 964 copies of the bound entangled two-qutrit Tiles state. Each receives a list and chooses one position. They win if the positions differ. The strategy uses the state directly, with local dimension 3^964 and 9,801 possible answers per player.

For independent uniform questions, the optimal classical loss is exactly 1/N² even with shared randomness, where N = choose(241,121) · 10^4840. The loss is about 3.05 × 10⁻⁹⁸²³. An optimal deterministic strategy loses on just one ordered question pair. Deleting any one question on either side permits a perfect classical strategy. The Lean proofs of [selection_bound_entanglement and exact_classical](lean/PPTGame.lean) give the bound and its attainment.

## Reproduce the Lean proofs

Extract the ZIP into a fresh, short path. Use a stock installation of Git and [Lean via elan](https://lean-lang.org/install/). The toolchain file specifies Lean 4.35.0. The [Lake manifest](lean/lake-manifest.json) pins mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and eight transitive dependencies at full Git revisions. First use can require Internet access, several gigabytes and time to fetch or compile the dependencies. Avoid changing the manifest. The usual optional mathlib cache can be fetched with `lake exe cache get` from the same package directory before building.

Starting in the extracted `PPTGame` directory, run each command to completion.

```sh
cd lean
lake build
lake env lean Audit.lean
```

The default package target is `PPTGame`, which imports `BoundGame`. Both source files must build. The audit prints the definitions and types, then asks Lean for the transitive axioms of every explicit named declaration. Require an error-free audit and only subsets of `propext`, `Classical.choice`, `Quot.sound`. Check the printed statements too. The package uses no generated proof data, private module paths or Python prerequisites. For additional inspection from the same directory run the following serially.

```sh
lake env lean Closure.lean
lake env leanchecker --verbose BoundGame
lake env leanchecker --verbose PPTGame
```

The [verification report](reports/VERIFICATION.md) distinguishes completed checks from reproduction instructions. The [axiom report](reports/AXIOMS.md) explains the trust boundary. These checks establish statements in Lean. Their interpretation also needs the [semantic review](reports/SEMANTICS.md).

## Where to look

* Start with `PPTGame.SelectionGame.selection_bound_entanglement`, `exact_classical`, `deletion`, `Realizes`, `Scored` and `payoff` in [PPTGame.lean](lean/PPTGame.lean). The [proof map](reports/CORRESPONDENCE.md), [selected source statements](reports/STATEMENTS.md), [printed declarations](reports/ELABORATED.md) and [inventory with axioms](reports/DECLARATIONS.tsv) locate individual claims.
* [BoundGame.lean](lean/BoundGame.lean) proves a rational existence statement. The extension interprets it, gives a quantitative support game, and proves the fixed selection game. The selection game has two formal measurement proofs. The first groups fine outcomes by a valid report. The second, `PPTGame.Direct.formula_perfect`, proves the explicit effects of equation (13) with a fixed reporting rule. `PPTGame.Direct.direct_separation` separates the state from every separable state using those same effects.
* The two-qubit singlet obstruction is a Lean inequality for the closure of all finite powers and finite sums of rectangular product filters. The link to LOCC is supplied mathematically in §6. The separate generalization and Pyramid numbers in §8 are paper proofs. The game does not force the use of a particular state.
* See [related work](reports/LITERATURE.md) and [resource counts](reports/PROVENANCE.md).

## Read or typeset

The [TeX source](paper/paper.tex) uses the included [style file](paper/qipreprint.sty). In `paper`, run `tectonic paper.tex` with a standard TeX bundle. The first build may download TeX packages. The two diagram PDFs are included. To regenerate them, run `python figures.py` with ReportLab 4.4.9.

The distributed PDF includes Unicode mappings for mathematical symbols. To apply the same optional text extraction step, use Python 3.10 or later with pypdf 6.10.0 and run `python symbols.py paper.pdf "Quantum Pseudo-Telepathy with Bound Entanglement.pdf"`. This preserves the page drawing streams. Lean verification is independent of the PDF.

## Exact examples and integrity

From the top of the extracted tree, with Python 3.10 or later and no third-party packages, run

```sh
python -B checks/verify_manifest.py
python -B checks/audit.py
python -B checks/test_tiles.py
python -B checks/test_selection.py
python -B checks/classical.py
python -B checks/entry.py
```

Use `--strict` on the first command before building to reject extra files. Compare the archive's SHA-256 with its separate checksum as well. The static audit checks the proof digests and inventory. To inspect actual machine output, pass it the paths to UTF-8 files containing stdout of `lake env lean Audit.lean` and optionally `lake env lean Closure.lean`, in that order.

[selection.py](checks/selection.py) implements the main referee. It accepts a JSON path with fields `q,r,a,b`. Each question is 121 increasing pairs `[block, tree]`. A tree lists 40 increasing triples from 0 through 4 in breadth-first ternary order. Answers are integers 0 through 9800 in block-then-lexicographic path order. The command prints the binary verdict. The optional exact `probability` function evaluates the paper strategy independently of the verdict. Example from `checks`

```python
import selection as game
q = game.repeated((0, 1, 2))
assert game.win(q, q, 2, 11) == 1
assert game.probability(q, q, 2, 11) == 0
```

[classical.py](checks/classical.py) implements §2.3. Choose a single exceptional input in advance. Both tables are then fixed. Each sees only the input to its own player. For example, continuing from the same directory

```python
from classical import optimal
r, alice, bob = optimal(q)
assert game.win(q, r, alice(q), bob(r)) == 0
x = game.repeated((0, 1, 4))
assert game.win(x, r, alice(x), bob(r)) == 1
```

[entry.py](checks/entry.py) compares exact matrix elements from the displayed formula with the tensor expansion used by the probability evaluator. It includes nonzero off-diagonal entries and unselected blocks.

[tiles.py](checks/tiles.py) implements a separate weighted support game using 241 colorings of 625 words and explicit mask-and-digit answers. Its verifier uses exact amplitudes. The tests are diagnostic examples. The all-input arguments are in the paper and proof modules.
