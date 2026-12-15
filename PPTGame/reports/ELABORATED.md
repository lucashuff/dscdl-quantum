# Printed definitions and theorem types

Structured extracts from the pinned Lean audit. The [inventory](DECLARATIONS.tsv) lists source lines and transitive axioms in source order. The sections here follow [Audit.lean](../lean/Audit.lean) in order of printing. These are Lean's presentations of the checked declarations. The pretty-printer infers or hides some instance arguments, existential binder types and coercions. In the definitions, ⋯ stands for hidden proof terms. Inspect the linked source for the full terms. All named theorems were queried with the explicit-argument prefix. No theorem proof term is reproduced here.

The [selected source statements](STATEMENTS.md) preserve the original binder annotations. For the main game see [the proof map](CORRESPONDENCE.md) and compare the definitions of `Scored` and `Realizes` with the concluding theorem. The formatted extracts below are an inspection aid. Running the audit again is the reproducible check.

## BoundGame definitions and types

### `BoundGame.V`

[BoundGame.lean, line 29](../lean/BoundGame.lean#L29) · No axioms

~~~lean
@[reducible] def BoundGame.V : Type → Type :=
fun I => I → ℚ
~~~

### `BoundGame.M`

[BoundGame.lean, line 30](../lean/BoundGame.lean#L30) · No axioms

~~~lean
@[reducible] def BoundGame.M : Type → Type :=
fun I => I → I → ℚ
~~~

### `BoundGame.ket`

[BoundGame.lean, line 31](../lean/BoundGame.lean#L31) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.ket : {I : Type} → BoundGame.V I → BoundGame.M I :=
fun {I} x i j => x i * x j
~~~

### `BoundGame.diag`

[BoundGame.lean, line 32](../lean/BoundGame.lean#L32) · Axioms `Quot.sound`, `propext`

~~~lean
def BoundGame.diag : {I : Type} → [DecidableEq I] → BoundGame.M I :=
fun {I} [DecidableEq I] i j => if i = j then 1 else 0
~~~

### `BoundGame.basis`

[BoundGame.lean, line 33](../lean/BoundGame.lean#L33) · Axioms `Quot.sound`, `propext`

~~~lean
def BoundGame.basis : {I : Type} → [DecidableEq I] → I → BoundGame.V I :=
fun {I} [DecidableEq I] i j => if j = i then 1 else 0
~~~

### `BoundGame.Cone`

[BoundGame.lean, line 39](../lean/BoundGame.lean#L39) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
inductive BoundGame.Cone : {I : Type} → (BoundGame.V I → Prop) → BoundGame.M I → Prop
number of parameters: 2
constructors:
BoundGame.Cone.zero : ∀ {I : Type} {P : BoundGame.V I → Prop}, BoundGame.Cone P 0
BoundGame.Cone.gen : ∀ {I : Type} {P : BoundGame.V I → Prop} (v : BoundGame.V I),
  P v → BoundGame.Cone P (BoundGame.ket v)
BoundGame.Cone.add : ∀ {I : Type} {P : BoundGame.V I → Prop} {X Y : BoundGame.M I},
  BoundGame.Cone P X → BoundGame.Cone P Y → BoundGame.Cone P (X + Y)
BoundGame.Cone.scale : ∀ {I : Type} {P : BoundGame.V I → Prop} (c : ℚ),
  0 ≤ c → ∀ {X : BoundGame.M I}, BoundGame.Cone P X → BoundGame.Cone P (c • X)
~~~

### `BoundGame.Signed`

[BoundGame.lean, line 77](../lean/BoundGame.lean#L77) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Signed : {I : Type} → (BoundGame.V I → Prop) → BoundGame.M I → Prop :=
fun {I} P A => ∃ X Y, BoundGame.Cone P X ∧ BoundGame.Cone P Y ∧ A = X - Y
~~~

### `BoundGame.Frame`

[BoundGame.lean, line 123](../lean/BoundGame.lean#L123) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
structure BoundGame.Frame (I : Type) : Type 1
number of parameters: 1
fields:
  BoundGame.Frame.L : Type
  BoundGame.Frame.fin : Fintype self.L
  BoundGame.Frame.x : self.L → BoundGame.V I
  BoundGame.Frame.w : self.L → ℚ
  BoundGame.Frame.hw : ∀ (l : self.L), 0 ≤ self.w l
constructor:
  BoundGame.Frame.mk {I : Type} (L : Type) (fin : Fintype L) (x : L → BoundGame.V I) (w : L → ℚ)
    (hw : ∀ (l : L), 0 ≤ w l) : BoundGame.Frame I
~~~

### `BoundGame.Frame.gives`

[BoundGame.lean, line 134](../lean/BoundGame.lean#L134) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Frame.gives : {I : Type} → BoundGame.Frame I → BoundGame.M I → Prop :=
fun {I} F A => ∀ (i j : I), ∑ l, F.w l * (F.x l i * F.x l j) = A i j
~~~

### `BoundGame.ten`

[BoundGame.lean, line 181](../lean/BoundGame.lean#L181) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.ten : {I K : Type} → [Fintype K] → (K → BoundGame.V I) → BoundGame.V (K → I) :=
fun {I K} [Fintype K] x r => ∏ k, x k (r k)
~~~

### `BoundGame.tenM`

[BoundGame.lean, line 182](../lean/BoundGame.lean#L182) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.tenM : {I K : Type} → [Fintype K] → (K → BoundGame.M I) → BoundGame.M (K → I) :=
fun {I K} [Fintype K] X r s => ∏ k, X k (r k) (s k)
~~~

### `BoundGame.Positive`

[BoundGame.lean, line 222](../lean/BoundGame.lean#L222) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@[reducible] def BoundGame.Positive : {I : Type} → BoundGame.M I → Prop :=
fun {I} A => BoundGame.Cone (fun x => True) A
~~~

### `BoundGame.Split`

[BoundGame.lean, line 269](../lean/BoundGame.lean#L269) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
structure BoundGame.Split {I : Type} [DecidableEq I] (P : BoundGame.V I → Prop) : Type
number of parameters: 3
fields:
  BoundGame.Split.C : BoundGame.M I
  BoundGame.Split.D : BoundGame.M I
  BoundGame.Split.p : ℚ
  BoundGame.Split.hp : 0 ≤ self.p
  BoundGame.Split.whole : self.C + self.D = BoundGame.diag
  BoundGame.Split.left : BoundGame.Cone P self.C
  BoundGame.Split.right : BoundGame.Positive self.D
  BoundGame.Split.both : BoundGame.Cone P (self.C + self.p • self.D)
constructor:
  BoundGame.Split.mk {I : Type} [DecidableEq I] {P : BoundGame.V I → Prop} (C D : BoundGame.M I) (p : ℚ) (hp : 0 ≤ p)
    (whole : C + D = BoundGame.diag) (left : BoundGame.Cone P C) (right : BoundGame.Positive D)
    (both : BoundGame.Cone P (C + p • D)) : BoundGame.Split P
~~~

### `BoundGame.Split.dummy`

[BoundGame.lean, line 279](../lean/BoundGame.lean#L279) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Split.dummy : {I : Type} →
  [inst : DecidableEq I] → [Fintype I] → (P : BoundGame.V I → Prop) → BoundGame.Split P :=
fun {I} [DecidableEq I] [Fintype I] P =>
  { C := 0, D := BoundGame.diag, p := 0, hp := BoundGame.Split.dummy._proof_1, whole := ⋯, left := ⋯, right := ⋯,
    both := ⋯ }
~~~

### `BoundGame.hits`

[BoundGame.lean, line 325](../lean/BoundGame.lean#L325) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.hits : {I K : Type} → [Fintype K] → (K → BoundGame.V I → Prop) → BoundGame.V (K → I) → Prop :=
fun {I K} [Fintype K] q z => ∃ x, z = BoundGame.ten x ∧ ∃ k, q k (x k)
~~~

### `BoundGame.term`

[BoundGame.lean, line 341](../lean/BoundGame.lean#L341) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.term : {I K : Type} →
  [Fintype K] → [DecidableEq K] → (K → BoundGame.M I) → (K → BoundGame.M I) → Finset K → BoundGame.M (K → I) :=
fun {I K} [Fintype K] [DecidableEq K] C D s => BoundGame.tenM fun k => if k ∈ s then C k else D k
~~~

### `BoundGame.State`

[BoundGame.lean, line 449](../lean/BoundGame.lean#L449) · No axioms

~~~lean
@[reducible] def BoundGame.State : Type → Type → Type :=
fun I T => T → BoundGame.M I
~~~

### `BoundGame.Alive`

[BoundGame.lean, line 451](../lean/BoundGame.lean#L451) · Axioms `Quot.sound`, `propext`

~~~lean
def BoundGame.Alive : {I T : Type} → BoundGame.State I T → Prop :=
fun {I T} S => ∃ t i j, S t i j ≠ 0
~~~

### `BoundGame.PT`

[BoundGame.lean, line 454](../lean/BoundGame.lean#L454) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.PT : {I T : Type} → [Fintype T] → BoundGame.State I T → Prop :=
fun {I T} [Fintype T] S => ∀ (i j a b : I), ∑ t, S t i j * S t a b = ∑ t, S t i b * S t a j
~~~

### `BoundGame.amp`

[BoundGame.lean, line 457](../lean/BoundGame.lean#L457) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.amp : {I T : Type} → [Fintype I] → BoundGame.State I T → T → BoundGame.V I → BoundGame.V I → ℚ :=
fun {I T} [Fintype I] S t x y => ∑ i, ∑ j, x i * y j * S t i j
~~~

### `BoundGame.blocked`

[BoundGame.lean, line 460](../lean/BoundGame.lean#L460) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.blocked : {I T : Type} → [Fintype I] → BoundGame.State I T → BoundGame.V I → BoundGame.V I → Prop :=
fun {I T} [Fintype I] S x y => ∀ (t : T), BoundGame.amp S t x y = 0
~~~

### `BoundGame.blocks`

[BoundGame.lean, line 478](../lean/BoundGame.lean#L478) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.blocks : {I T : Type} →
  (K : Type) → [Fintype K] → BoundGame.State I T → BoundGame.State (K → I) (K → T) :=
fun {I T} K [Fintype K] S t => BoundGame.tenM fun k => S (t k)
~~~

### `BoundGame.Paradox`

[BoundGame.lean, line 522](../lean/BoundGame.lean#L522) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Paradox : {I T : Type} → [DecidableEq I] → [Fintype I] → BoundGame.State I T → Prop :=
fun {I T} [DecidableEq I] [Fintype I] S =>
  ∃ Q x,
    ∃ (_ : Nonempty Q),
      ∃ F G,
        (∀ (q : Q), (F q).gives BoundGame.diag) ∧
          (∀ (r : Q), (G r).gives BoundGame.diag) ∧
            ∀ (a : (q : Q) → (F q).L) (b : (r : Q) → (G r).L),
              ∃ q r, BoundGame.blocked S ((F q).x (a q)) ((G r).x (b r))
~~~

### `BoundGame.assigned`

[BoundGame.lean, line 528](../lean/BoundGame.lean#L528) · No axioms

~~~lean
def BoundGame.assigned : {I J : Type} → (J → BoundGame.V I → Prop) → Bool → (J → Bool) → BoundGame.V I → Prop :=
fun {I J} A b c x => ∃ j, c j = b ∧ A j x
~~~

### `BoundGame.Spans`

[BoundGame.lean, line 602](../lean/BoundGame.lean#L602) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Spans : {I J : Type} → (J → BoundGame.V I) → (J → Prop) → Prop :=
fun {I J} f p => ∃ i j k, p i ∧ p j ∧ p k ∧ ∀ (x : BoundGame.V I), ∃ a b c, x = a • f i + b • f j + c • f k
~~~

### `BoundGame.Switch`

[BoundGame.lean, line 606](../lean/BoundGame.lean#L606) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Switch : {I J : Type} → (J → BoundGame.V I) → (J → BoundGame.V I) → Prop :=
fun {I J} u v => ∀ (p : J → Prop), BoundGame.Spans u p ∨ BoundGame.Spans v fun j => ¬p j
~~~

### `BoundGame.Pair`

[BoundGame.lean, line 611](../lean/BoundGame.lean#L611) · No axioms

~~~lean
@[reducible] def BoundGame.Pair : Type → Type → Type :=
fun K I => Bool → K → BoundGame.V I
~~~

### `BoundGame.cross`

[BoundGame.lean, line 613](../lean/BoundGame.lean#L613) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.cross : {I K : Type} → [Fintype K] → BoundGame.Pair K I → BoundGame.M (K → I) :=
fun {I K} [Fintype K] x r s =>
  BoundGame.ten (x Bool.false) r * BoundGame.ten (x Bool.true) s +
    BoundGame.ten (x Bool.true) r * BoundGame.ten (x Bool.false) s
~~~

### `BoundGame.plane`

[BoundGame.lean, line 618](../lean/BoundGame.lean#L618) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.plane : {I J K : Type} →
  [Fintype K] → (K → Bool) → (J → BoundGame.V I) → (K → J) → BoundGame.V (K → I) → Prop :=
fun {I J K} [Fintype K] b f w z =>
  ∃ x a d, (∀ (k : K), x (b k) k = f (w k)) ∧ z = a • BoundGame.ten (x Bool.false) + d • BoundGame.ten (x Bool.true)
~~~

### `BoundGame.vary`

[BoundGame.lean, line 635](../lean/BoundGame.lean#L635) · No axioms

~~~lean
def BoundGame.vary : {I K : Type} →
  [DecidableEq K] → BoundGame.Pair K I → Bool → K → BoundGame.V I → BoundGame.Pair K I :=
fun {I K} [DecidableEq K] x t i v => Function.update x t (Function.update (x t) i v)
~~~

### `BoundGame.Good`

[BoundGame.lean, line 653](../lean/BoundGame.lean#L653) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Good : {I J K : Type} →
  [Fintype K] → (K → Bool) → (J → BoundGame.V I) → (BoundGame.V (K → I) → Prop) → Finset K → (K → J) → Prop :=
fun {I J K} [Fintype K] b f P s w =>
  ∀ (x : BoundGame.Pair K I), (∀ k ∉ s, x (b k) k = f (w k)) → BoundGame.Signed P (BoundGame.cross x)
~~~

### `BoundGame.Cell`

[BoundGame.lean, line 717](../lean/BoundGame.lean#L717) · No axioms

~~~lean
@[reducible] def BoundGame.Cell : Type :=
Bool × Bool
~~~

### `BoundGame.Tiles.D`

[BoundGame.lean, line 748](../lean/BoundGame.lean#L748) · No axioms

~~~lean
@[reducible] def BoundGame.Tiles.D : Type :=
Fin 3
~~~

### `BoundGame.Tiles.J`

[BoundGame.lean, line 749](../lean/BoundGame.lean#L749) · No axioms

~~~lean
@[reducible] def BoundGame.Tiles.J : Type :=
Fin 5
~~~

### `BoundGame.Tiles.T`

[BoundGame.lean, line 750](../lean/BoundGame.lean#L750) · No axioms

~~~lean
@[reducible] def BoundGame.Tiles.T : Type :=
Fin 4
~~~

### `BoundGame.Tiles.u`

[BoundGame.lean, line 752](../lean/BoundGame.lean#L752) · Axioms `Quot.sound`, `propext`

~~~lean
def BoundGame.Tiles.u : BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D :=
![![1, 0, 0], ![1, -1, 0], ![0, 0, 1], ![0, 1, -1], ![1, 1, 1]]
~~~

### `BoundGame.Tiles.v`

[BoundGame.lean, line 753](../lean/BoundGame.lean#L753) · Axioms `Quot.sound`, `propext`

~~~lean
def BoundGame.Tiles.v : BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D :=
![![1, -1, 0], ![0, 0, 1], ![0, 1, -1], ![1, 0, 0], ![1, 1, 1]]
~~~

### `BoundGame.Tiles.S`

[BoundGame.lean, line 757](../lean/BoundGame.lean#L757) · Axioms `Quot.sound`, `propext`

~~~lean
def BoundGame.Tiles.S : BoundGame.State BoundGame.Tiles.D BoundGame.Tiles.T :=
![![![1, 1, 1], ![1, -8, 1], ![1, 1, 1]], ![![3, 3, 3], ![-3, 0, 3], ![-3, -3, -3]],
  ![![3, 3, -3], ![-3, 0, -3], ![-3, 3, 3]], ![![3, 3, -3], ![3, 0, -3], ![3, -3, -3]]]
~~~

### `BoundGame.Tiles.det`

[BoundGame.lean, line 777](../lean/BoundGame.lean#L777) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Tiles.det : BoundGame.V BoundGame.Tiles.D →
  BoundGame.V BoundGame.Tiles.D → BoundGame.V BoundGame.Tiles.D → ℚ :=
fun x y z => x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) + x 2 * (y 0 * z 1 - y 1 * z 0)
~~~

### `BoundGame.tilesPower`

[BoundGame.lean, line 816](../lean/BoundGame.lean#L816) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.tilesPower : (n : ℕ) →
  BoundGame.State (Fin n → BoundGame.Cell → BoundGame.Tiles.D) (Fin n → BoundGame.Cell → BoundGame.Tiles.T) :=
fun n => BoundGame.blocks (Fin n) (BoundGame.blocks BoundGame.Cell BoundGame.Tiles.S)
~~~

### `BoundGame.State.mass`

[BoundGame.lean, line 837](../lean/BoundGame.lean#L837) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.State.mass : {I T : Type} → [Fintype I] → [Fintype T] → BoundGame.State I T → ℚ :=
fun {I T} [Fintype I] [Fintype T] S => ∑ t, ∑ i, ∑ j, S t i j ^ 2
~~~

### `BoundGame.prob`

[BoundGame.lean, line 863](../lean/BoundGame.lean#L863) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.prob : {I T : Type} →
  [Fintype I] → [Fintype T] → BoundGame.State I T → (F G : BoundGame.Frame I) → F.L → G.L → ℚ :=
fun {I T} [Fintype I] [Fintype T] S F G a b => (∑ t, F.w a * (G.w b * BoundGame.amp S t (F.x a) (G.x b) ^ 2)) / S.mass
~~~

### `BoundGame.win`

[BoundGame.lean, line 903](../lean/BoundGame.lean#L903) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.win : {I T : Type} →
  [Fintype I] → [Fintype T] → BoundGame.State I T → (F G : BoundGame.Frame I) → F.L → G.L → ℚ :=
fun {I T} [Fintype I] [Fintype T] S F G a b => if BoundGame.prob S F G a b = 0 then 0 else 1
~~~

### `BoundGame.Perfect`

[BoundGame.lean, line 935](../lean/BoundGame.lean#L935) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def BoundGame.Perfect : {I T : Type} → [Fintype I] → [Fintype T] → [DecidableEq I] → BoundGame.State I T → Prop :=
fun {I T} [Fintype I] [Fintype T] [DecidableEq I] S =>
  ∃ Q x,
    ∃ (_ : Nonempty Q),
      ∃ F G,
        (∀ (q : Q), (F q).gives BoundGame.diag) ∧
          (∀ (r : Q), (G r).gives BoundGame.diag) ∧
            (∀ (q r : Q) (a : (F q).L) (b : (G r).L), 0 ≤ BoundGame.prob S (F q) (G r) a b) ∧
              (∀ (q r : Q), ∑ a, ∑ b, BoundGame.prob S (F q) (G r) a b = 1) ∧
                (∀ (q r : Q), ∑ a, ∑ b, BoundGame.win S (F q) (G r) a b * BoundGame.prob S (F q) (G r) a b = 1) ∧
                  ∀ (a : (q : Q) → (F q).L) (b : (r : Q) → (G r).L),
                    ∑ q, ∑ r, BoundGame.win S (F q) (G r) (a q) (b r) ≤ ↑(Fintype.card Q) ^ 2 - 1
~~~

## PPTGame definitions and types

### `PPTGame.amplitudes`

[PPTGame.lean, line 24](../lean/PPTGame.lean#L24) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.amplitudes : {I T : Type} → BoundGame.State I T → Matrix (I × I) T ℂ :=
fun {I T} S => Matrix.of fun p t => ↑(S t p.1 p.2)
~~~

### `PPTGame.effect`

[PPTGame.lean, line 28](../lean/PPTGame.lean#L28) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.effect : {I : Type} → (F : BoundGame.Frame I) → F.L → Matrix I I ℂ :=
fun {I} F a => ↑(F.w a) • Matrix.vecMulVec (fun i => ↑(F.x a i)) (Star.star fun i => ↑(F.x a i))
~~~

### `PPTGame.density`

[PPTGame.lean, line 58](../lean/PPTGame.lean#L58) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.density : {I T : Type} → [Fintype I] → [Fintype T] → BoundGame.State I T → Matrix (I × I) (I × I) ℂ :=
fun {I T} [Fintype I] [Fintype T] S => (↑S.mass)⁻¹ • (PPTGame.amplitudes S * (PPTGame.amplitudes S).conjTranspose)
~~~

### `PPTGame.ptB`

[PPTGame.lean, line 80](../lean/PPTGame.lean#L80) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.ptB : {I J : Type} → Matrix (I × J) (I × J) ℂ → Matrix (I × J) (I × J) ℂ :=
fun {I J} R => Matrix.of fun p q => R (p.1, q.2) (q.1, p.2)
~~~

### `PPTGame.ptA`

[PPTGame.lean, line 84](../lean/PPTGame.lean#L84) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.ptA : {I J : Type} → Matrix (I × J) (I × J) ℂ → Matrix (I × J) (I × J) ℂ :=
fun {I J} R => Matrix.of fun p q => R (q.1, p.2) (p.1, q.2)
~~~

### `PPTGame.born`

[PPTGame.lean, line 141](../lean/PPTGame.lean#L141) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.born : {I : Type} → [Fintype I] → Matrix (I × I) (I × I) ℂ → Matrix I I ℂ → Matrix I I ℂ → ℝ :=
fun {I} [Fintype I] R E H => (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) E H * R).trace.re
~~~

### `PPTGame.score`

[PPTGame.lean, line 176](../lean/PPTGame.lean#L176) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.score : {Q A B : Type} →
  [Fintype Q] → [Fintype A] → [Fintype B] → (Q → Q → A → B → ℝ) → (Q → Q → A → B → ℝ) → ℝ :=
fun {Q A B} [Fintype Q] [Fintype A] [Fintype B] V p =>
  (∑ q, ∑ r, ∑ a, ∑ b, V q r a b * p q r a b) / ↑(Fintype.card Q) ^ 2
~~~

### `PPTGame.productStates`

[PPTGame.lean, line 278](../lean/PPTGame.lean#L278) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.productStates : (I : Type) → [Fintype I] → Set (Matrix (I × I) (I × I) ℂ) :=
fun I [Fintype I] =>
  {R |
    ∃ X Y, X.PosSemidef ∧ X.trace = 1 ∧ Y.PosSemidef ∧ Y.trace = 1 ∧ R = Matrix.kroneckerMap (fun x1 x2 => x1 * x2) X Y}
~~~

### `PPTGame.bell`

[PPTGame.lean, line 282](../lean/PPTGame.lean#L282) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.bell : {I : Type} →
  [Fintype I] →
    {Q A B : Type} →
      [Fintype Q] →
        [Fintype A] →
          [Fintype B] →
            (Q → Q → A → B → ℝ) → (Q → A → Matrix I I ℂ) → (Q → B → Matrix I I ℂ) → Matrix (I × I) (I × I) ℂ →ₗ[ℝ] ℝ :=
fun {I} [Fintype I] {Q A B} [Fintype Q] [Fintype A] [Fintype B] V E H =>
  { toFun := fun R => PPTGame.score V fun q r a b => PPTGame.born R (E q a) (H r b), map_add' := ⋯, map_smul' := ⋯ }
~~~

### `PPTGame.pad`

[PPTGame.lean, line 326](../lean/PPTGame.lean#L326) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.pad : {I Q : Type} → [Fintype Q] → [DecidableEq Q] → (Q → BoundGame.Frame I) → Q → BoundGame.Frame I :=
fun {I Q} [Fintype Q] [DecidableEq Q] F q =>
  { L := (r : Q) × (F r).L, fin := inferInstance, x := fun l => (F l.fst).x l.snd,
    w := fun l => if l.fst = q then (F l.fst).w l.snd else 0, hw := ⋯ }
~~~

### `PPTGame.tileProjector`

[PPTGame.lean, line 403](../lean/PPTGame.lean#L403) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.tileProjector : BoundGame.Tiles.J →
  BoundGame.Tiles.D → BoundGame.Tiles.D → BoundGame.Tiles.D → BoundGame.Tiles.D → ℚ :=
fun k i j a b =>
  BoundGame.Tiles.u k i * BoundGame.Tiles.v k j * (BoundGame.Tiles.u k a * BoundGame.Tiles.v k b) /
    if k = 4 then 9 else 2
~~~

### `PPTGame.GameOn`

[PPTGame.lean, line 439](../lean/PPTGame.lean#L439) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.GameOn : {I : Type} →
  [Fintype I] → [DecidableEq I] → Matrix (I × I) (I × I) ℂ → (Q : Type) → [Fintype Q] → Prop :=
fun {I} [Fintype I] [DecidableEq I] R Q [Fintype Q] =>
  ∃ A B x x_1,
    ∃ (_ : Nonempty Q) (_ : Nonempty A) (_ : Nonempty B),
      ∃ V E H,
        (∀ (q r : Q) (a : A) (b : B), V q r a b = 0 ∨ V q r a b = 1) ∧
          (∀ (q : Q) (a : A), (E q a).PosSemidef) ∧
            (∀ (r : Q) (b : B), (H r b).PosSemidef) ∧
              (∀ (q : Q), ∑ a, E q a = 1) ∧
                (∀ (r : Q), ∑ b, H r b = 1) ∧
                  (∀ (q : Q) (a : A), ∃ w x, 0 ≤ w ∧ ∀ (i j : I), E q a i j = ↑(w * (x i * x j))) ∧
                    (∀ (r : Q) (b : B), ∃ w x, 0 ≤ w ∧ ∀ (i j : I), H r b i j = ↑(w * (x i * x j))) ∧
                      (∀ (q r : Q) (a : A) (b : B), 0 ≤ PPTGame.born R (E q a) (H r b)) ∧
                        (∀ (q r : Q) (a : A) (b : B),
                            ∃ z, (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E q a) (H r b) * R).trace = ↑z) ∧
                          (∀ (q r : Q), ∑ a, ∑ b, PPTGame.born R (E q a) (H r b) = 1) ∧
                            (∀ (q r : Q) (a : A) (b : B), V q r a b = 1 ↔ 0 < PPTGame.born R (E q a) (H r b)) ∧
                              (∀ (q r r' : Q) (a : A),
                                  ∑ b, PPTGame.born R (E q a) (H r b) = ∑ b, PPTGame.born R (E q a) (H r' b)) ∧
                                (∀ (q q' r : Q) (b : B),
                                    ∑ a, PPTGame.born R (E q a) (H r b) = ∑ a, PPTGame.born R (E q' a) (H r b)) ∧
                                  (∀ (q r : Q), ∑ a, ∑ b, V q r a b * PPTGame.born R (E q a) (H r b) = 1) ∧
                                    (PPTGame.score V fun q r a b => PPTGame.born R (E q a) (H r b)) = 1 ∧
                                      (∀ (f : Q → A) (g : Q → B),
                                          ∑ q, ∑ r, V q r (f q) (g r) ≤ ↑(Fintype.card Q) ^ 2 - 1) ∧
                                        0 < 1 / ↑(Fintype.card Q) ^ 2 ∧
                                          ∀ (Ω : Type) (x_5 : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω),
                                            MeasureTheory.IsProbabilityMeasure μ →
                                              ∀ (p : Ω → Q → A → ℝ) (s : Ω → Q → B → ℝ),
                                                (∀ (z : Ω) (q : Q) (a : A), 0 ≤ p z q a) →
                                                  (∀ (z : Ω) (r : Q) (b : B), 0 ≤ s z r b) →
                                                    (∀ (z : Ω) (q : Q), ∑ a, p z q a = 1) →
                                                      (∀ (z : Ω) (r : Q), ∑ b, s z r b = 1) →
                                                        (∀ (q : Q) (a : A), Measurable fun z => p z q a) →
                                                          (∀ (r : Q) (b : B), Measurable fun z => s z r b) →
                                                            (PPTGame.score V fun q r a b =>
                                                                ∫ (z : Ω), p z q a * s z r b ∂μ) ≤
                                                              1 - 1 / ↑(Fintype.card Q) ^ 2
~~~

### `PPTGame.HasPerfectGame`

[PPTGame.lean, line 467](../lean/PPTGame.lean#L467) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.HasPerfectGame : {I : Type} → [Fintype I] → [DecidableEq I] → Matrix (I × I) (I × I) ℂ → Prop :=
fun {I} [Fintype I] [DecidableEq I] R => ∃ Q x, PPTGame.GameOn R Q
~~~

### `PPTGame.Bit`

[PPTGame.lean, line 656](../lean/PPTGame.lean#L656) · No axioms

~~~lean
@[reducible] def PPTGame.Bit : Type :=
Fin 2
~~~

### `PPTGame.singlet`

[PPTGame.lean, line 659](../lean/PPTGame.lean#L659) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.singlet : Matrix (PPTGame.Bit × PPTGame.Bit) (PPTGame.Bit × PPTGame.Bit) ℂ :=
have v := fun p => if p.1 = p.2 then 0 else if p.1 = 0 then 1 else -1;
(1 / 2) • Matrix.vecMulVec v (Star.star v)
~~~

### `PPTGame.filtered`

[PPTGame.lean, line 686](../lean/PPTGame.lean#L686) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.filtered : {I T : Type} →
  [Fintype I] →
    [Fintype T] → BoundGame.State I T → Set (Matrix (PPTGame.Bit × PPTGame.Bit) (PPTGame.Bit × PPTGame.Bit) ℂ) :=
fun {I T} [Fintype I] [Fintype T] S =>
  {R |
    ∃ m k A B,
      R =
        ∑ l,
          Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (A l) (B l) * PPTGame.density (BoundGame.blocks (Fin m) S) *
            (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (A l) (B l)).conjTranspose}
~~~

### `PPTGame.Quantitative.realM`

[PPTGame.lean, line 758](../lean/PPTGame.lean#L758) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.realM : {I : Type} → BoundGame.M I → Matrix I I ℝ :=
fun {I} A => Matrix.of fun i j => ↑(A i j)
~~~

### `PPTGame.Quantitative.peel`

[PPTGame.lean, line 802](../lean/PPTGame.lean#L802) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.peel : {I : Type} → BoundGame.M I → I → BoundGame.M I :=
fun {I} A k => A - (A k k)⁻¹ • BoundGame.ket (A k)
~~~

### `PPTGame.Quantitative.Twins`

[PPTGame.lean, line 883](../lean/PPTGame.lean#L883) · No axioms

~~~lean
structure PPTGame.Quantitative.Twins (I : Type) : Type
number of parameters: 1
fields:
  PPTGame.Quantitative.Twins.x : I → BoundGame.V I
  PPTGame.Quantitative.Twins.y : I → BoundGame.V I
  PPTGame.Quantitative.Twins.w : I → ℚ
constructor:
  PPTGame.Quantitative.Twins.mk {I : Type} (x y : I → BoundGame.V I) (w : I → ℚ) : PPTGame.Quantitative.Twins I
~~~

### `PPTGame.Quantitative.gram`

[PPTGame.lean, line 888](../lean/PPTGame.lean#L888) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.gram : {I : Type} → [Fintype I] → (I → ℚ) → (I → BoundGame.V I) → BoundGame.M I :=
fun {I} [Fintype I] w x i j => ∑ r, w r * (x r i * x r j)
~~~

### `PPTGame.Quantitative.col`

[PPTGame.lean, line 891](../lean/PPTGame.lean#L891) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.col : {I : Type} → (I → BoundGame.V I) → Matrix I I ℝ :=
fun {I} x => Matrix.of fun i r => ↑(x r i)
~~~

### `PPTGame.Quantitative.Twins.F`

[PPTGame.lean, line 909](../lean/PPTGame.lean#L909) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.Twins.F : {I : Type} → [Fintype I] → PPTGame.Quantitative.Twins I → Matrix I I ℝ :=
fun {I} [Fintype I] D => PPTGame.Quantitative.realM (PPTGame.Quantitative.gram D.w D.x)
~~~

### `PPTGame.Quantitative.Twins.G`

[PPTGame.lean, line 910](../lean/PPTGame.lean#L910) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.Twins.G : {I : Type} → [Fintype I] → PPTGame.Quantitative.Twins I → Matrix I I ℝ :=
fun {I} [Fintype I] D => PPTGame.Quantitative.realM (PPTGame.Quantitative.gram (fun i => (D.w i)⁻¹) D.y)
~~~

### `PPTGame.Quantitative.Dual`

[PPTGame.lean, line 912](../lean/PPTGame.lean#L912) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.Dual : {I : Type} → [Fintype I] → [DecidableEq I] → PPTGame.Quantitative.Twins I → Prop :=
fun {I} [Fintype I] [DecidableEq I] D =>
  (∀ (r : I), 0 < D.w r) ∧ ∀ (i j : I), ∑ r, D.x r i * D.y r j = BoundGame.diag i j
~~~

### `PPTGame.Quantitative.Bounded`

[PPTGame.lean, line 915](../lean/PPTGame.lean#L915) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.Bounded : {I : Type} →
  [Fintype I] → [DecidableEq I] → PPTGame.Quantitative.Twins I → ℝ → ℝ → Prop :=
fun {I} [Fintype I] [DecidableEq I] D a b => PPTGame.Quantitative.Dual D ∧ D.F ≤ a • 1 ∧ D.G ≤ b • 1
~~~

### `PPTGame.Quantitative.alpha`

[PPTGame.lean, line 954](../lean/PPTGame.lean#L954) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.alpha : ℝ :=
1 + √30 / 6
~~~

### `PPTGame.Quantitative.cap`

[PPTGame.lean, line 957](../lean/PPTGame.lean#L957) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.cap : ℝ :=
241 + 44 * √30
~~~

### `PPTGame.Quantitative.polarized`

[PPTGame.lean, line 1040](../lean/PPTGame.lean#L1040) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.polarized : {I : Type} → [Fintype I] → PPTGame.Quantitative.Twins I → ℚ → BoundGame.M I :=
fun {I} [Fintype I] D t => PPTGame.Quantitative.gram (fun r => D.w r / 4) fun r => D.x r + (t / D.w r) • D.y r
~~~

### `PPTGame.Quantitative.pairVec`

[PPTGame.lean, line 1125](../lean/PPTGame.lean#L1125) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.pairVec : {I J : Type} → BoundGame.V I → BoundGame.V J → BoundGame.V (I × J) :=
fun {I J} x z u => x u.1 * z u.2
~~~

### `PPTGame.Quantitative.branch`

[PPTGame.lean, line 1127](../lean/PPTGame.lean#L1127) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.branch : {I J : Type} →
  PPTGame.Quantitative.Twins I → (I → PPTGame.Quantitative.Twins J) → PPTGame.Quantitative.Twins (I × J) :=
fun {I J} D E =>
  { x := fun r => PPTGame.Quantitative.pairVec (D.x r.1) ((E r.1).x r.2),
    y := fun r => PPTGame.Quantitative.pairVec (D.y r.1) ((E r.1).y r.2), w := fun r => D.w r.1 * (E r.1).w r.2 }
~~~

### `PPTGame.Quantitative.checked`

[PPTGame.lean, line 1208](../lean/PPTGame.lean#L1208) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.checked : BoundGame.M BoundGame.Tiles.D → Prop :=
fun A =>
  0 ≤ A 0 0 ∧
    0 ≤ PPTGame.Quantitative.peel A 0 1 1 ∧
      0 ≤ PPTGame.Quantitative.peel (PPTGame.Quantitative.peel A 0) 1 2 2 ∧
        ∀ (i j : BoundGame.Tiles.D),
          PPTGame.Quantitative.peel (PPTGame.Quantitative.peel (PPTGame.Quantitative.peel A 0) 1) 2 i j = 0
~~~

### `PPTGame.Quantitative.triple`

[PPTGame.lean, line 1223](../lean/PPTGame.lean#L1223) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.triple : BoundGame.V BoundGame.Tiles.D →
  BoundGame.V BoundGame.Tiles.D → BoundGame.V BoundGame.Tiles.D → PPTGame.Quantitative.Twins BoundGame.Tiles.D :=
fun p q r =>
  { x := ![p, q, r],
    y :=
      ![fun i => BoundGame.Tiles.det (BoundGame.basis i) q r / BoundGame.Tiles.det p q r, fun i =>
        BoundGame.Tiles.det p (BoundGame.basis i) r / BoundGame.Tiles.det p q r, fun i =>
        BoundGame.Tiles.det p q (BoundGame.basis i) / BoundGame.Tiles.det p q r],
    w := fun i => (∑ j, ![p, q, r] i j ^ 2)⁻¹ }
~~~

### `PPTGame.Quantitative.slack`

[PPTGame.lean, line 1230](../lean/PPTGame.lean#L1230) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.slack : PPTGame.Quantitative.Twins BoundGame.Tiles.D → BoundGame.M BoundGame.Tiles.D :=
fun T =>
  12 • BoundGame.diag - (6 • PPTGame.Quantitative.gram T.w T.x + PPTGame.Quantitative.gram (fun i => (T.w i)⁻¹) T.y)
~~~

### `PPTGame.Quantitative.family`

[PPTGame.lean, line 1234](../lean/PPTGame.lean#L1234) · Axioms `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.family : Bool → BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D :=
fun s => if s = Bool.true then BoundGame.Tiles.v else BoundGame.Tiles.u
~~~

### `PPTGame.Quantitative.glue`

[PPTGame.lean, line 1265](../lean/PPTGame.lean#L1265) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.glue : {I J K L : Type} →
  (K → BoundGame.V I → BoundGame.V I → Prop) →
    (L → BoundGame.V J → BoundGame.V J → Prop) → K × L → BoundGame.V (I × J) → BoundGame.V (I × J) → Prop :=
fun {I J K L} P R w x y =>
  ∃ p q r s, P w.1 p q ∧ R w.2 r s ∧ x = PPTGame.Quantitative.pairVec p r ∧ y = PPTGame.Quantitative.pairVec q s
~~~

### `PPTGame.Quantitative.Picks`

[PPTGame.lean, line 1272](../lean/PPTGame.lean#L1272) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.Picks : {I K : Type} →
  [Fintype I] → [DecidableEq I] → (K → BoundGame.V I → BoundGame.V I → Prop) → (K → Prop) → ℝ → ℝ → Prop :=
fun {I K} [Fintype I] [DecidableEq I] P c a b =>
  ∃ D, PPTGame.Quantitative.Bounded D a b ∧ ∀ (r : I), ∃ j, c j ∧ P j (D.x r) (D.y r)
~~~

### `PPTGame.Quantitative.EitherSide`

[PPTGame.lean, line 1275](../lean/PPTGame.lean#L1275) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.EitherSide : {I K : Type} →
  [Fintype I] →
    [DecidableEq I] →
      (K → BoundGame.V I → BoundGame.V I → Prop) → (K → BoundGame.V I → BoundGame.V I → Prop) → ℝ → ℝ → ℝ → ℝ → Prop :=
fun {I K} [Fintype I] [DecidableEq I] P R a b c d =>
  ∀ (p : K → Prop), PPTGame.Quantitative.Picks P p a b ∨ PPTGame.Quantitative.Picks R (fun j => ¬p j) c d
~~~

### `PPTGame.Quantitative.tag`

[PPTGame.lean, line 1315](../lean/PPTGame.lean#L1315) · No axioms

~~~lean
def PPTGame.Quantitative.tag : Bool →
  (BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D) →
    BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D → BoundGame.V BoundGame.Tiles.D → Prop :=
fun b f j x y => (if b = Bool.true then y else x) = f j
~~~

### `PPTGame.Quantitative.cost`

[PPTGame.lean, line 1318](../lean/PPTGame.lean#L1318) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.cost : Bool → ℝ :=
fun b => if b = Bool.true then 6 * PPTGame.Quantitative.alpha else PPTGame.Quantitative.alpha
~~~

### `PPTGame.Quantitative.Quad`

[PPTGame.lean, line 1355](../lean/PPTGame.lean#L1355) · No axioms

~~~lean
@[reducible] def PPTGame.Quantitative.Quad : Type → Type :=
fun I => I × I × I × I
~~~

### `PPTGame.Quantitative.grid`

[PPTGame.lean, line 1357](../lean/PPTGame.lean#L1357) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.grid : (BoundGame.Cell → Bool) →
  (BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D) →
    PPTGame.Quantitative.Quad BoundGame.Tiles.J →
      BoundGame.V (PPTGame.Quantitative.Quad BoundGame.Tiles.D) →
        BoundGame.V (PPTGame.Quantitative.Quad BoundGame.Tiles.D) → Prop :=
fun b f =>
  PPTGame.Quantitative.glue (PPTGame.Quantitative.tag (b (Bool.false, Bool.false)) f)
    (PPTGame.Quantitative.glue (PPTGame.Quantitative.tag (b (Bool.false, Bool.true)) f)
      (PPTGame.Quantitative.glue (PPTGame.Quantitative.tag (b (Bool.true, Bool.false)) f)
        (PPTGame.Quantitative.tag (b (Bool.true, Bool.true)) f)))
~~~

### `PPTGame.Quantitative.relabel`

[PPTGame.lean, line 1381](../lean/PPTGame.lean#L1381) · Axioms `Quot.sound`

~~~lean
def PPTGame.Quantitative.relabel : {I J : Type} → J ≃ I → PPTGame.Quantitative.Twins I → PPTGame.Quantitative.Twins J :=
fun {I J} e D => { x := fun r i => D.x (e r) (e i), y := fun r i => D.y (e r) (e i), w := fun r => D.w (e r) }
~~~

### `PPTGame.Quantitative.unpack`

[PPTGame.lean, line 1414](../lean/PPTGame.lean#L1414) · No axioms

~~~lean
def PPTGame.Quantitative.unpack : {I : Type} → PPTGame.Quantitative.Quad I → BoundGame.Cell → I :=
fun {I} w x =>
  match x with
  | (Bool.false, Bool.false) => w.1
  | (Bool.false, Bool.true) => w.2.1
  | (Bool.true, Bool.false) => w.2.2.1
  | (Bool.true, Bool.true) => w.2.2.2
~~~

### `PPTGame.Quantitative.coords`

[PPTGame.lean, line 1420](../lean/PPTGame.lean#L1420) · Axioms `Quot.sound`

~~~lean
def PPTGame.Quantitative.coords : (I : Type) → (BoundGame.Cell → I) ≃ PPTGame.Quantitative.Quad I :=
fun I =>
  {
    toFun := fun z =>
      (z (Bool.false, Bool.false), z (Bool.false, Bool.true), z (Bool.true, Bool.false), z (Bool.true, Bool.true)),
    invFun := PPTGame.Quantitative.unpack, left_inv := ⋯, right_inv := ⋯ }
~~~

### `PPTGame.Quantitative.faces`

[PPTGame.lean, line 1447](../lean/PPTGame.lean#L1447) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Quantitative.faces : (BoundGame.Cell → Bool) →
  (BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D) →
    PPTGame.Quantitative.Quad BoundGame.Tiles.J → BoundGame.V (BoundGame.Cell → BoundGame.Tiles.D) → Prop :=
fun b f w => BoundGame.plane b f (PPTGame.Quantitative.unpack w)
~~~

### `PPTGame.Quantitative.Questions`

[PPTGame.lean, line 1540](../lean/PPTGame.lean#L1540) · No axioms

~~~lean
@[reducible] def PPTGame.Quantitative.Questions : Type :=
Fin 241 → PPTGame.Quantitative.Quad BoundGame.Tiles.J → Bool
~~~

### `PPTGame.SelectionGame.Pick`

[PPTGame.lean, line 1687](../lean/PPTGame.lean#L1687) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@[reducible] def PPTGame.SelectionGame.Pick : ℕ → ℕ → Type :=
fun m n => ↥(Finset.powersetCard m Finset.univ)
~~~

### `PPTGame.SelectionGame.enumPick`

[PPTGame.lean, line 1689](../lean/PPTGame.lean#L1689) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.enumPick : {m n : ℕ} → PPTGame.SelectionGame.Pick m n → Fin m ↪o Fin n :=
fun {m n} s => (↑s).orderEmbOfFin ⋯
~~~

### `PPTGame.SelectionGame.Node`

[PPTGame.lean, line 1692](../lean/PPTGame.lean#L1692) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@[reducible] def PPTGame.SelectionGame.Node : ℕ → ℕ → Type → Type :=
fun m n Q => PPTGame.SelectionGame.Pick m n × (Fin m → Q)
~~~

### `PPTGame.SelectionGame.first`

[PPTGame.lean, line 1694](../lean/PPTGame.lean#L1694) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.first : PPTGame.SelectionGame.Pick 3 5 → BoundGame.Tiles.D → BoundGame.Tiles.J :=
fun s d => (PPTGame.SelectionGame.enumPick s) d
~~~

### `PPTGame.SelectionGame.step`

[PPTGame.lean, line 1696](../lean/PPTGame.lean#L1696) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.step : {m n : ℕ} →
  {Q A L : Type} → (Q → A → L) → PPTGame.SelectionGame.Node m n Q → Fin m × A → Fin n × L :=
fun {m n} {Q A L} p q a => ((PPTGame.SelectionGame.enumPick q.1) a.1, p (q.2 a.1) a.2)
~~~

### `PPTGame.SelectionGame.Tree`

[PPTGame.lean, line 1699](../lean/PPTGame.lean#L1699) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@[reducible] def PPTGame.SelectionGame.Tree : Type :=
PPTGame.SelectionGame.Node 3 5
  (PPTGame.SelectionGame.Node 3 5 (PPTGame.SelectionGame.Node 3 5 (PPTGame.SelectionGame.Pick 3 5)))
~~~

### `PPTGame.SelectionGame.Question`

[PPTGame.lean, line 1700](../lean/PPTGame.lean#L1700) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@[reducible] def PPTGame.SelectionGame.Question : Type :=
PPTGame.SelectionGame.Node 121 241 PPTGame.SelectionGame.Tree
~~~

### `PPTGame.SelectionGame.Answer`

[PPTGame.lean, line 1701](../lean/PPTGame.lean#L1701) · No axioms

~~~lean
@[reducible] def PPTGame.SelectionGame.Answer : Type :=
Fin 121 × PPTGame.Quantitative.Quad BoundGame.Tiles.D
~~~

### `PPTGame.SelectionGame.Board`

[PPTGame.lean, line 1702](../lean/PPTGame.lean#L1702) · No axioms

~~~lean
@[reducible] def PPTGame.SelectionGame.Board : Type :=
Fin 241 × PPTGame.Quantitative.Quad BoundGame.Tiles.J
~~~

### `PPTGame.SelectionGame.word`

[PPTGame.lean, line 1704](../lean/PPTGame.lean#L1704) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.word : PPTGame.SelectionGame.Tree →
  PPTGame.Quantitative.Quad BoundGame.Tiles.D → PPTGame.Quantitative.Quad BoundGame.Tiles.J :=
PPTGame.SelectionGame.step (PPTGame.SelectionGame.step (PPTGame.SelectionGame.step PPTGame.SelectionGame.first))
~~~

### `PPTGame.SelectionGame.position`

[PPTGame.lean, line 1706](../lean/PPTGame.lean#L1706) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.position : PPTGame.SelectionGame.Question →
  PPTGame.SelectionGame.Answer → PPTGame.SelectionGame.Board :=
PPTGame.SelectionGame.step PPTGame.SelectionGame.word
~~~

### `PPTGame.SelectionGame.payoff`

[PPTGame.lean, line 1708](../lean/PPTGame.lean#L1708) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.payoff : PPTGame.SelectionGame.Question →
  PPTGame.SelectionGame.Question → PPTGame.SelectionGame.Answer → PPTGame.SelectionGame.Answer → ℝ :=
fun q r a b => if PPTGame.SelectionGame.position q a = PPTGame.SelectionGame.position r b then 0 else 1
~~~

### `PPTGame.SelectionGame.Monochromatic`

[PPTGame.lean, line 1759](../lean/PPTGame.lean#L1759) · No axioms

~~~lean
def PPTGame.SelectionGame.Monochromatic : {Q A L : Type} → (Q → A → L) → Prop :=
fun {Q A L} p => ∀ (c : L → Prop), (∃ q, ∀ (a : A), c (p q a)) ∨ ∃ q, ∀ (a : A), ¬c (p q a)
~~~

### `PPTGame.SelectionGame.Block`

[PPTGame.lean, line 1885](../lean/PPTGame.lean#L1885) · No axioms

~~~lean
@[reducible] def PPTGame.SelectionGame.Block : Type :=
BoundGame.Cell → BoundGame.Tiles.D
~~~

### `PPTGame.SelectionGame.Local`

[PPTGame.lean, line 1886](../lean/PPTGame.lean#L1886) · No axioms

~~~lean
@[reducible] def PPTGame.SelectionGame.Local : Type :=
Fin 241 → PPTGame.SelectionGame.Block
~~~

### `PPTGame.SelectionGame.selected`

[PPTGame.lean, line 1888](../lean/PPTGame.lean#L1888) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.selected : PPTGame.SelectionGame.Question →
  (PPTGame.Quantitative.Quad BoundGame.Tiles.J → BoundGame.V PPTGame.SelectionGame.Block → Prop) →
    Fin 241 → BoundGame.V PPTGame.SelectionGame.Block → Prop :=
fun q P k x => ∃ a, (PPTGame.SelectionGame.position q a).1 = k ∧ P (PPTGame.SelectionGame.position q a).2 x
~~~

### `PPTGame.SelectionGame.group`

[PPTGame.lean, line 1926](../lean/PPTGame.lean#L1926) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.group : {I A : Type} →
  [DecidableEq A] → (F : BoundGame.Frame I) → (F.L → A) → A → Matrix I I ℂ :=
fun {I A} [DecidableEq A] F f a => ∑ l with f l = a, PPTGame.effect F l
~~~

### `PPTGame.SelectionGame.Scored`

[PPTGame.lean, line 1978](../lean/PPTGame.lean#L1978) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.SelectionGame.Scored : {I Q A L : Type} →
  [Fintype Q] →
    [Fintype A] → (Q → A → L) → (Q → Q → A → A → ℝ) → [Fintype I] → [DecidableEq I] → Matrix (I × I) (I × I) ℂ → Prop :=
fun {I Q A L} [Fintype Q] [Fintype A] p V [Fintype I] [DecidableEq I] R =>
  ∃ E H,
    (∀ (q : Q) (a : A), (E q a).PosSemidef) ∧
      (∀ (r : Q) (b : A), (H r b).PosSemidef) ∧
        (∀ (q : Q), ∑ a, E q a = 1) ∧
          (∀ (r : Q), ∑ b, H r b = 1) ∧
            (∀ (q : Q) (a : A) (i j : I), ∃ w, E q a i j = ↑w) ∧
              (∀ (r : Q) (b : A) (i j : I), ∃ w, H r b i j = ↑w) ∧
                (∀ (q r : Q) (a b : A), 0 ≤ PPTGame.born R (E q a) (H r b)) ∧
                  (∀ (q r : Q) (a b : A),
                      ∃ z, (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E q a) (H r b) * R).trace = ↑z) ∧
                    (∀ (q r : Q), ∑ a, ∑ b, PPTGame.born R (E q a) (H r b) = 1) ∧
                      (∀ (q r r' : Q) (a : A),
                          ∑ b, PPTGame.born R (E q a) (H r b) = ∑ b, PPTGame.born R (E q a) (H r' b)) ∧
                        (∀ (q q' r : Q) (b : A),
                            ∑ a, PPTGame.born R (E q a) (H r b) = ∑ a, PPTGame.born R (E q' a) (H r b)) ∧
                          (∀ (q r : Q) (a b : A), p q a = p r b → PPTGame.born R (E q a) (H r b) = 0) ∧
                            (∀ (q r : Q), ∑ a, ∑ b, V q r a b * PPTGame.born R (E q a) (H r b) = 1) ∧
                              (PPTGame.score V fun q r a b => PPTGame.born R (E q a) (H r b)) = 1
~~~

### `PPTGame.SelectionGame.Realizes`

[PPTGame.lean, line 1994](../lean/PPTGame.lean#L1994) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@[reducible] def PPTGame.SelectionGame.Realizes : {I : Type} →
  [Fintype I] → [DecidableEq I] → Matrix (I × I) (I × I) ℂ → Prop :=
fun {I} [Fintype I] [DecidableEq I] R =>
  PPTGame.SelectionGame.Scored PPTGame.SelectionGame.position PPTGame.SelectionGame.payoff R
~~~

### `PPTGame.Direct.slotAt`

[PPTGame.lean, line 2298](../lean/PPTGame.lean#L2298) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.slotAt : {I K : Type} →
  [Fintype K] → [DecidableEq K] → (K → BoundGame.M I) → K → BoundGame.M I →ₗ[ℚ] BoundGame.M (K → I) :=
fun {I K} [Fintype K] [DecidableEq K] U k =>
  { toFun := fun A => BoundGame.tenM fun j => if j = k then A else U j, map_add' := ⋯, map_smul' := ⋯ }
~~~

### `PPTGame.Direct.front`

[PPTGame.lean, line 2317](../lean/PPTGame.lean#L2317) · No axioms

~~~lean
def PPTGame.Direct.front : {I : Type} →
  {n : ℕ} → (Fin n → BoundGame.M I) → (Fin n → BoundGame.M I) → ℕ → Fin n → BoundGame.M I :=
fun {I} {n} X Y d k => if ↑k < d then X k else Y k
~~~

### `PPTGame.Direct.report`

[PPTGame.lean, line 2367](../lean/PPTGame.lean#L2367) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.report : {I : Type} →
  {n : ℕ} →
    [DecidableEq I] → (Fin n → BoundGame.M I) → Fin n → BoundGame.M I → BoundGame.M I → BoundGame.M (Fin n → I) :=
fun {I} {n} [DecidableEq I] R i A C =>
  (PPTGame.Direct.slotAt R i) A +
    ((PPTGame.Direct.slotAt (PPTGame.Direct.front R (fun x => BoundGame.diag) ↑i) i) C - (PPTGame.Direct.slotAt R i) C)
~~~

### `PPTGame.Direct.nodeData`

[PPTGame.lean, line 2446](../lean/PPTGame.lean#L2446) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.nodeData : Bool →
  Bool → PPTGame.SelectionGame.Pick 3 5 → PPTGame.Quantitative.Twins BoundGame.Tiles.D :=
fun s b q =>
  have T :=
    PPTGame.Quantitative.triple (PPTGame.Quantitative.family s (PPTGame.SelectionGame.first q 0))
      (PPTGame.Quantitative.family s (PPTGame.SelectionGame.first q 1))
      (PPTGame.Quantitative.family s (PPTGame.SelectionGame.first q 2));
  if b = Bool.true then { x := T.y, y := T.x, w := fun i => (T.w i)⁻¹ } else T
~~~

### `PPTGame.Direct.bit`

[PPTGame.lean, line 2477](../lean/PPTGame.lean#L2477) · No axioms

~~~lean
def PPTGame.Direct.bit : Bool → BoundGame.Cell → Bool :=
fun s => if s = Bool.true then Prod.snd else Prod.fst
~~~

### `PPTGame.Direct.treeData`

[PPTGame.lean, line 2479](../lean/PPTGame.lean#L2479) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.treeData : Bool →
  (BoundGame.Cell → Bool) →
    PPTGame.SelectionGame.Tree → PPTGame.Quantitative.Twins (PPTGame.Quantitative.Quad BoundGame.Tiles.D) :=
fun s b q =>
  PPTGame.Quantitative.branch (PPTGame.Direct.nodeData s (b (Bool.false, Bool.false)) q.1) fun i =>
    PPTGame.Quantitative.branch (PPTGame.Direct.nodeData s (b (Bool.false, Bool.true)) (q.2 i).1) fun j =>
      PPTGame.Quantitative.branch (PPTGame.Direct.nodeData s (b (Bool.true, Bool.false)) ((q.2 i).2 j).1) fun k =>
        PPTGame.Direct.nodeData s (b (Bool.true, Bool.true)) (((q.2 i).2 j).2 k)
~~~

### `PPTGame.Direct.treeCost`

[PPTGame.lean, line 2485](../lean/PPTGame.lean#L2485) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.treeCost : (BoundGame.Cell → Bool) → ℝ :=
fun b =>
  PPTGame.Quantitative.cost (b (Bool.false, Bool.false)) *
    (PPTGame.Quantitative.cost (b (Bool.false, Bool.true)) *
      (PPTGame.Quantitative.cost (b (Bool.true, Bool.false)) * PPTGame.Quantitative.cost (b (Bool.true, Bool.true))))
~~~

### `PPTGame.Direct.dataAt`

[PPTGame.lean, line 2501](../lean/PPTGame.lean#L2501) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.dataAt : Bool →
  PPTGame.SelectionGame.Tree → PPTGame.Quantitative.Twins PPTGame.SelectionGame.Block :=
fun s q =>
  PPTGame.Quantitative.relabel (PPTGame.Quantitative.coords BoundGame.Tiles.D)
    (PPTGame.Direct.treeData s (PPTGame.Direct.bit s) q)
~~~

### `PPTGame.Direct.leaf`

[PPTGame.lean, line 2522](../lean/PPTGame.lean#L2522) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.leaf : {I : Type} → PPTGame.Quantitative.Twins I → ℚ → I → BoundGame.M I :=
fun {I} B t r => (B.w r / 4) • BoundGame.ket (B.x r + (t / B.w r) • B.y r)
~~~

### `PPTGame.Direct.plus`

[PPTGame.lean, line 2525](../lean/PPTGame.lean#L2525) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.plus : {I : Type} → PPTGame.Quantitative.Twins I → I → BoundGame.M I :=
fun {I} B r => (1 / 121) • PPTGame.Direct.leaf B 1 r
~~~

### `PPTGame.Direct.minus`

[PPTGame.lean, line 2527](../lean/PPTGame.lean#L2527) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.minus : {I : Type} → PPTGame.Quantitative.Twins I → I → BoundGame.M I :=
fun {I} B r => (1 / 120) • PPTGame.Direct.leaf B (-1) r
~~~

### `PPTGame.Direct.residual`

[PPTGame.lean, line 2538](../lean/PPTGame.lean#L2538) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.residual : {I : Type} →
  [Fintype I] → [DecidableEq I] → PPTGame.Quantitative.Twins I → BoundGame.M I :=
fun {I} [Fintype I] [DecidableEq I] B => (1 / 120) • (121 • BoundGame.diag - PPTGame.Quantitative.polarized B 1)
~~~

### `PPTGame.Direct.remaining`

[PPTGame.lean, line 2593](../lean/PPTGame.lean#L2593) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.remaining : Bool →
  PPTGame.SelectionGame.Question → Fin 241 → BoundGame.M PPTGame.SelectionGame.Block :=
fun s q =>
  Function.extend (⇑(PPTGame.SelectionGame.enumPick q.1))
    (fun i => PPTGame.Direct.residual (PPTGame.Direct.dataAt s (q.2 i))) fun x => BoundGame.diag
~~~

### `PPTGame.Direct.entries`

[PPTGame.lean, line 2615](../lean/PPTGame.lean#L2615) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.entries : Bool →
  PPTGame.SelectionGame.Question → PPTGame.SelectionGame.Answer → BoundGame.M PPTGame.SelectionGame.Local :=
fun s q a =>
  have B := PPTGame.Direct.dataAt s (q.2 a.1);
  PPTGame.Direct.report (PPTGame.Direct.remaining s q) ((PPTGame.SelectionGame.enumPick q.1) a.1)
    (PPTGame.Direct.plus B (PPTGame.Quantitative.unpack a.2)) (PPTGame.Direct.minus B (PPTGame.Quantitative.unpack a.2))
~~~

### `PPTGame.Direct.toComplex`

[PPTGame.lean, line 2647](../lean/PPTGame.lean#L2647) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.toComplex : {I : Type} → BoundGame.M I → Matrix I I ℂ :=
fun {I} U => Matrix.of fun i j => ↑(U i j)
~~~

### `PPTGame.Direct.povm`

[PPTGame.lean, line 2691](../lean/PPTGame.lean#L2691) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
def PPTGame.Direct.povm : Bool →
  PPTGame.SelectionGame.Question →
    PPTGame.SelectionGame.Answer → Matrix PPTGame.SelectionGame.Local PPTGame.SelectionGame.Local ℂ :=
fun s q a => PPTGame.Direct.toComplex (PPTGame.Direct.entries s q a)
~~~

## BoundGame theorems

### `BoundGame.Cone.mono`

[BoundGame.lean, line 45](../lean/BoundGame.lean#L45) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Cone.mono : ∀ {I : Type} {P R : BoundGame.V I → Prop} {A : BoundGame.M I},
  BoundGame.Cone P A → (∀ (v : BoundGame.V I), P v → R v) → BoundGame.Cone R A
~~~

### `BoundGame.Cone.sum`

[BoundGame.lean, line 52](../lean/BoundGame.lean#L52) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Cone.sum : ∀ {I : Type} {P : BoundGame.V I → Prop} {K : Type} (s : Finset K) (f : K → BoundGame.M I),
  (∀ k ∈ s, BoundGame.Cone P (f k)) → BoundGame.Cone P (∑ k ∈ s, f k)
~~~

### `BoundGame.sum_at`

[BoundGame.lean, line 61](../lean/BoundGame.lean#L61) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.sum_at : ∀ {I K : Type} (s : Finset K) (f : K → BoundGame.M I) (i j : I),
  (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j
~~~

### `BoundGame.diag_sum`

[BoundGame.lean, line 68](../lean/BoundGame.lean#L68) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.diag_sum : ∀ {I : Type} [inst : DecidableEq I] [inst_1 : Fintype I],
  BoundGame.diag = ∑ i, BoundGame.ket (BoundGame.basis i)
~~~

### `BoundGame.Cone.all`

[BoundGame.lean, line 73](../lean/BoundGame.lean#L73) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Cone.all : ∀ {I : Type} [inst : DecidableEq I] [Fintype I], BoundGame.Cone (fun x => True) BoundGame.diag
~~~

### `BoundGame.Signed.gen`

[BoundGame.lean, line 80](../lean/BoundGame.lean#L80) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Signed.gen : ∀ {I : Type} {P : BoundGame.V I → Prop} (v : BoundGame.V I),
  P v → BoundGame.Signed P (BoundGame.ket v)
~~~

### `BoundGame.Signed.add`

[BoundGame.lean, line 83](../lean/BoundGame.lean#L83) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Signed.add : ∀ {I : Type} {P : BoundGame.V I → Prop} {A B : BoundGame.M I},
  BoundGame.Signed P A → BoundGame.Signed P B → BoundGame.Signed P (A + B)
~~~

### `BoundGame.Signed.neg`

[BoundGame.lean, line 91](../lean/BoundGame.lean#L91) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Signed.neg : ∀ {I : Type} {P : BoundGame.V I → Prop} {A : BoundGame.M I},
  BoundGame.Signed P A → BoundGame.Signed P (-A)
~~~

### `BoundGame.Signed.zero`

[BoundGame.lean, line 95](../lean/BoundGame.lean#L95) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Signed.zero : ∀ {I : Type} {P : BoundGame.V I → Prop}, BoundGame.Signed P 0
~~~

### `BoundGame.Signed.smul`

[BoundGame.lean, line 98](../lean/BoundGame.lean#L98) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Signed.smul : ∀ {I : Type} {P : BoundGame.V I → Prop} {A : BoundGame.M I} (c : ℚ),
  BoundGame.Signed P A → BoundGame.Signed P (c • A)
~~~

### `BoundGame.Signed.sum`

[BoundGame.lean, line 109](../lean/BoundGame.lean#L109) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Signed.sum : ∀ {I : Type} {P : BoundGame.V I → Prop} {K : Type} (s : Finset K) (f : K → BoundGame.M I),
  (∀ k ∈ s, BoundGame.Signed P (f k)) → BoundGame.Signed P (∑ k ∈ s, f k)
~~~

### `BoundGame.Cone.frame`

[BoundGame.lean, line 137](../lean/BoundGame.lean#L137) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Cone.frame : ∀ {I : Type} {A : BoundGame.M I} {P : BoundGame.V I → Prop},
  BoundGame.Cone P A → ∃ F, F.gives A ∧ ∀ (l : F.L), P (F.x l)
~~~

### `BoundGame.Frame.cone`

[BoundGame.lean, line 171](../lean/BoundGame.lean#L171) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Frame.cone : ∀ {I : Type} {A : BoundGame.M I} {P : BoundGame.V I → Prop} (F : BoundGame.Frame I),
  F.gives A → (∀ (l : F.L), P (F.x l)) → BoundGame.Cone P A
~~~

### `BoundGame.ten_basis`

[BoundGame.lean, line 184](../lean/BoundGame.lean#L184) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.ten_basis : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq I] [DecidableEq K] (r : K → I),
  (BoundGame.ten fun k => BoundGame.basis (r k)) = BoundGame.basis r
~~~

### `BoundGame.ten_diag`

[BoundGame.lean, line 194](../lean/BoundGame.lean#L194) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.ten_diag : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq I] [DecidableEq K],
  (BoundGame.tenM fun x => BoundGame.diag) = BoundGame.diag
~~~

### `BoundGame.Cone.tensor`

[BoundGame.lean, line 199](../lean/BoundGame.lean#L199) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Cone.tensor : ∀ {I K : Type} [inst : Fintype K] [DecidableEq K] {q : K → BoundGame.V I → Prop}
  {X : K → BoundGame.M I},
  (∀ (k : K), BoundGame.Cone (q k) (X k)) →
    BoundGame.Cone (fun z => ∃ x, z = BoundGame.ten x ∧ ∀ (k : K), q k (x k)) (BoundGame.tenM X)
~~~

### `BoundGame.rank_bound`

[BoundGame.lean, line 224](../lean/BoundGame.lean#L224) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.rank_bound : ∀ {I : Type} [inst : DecidableEq I] [inst_1 : Fintype I] (x : BoundGame.V I),
  BoundGame.Positive ((∑ i, x i * x i) • BoundGame.diag - BoundGame.ket x)
~~~

### `BoundGame.zero_scale`

[BoundGame.lean, line 237](../lean/BoundGame.lean#L237) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.zero_scale : ∀ {I : Type} (M : BoundGame.M I), 0 • M = 0
~~~

### `BoundGame.Cone.bound`

[BoundGame.lean, line 241](../lean/BoundGame.lean#L241) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Cone.bound : ∀ {I : Type} [inst : DecidableEq I] [Fintype I] {P : BoundGame.V I → Prop} {A : BoundGame.M I},
  BoundGame.Cone P A → ∃ d, 0 ≤ d ∧ BoundGame.Positive (d • BoundGame.diag - A)
~~~

### `BoundGame.Signed.split`

[BoundGame.lean, line 283](../lean/BoundGame.lean#L283) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Signed.split : ∀ {I : Type} [inst : DecidableEq I] [Fintype I] {P : BoundGame.V I → Prop},
  BoundGame.Signed P BoundGame.diag → ∃ s, 0 < s.p
~~~

### `BoundGame.Split.gain`

[BoundGame.lean, line 309](../lean/BoundGame.lean#L309) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Split.gain : ∀ {I : Type} [inst : DecidableEq I] {P : BoundGame.V I → Prop} (s : BoundGame.Split P) (t : ℚ),
  0 ≤ t → t ≤ 1 → BoundGame.Cone P (s.C + (t * s.p) • s.D)
~~~

### `BoundGame.hitAt`

[BoundGame.lean, line 328](../lean/BoundGame.lean#L328) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.hitAt : ∀ {I K : Type} [inst : Fintype K] [DecidableEq K] {q : K → BoundGame.V I → Prop}
  {X : K → BoundGame.M I} (i : K),
  BoundGame.Cone (q i) (X i) →
    (∀ (k : K), k ≠ i → BoundGame.Positive (X k)) → BoundGame.Cone (BoundGame.hits q) (BoundGame.tenM X)
~~~

### `BoundGame.expand`

[BoundGame.lean, line 344](../lean/BoundGame.lean#L344) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.expand : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] (C D : K → BoundGame.M I),
  (BoundGame.tenM fun k => C k + D k) = ∑ s ∈ Finset.univ.powerset, BoundGame.term C D s
~~~

### `BoundGame.fiber`

[BoundGame.lean, line 352](../lean/BoundGame.lean#L352) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.fiber : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] (X : K → BoundGame.M I) (i : K)
  (V : BoundGame.M I) (r s : K → I),
  BoundGame.tenM (fun k => if k = i then V else X k) r s = V (r i) (s i) * ∏ k ∈ Finset.univ.erase i, X k (r k) (s k)
~~~

### `BoundGame.one_term`

[BoundGame.lean, line 361](../lean/BoundGame.lean#L361) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.one_term : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] (C D : K → BoundGame.M I) (i : K)
  (c : ℚ),
  BoundGame.term C D {i} + c • BoundGame.term C D ∅ = BoundGame.tenM fun k => if k = i then C i + c • D i else D k
~~~

### `BoundGame.allocate`

[BoundGame.lean, line 385](../lean/BoundGame.lean#L385) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.allocate : ∀ {I K : Type} [inst : Fintype K] [DecidableEq K] (F : Finset K → BoundGame.M I) (c : K → ℚ),
  ∑ i, c i = 1 → ∃ R, (∀ s ∈ R, s.Nonempty) ∧ ∑ s ∈ Finset.univ.powerset, F s = ∑ s ∈ R, F s + ∑ i, (F {i} + c i • F ∅)
~~~

### `BoundGame.cover`

[BoundGame.lean, line 405](../lean/BoundGame.lean#L405) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.cover : ∀ {I K : Type} [inst : Fintype K] [DecidableEq K] {q : K → BoundGame.V I → Prop}
  [inst_2 : DecidableEq I] (a : (k : K) → BoundGame.Split (q k)),
  1 ≤ ∑ k, (a k).p → BoundGame.Cone (BoundGame.hits q) BoundGame.diag
~~~

### `BoundGame.blocked.linear`

[BoundGame.lean, line 462](../lean/BoundGame.lean#L462) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.blocked.linear : ∀ {I T : Type} [inst : Fintype I] {S : BoundGame.State I T} {x y r s : BoundGame.V I},
  BoundGame.blocked S x r →
    BoundGame.blocked S x s →
      BoundGame.blocked S y r →
        BoundGame.blocked S y s → ∀ (a b c d : ℚ), BoundGame.blocked S (a • x + b • y) (c • r + d • s)
~~~

### `BoundGame.Alive.blocks`

[BoundGame.lean, line 480](../lean/BoundGame.lean#L480) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Alive.blocks : ∀ {I T : Type} (K : Type) [inst : Fintype K] {S : BoundGame.State I T},
  BoundGame.Alive S → BoundGame.Alive (BoundGame.blocks K S)
~~~

### `BoundGame.PT.blocks`

[BoundGame.lean, line 486](../lean/BoundGame.lean#L486) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.PT.blocks : ∀ {I T : Type} (K : Type) [inst : Fintype K] [inst_1 : DecidableEq K] [inst_2 : Fintype T]
  {S : BoundGame.State I T}, BoundGame.PT S → BoundGame.PT (BoundGame.blocks K S)
~~~

### `BoundGame.amp_blocks`

[BoundGame.lean, line 499](../lean/BoundGame.lean#L499) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.amp_blocks : ∀ {I T K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] [inst_2 : Fintype I]
  (S : BoundGame.State I T) (t : K → T) (x y : K → BoundGame.V I),
  BoundGame.amp (BoundGame.blocks K S) t (BoundGame.ten x) (BoundGame.ten y) = ∏ k, BoundGame.amp S (t k) (x k) (y k)
~~~

### `BoundGame.blocked.blocks`

[BoundGame.lean, line 507](../lean/BoundGame.lean#L507) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.blocked.blocks : ∀ {I T K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] [inst_2 : Fintype I]
  {S : BoundGame.State I T} {x y : K → BoundGame.V I} (k : K),
  BoundGame.blocked S (x k) (y k) → BoundGame.blocked (BoundGame.blocks K S) (BoundGame.ten x) (BoundGame.ten y)
~~~

### `BoundGame.uniform`

[BoundGame.lean, line 531](../lean/BoundGame.lean#L531) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.uniform : ∀ {I J : Type} [inst : DecidableEq I] [Fintype J] [DecidableEq J] {A B : J → BoundGame.V I → Prop},
  (∀ (c : J → Bool),
      BoundGame.Signed (BoundGame.assigned A Bool.true c) BoundGame.diag ∨
        BoundGame.Signed (BoundGame.assigned B Bool.false c) BoundGame.diag) →
    ∀ [Fintype I],
      ∃ n,
        ∀ (c : Fin n → J → Bool),
          BoundGame.Cone (BoundGame.hits fun k => BoundGame.assigned A Bool.true (c k)) BoundGame.diag ∨
            BoundGame.Cone (BoundGame.hits fun k => BoundGame.assigned B Bool.false (c k)) BoundGame.diag
~~~

### `BoundGame.menu`

[BoundGame.lean, line 561](../lean/BoundGame.lean#L561) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.menu : ∀ {I : Type} [inst : DecidableEq I] [Fintype I] {P R : BoundGame.V I → Prop},
  BoundGame.Cone P BoundGame.diag ∨ BoundGame.Cone R BoundGame.diag →
    ∃ F G, F.gives BoundGame.diag ∧ G.gives BoundGame.diag ∧ ((∀ (l : F.L), P (F.x l)) ∨ ∀ (l : G.L), R (G.x l))
~~~

### `BoundGame.activate`

[BoundGame.lean, line 573](../lean/BoundGame.lean#L573) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.activate : ∀ {I T J : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [Fintype J] [DecidableEq J]
  {A B : J → BoundGame.V I → Prop} {S : BoundGame.State I T},
  (∀ (j : J) (x y : BoundGame.V I), A j x → B j y → BoundGame.blocked S x y) →
    (∀ (c : J → Bool),
        BoundGame.Signed (BoundGame.assigned A Bool.true c) BoundGame.diag ∨
          BoundGame.Signed (BoundGame.assigned B Bool.false c) BoundGame.diag) →
      ∃ n, BoundGame.Paradox (BoundGame.blocks (Fin n) S)
~~~

### `BoundGame.polar`

[BoundGame.lean, line 622](../lean/BoundGame.lean#L622) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.polar : ∀ {I K : Type} [inst : Fintype K] {P : BoundGame.V (K → I) → Prop} (x : BoundGame.Pair K I),
  (∀ (a d : ℚ), P (a • BoundGame.ten (x Bool.false) + d • BoundGame.ten (x Bool.true))) →
    BoundGame.Signed P (BoundGame.cross x)
~~~

### `BoundGame.ten_vary`

[BoundGame.lean, line 638](../lean/BoundGame.lean#L638) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.ten_vary : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] (x : K → BoundGame.V I) (i : K)
  (v : BoundGame.V I) (r : K → I),
  BoundGame.ten (Function.update x i v) r = v (r i) * ∏ k ∈ Finset.univ.erase i, x k (r k)
~~~

### `BoundGame.cross_sum`

[BoundGame.lean, line 645](../lean/BoundGame.lean#L645) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.cross_sum : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] (x : BoundGame.Pair K I) (t : Bool)
  (i : K) (a b c : ℚ) (u v w : BoundGame.V I),
  BoundGame.cross (BoundGame.vary x t i (a • u + b • v + c • w)) =
    a • BoundGame.cross (BoundGame.vary x t i u) + b • BoundGame.cross (BoundGame.vary x t i v) +
      c • BoundGame.cross (BoundGame.vary x t i w)
~~~

### `BoundGame.leaf`

[BoundGame.lean, line 658](../lean/BoundGame.lean#L658) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.leaf : ∀ {I J K : Type} [inst : Fintype K] {b : K → Bool} {f : J → BoundGame.V I}
  {P : BoundGame.V (K → I) → Prop} {w : K → J},
  (∀ (z : BoundGame.V (K → I)), BoundGame.plane b f w z → P z) → BoundGame.Good b f P ∅ w
~~~

### `BoundGame.grow`

[BoundGame.lean, line 663](../lean/BoundGame.lean#L663) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.grow : ∀ {I J K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] {b : K → Bool} {f : J → BoundGame.V I}
  {P : BoundGame.V (K → I) → Prop} {s : Finset K} {w : K → J} {i : K} {p : J → Prop},
  BoundGame.Spans f p →
    (∀ (j : J), p j → BoundGame.Good b f P s (Function.update w i j)) → BoundGame.Good b f P (Insert.insert i s) w
~~~

### `BoundGame.tree`

[BoundGame.lean, line 688](../lean/BoundGame.lean#L688) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.tree : ∀ {I J K : Type} [inst : Fintype K] [DecidableEq K] {u v : J → BoundGame.V I} {b d : K → Bool},
  BoundGame.Switch u v →
    ∀ (c : (K → J) → Bool) (s : Finset K) (w : K → J),
      BoundGame.Good b u (BoundGame.assigned (BoundGame.plane b u) Bool.true c) s w ∨
        BoundGame.Good d v (BoundGame.assigned (BoundGame.plane d v) Bool.false c) s w
~~~

### `BoundGame.root`

[BoundGame.lean, line 703](../lean/BoundGame.lean#L703) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.root : ∀ {I J K : Type} [inst : Fintype K] [DecidableEq K] [Fintype I] [inst_3 : DecidableEq I]
  {b : K → Bool} {f : J → BoundGame.V I} {P : BoundGame.V (K → I) → Prop} {w : K → J},
  BoundGame.Good b f P Finset.univ w → BoundGame.Signed P BoundGame.diag
~~~

### `BoundGame.corners`

[BoundGame.lean, line 720](../lean/BoundGame.lean#L720) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.corners : ∀ {I J T : Type} [inst : Fintype I] {S : BoundGame.State I T} {u v : J → BoundGame.V I},
  (∀ (j : J), BoundGame.blocked S (u j) (v j)) →
    ∀ (w : BoundGame.Cell → J) (x y : BoundGame.V (BoundGame.Cell → I)),
      BoundGame.plane Prod.fst u w x →
        BoundGame.plane Prod.snd v w y → BoundGame.blocked (BoundGame.blocks BoundGame.Cell S) x y
~~~

### `BoundGame.square`

[BoundGame.lean, line 736](../lean/BoundGame.lean#L736) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.square : ∀ {I J T : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [Fintype J] [DecidableEq J]
  [Nonempty J] {S : BoundGame.State I T} {u v : J → BoundGame.V I},
  (∀ (j : J), BoundGame.blocked S (u j) (v j)) →
    BoundGame.Switch u v → ∃ n, BoundGame.Paradox (BoundGame.blocks (Fin n) (BoundGame.blocks BoundGame.Cell S))
~~~

### `BoundGame.Tiles.alive`

[BoundGame.lean, line 763](../lean/BoundGame.lean#L763) · Axioms `Quot.sound`, `propext`

~~~lean
BoundGame.Tiles.alive : BoundGame.Alive BoundGame.Tiles.S
~~~

### `BoundGame.Tiles.pt`

[BoundGame.lean, line 765](../lean/BoundGame.lean#L765) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.Tiles.pt : BoundGame.PT BoundGame.Tiles.S
~~~

### `BoundGame.Tiles.zeros`

[BoundGame.lean, line 771](../lean/BoundGame.lean#L771) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.Tiles.zeros : ∀ (j : BoundGame.Tiles.J),
  BoundGame.blocked BoundGame.Tiles.S (BoundGame.Tiles.u j) (BoundGame.Tiles.v j)
~~~

### `BoundGame.Tiles.cramer`

[BoundGame.lean, line 780](../lean/BoundGame.lean#L780) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.Tiles.cramer : ∀ (x y z : BoundGame.V BoundGame.Tiles.D),
  BoundGame.Tiles.det x y z ≠ 0 → ∀ (r : BoundGame.V BoundGame.Tiles.D), ∃ a b c, r = a • x + b • y + c • z
~~~

### `BoundGame.Tiles.general_position`

[BoundGame.lean, line 788](../lean/BoundGame.lean#L788) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.Tiles.general_position : ∀ (i j k : BoundGame.Tiles.J),
  i < j →
    j < k →
      BoundGame.Tiles.det (BoundGame.Tiles.u i) (BoundGame.Tiles.u j) (BoundGame.Tiles.u k) ≠ 0 ∧
        BoundGame.Tiles.det (BoundGame.Tiles.v i) (BoundGame.Tiles.v j) (BoundGame.Tiles.v k) ≠ 0
~~~

### `BoundGame.Tiles.five`

[BoundGame.lean, line 792](../lean/BoundGame.lean#L792) · Axioms `Quot.sound`, `propext`

~~~lean
BoundGame.Tiles.five : ∀ (a b c d e : Bool),
  ∃ i j k, i < j ∧ j < k ∧ ![a, b, c, d, e] i = ![a, b, c, d, e] j ∧ ![a, b, c, d, e] j = ![a, b, c, d, e] k
~~~

### `BoundGame.Tiles.switch`

[BoundGame.lean, line 797](../lean/BoundGame.lean#L797) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.Tiles.switch : BoundGame.Switch BoundGame.Tiles.u BoundGame.Tiles.v
~~~

### `BoundGame.tiles_bound_game`

[BoundGame.lean, line 818](../lean/BoundGame.lean#L818) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.tiles_bound_game : ∃ n,
  BoundGame.Alive (BoundGame.tilesPower n) ∧
    BoundGame.PT (BoundGame.tilesPower n) ∧ BoundGame.Paradox (BoundGame.tilesPower n)
~~~

### `BoundGame.exists_ppt_paradox`

[BoundGame.lean, line 826](../lean/BoundGame.lean#L826) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.exists_ppt_paradox : ∃ I T x x_1 x_2 S, BoundGame.Alive S ∧ BoundGame.PT S ∧ BoundGame.Paradox S
~~~

### `BoundGame.Alive.pos`

[BoundGame.lean, line 839](../lean/BoundGame.lean#L839) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Alive.pos : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S → 0 < S.mass
~~~

### `BoundGame.parseval`

[BoundGame.lean, line 847](../lean/BoundGame.lean#L847) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.parseval : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (F : BoundGame.Frame I),
  F.gives BoundGame.diag → ∀ (v : BoundGame.V I), ∑ l, F.w l * (∑ i, F.x l i * v i) ^ 2 = ∑ i, v i ^ 2
~~~

### `BoundGame.condBorn`

[BoundGame.lean, line 867](../lean/BoundGame.lean#L867) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.condBorn : ∀ {I T : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (S : BoundGame.State I T) (t : T)
  (F G : BoundGame.Frame I),
  F.gives BoundGame.diag →
    G.gives BoundGame.diag → ∑ a, ∑ b, F.w a * (G.w b * BoundGame.amp S t (F.x a) (G.x b) ^ 2) = ∑ i, ∑ j, S t i j ^ 2
~~~

### `BoundGame.born_sum`

[BoundGame.lean, line 883](../lean/BoundGame.lean#L883) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.born_sum : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] [inst_2 : DecidableEq I]
  {S : BoundGame.State I T},
  BoundGame.Alive S →
    ∀ (F G : BoundGame.Frame I),
      F.gives BoundGame.diag → G.gives BoundGame.diag → ∑ a, ∑ b, BoundGame.prob S F G a b = 1
~~~

### `BoundGame.born_nn`

[BoundGame.lean, line 894](../lean/BoundGame.lean#L894) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.born_nn : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S → ∀ (F G : BoundGame.Frame I) (a : F.L) (b : G.L), 0 ≤ BoundGame.prob S F G a b
~~~

### `BoundGame.no_chance`

[BoundGame.lean, line 899](../lean/BoundGame.lean#L899) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.no_chance : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T}
  {F G : BoundGame.Frame I} {a : F.L} {b : G.L}, BoundGame.blocked S (F.x a) (G.x b) → BoundGame.prob S F G a b = 0
~~~

### `BoundGame.perfect_score`

[BoundGame.lean, line 906](../lean/BoundGame.lean#L906) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.perfect_score : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] [inst_2 : DecidableEq I]
  {S : BoundGame.State I T},
  BoundGame.Alive S →
    ∀ (F G : BoundGame.Frame I),
      F.gives BoundGame.diag → G.gives BoundGame.diag → ∑ a, ∑ b, BoundGame.win S F G a b * BoundGame.prob S F G a b = 1
~~~

### `BoundGame.classical_bound`

[BoundGame.lean, line 919](../lean/BoundGame.lean#L919) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.classical_bound : ∀ {Q : Type} [inst : Fintype Q] (s : Q → Q → ℚ),
  (∀ (q r : Q), s q r ≤ 1) → ∀ {i j : Q}, s i j = 0 → ∑ q, ∑ r, s q r ≤ ↑(Fintype.card Q) ^ 2 - 1
~~~

### `BoundGame.Paradox.perfect`

[BoundGame.lean, line 944](../lean/BoundGame.lean#L944) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@BoundGame.Paradox.perfect : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] [inst_2 : DecidableEq I]
  {S : BoundGame.State I T}, BoundGame.Paradox S → BoundGame.Alive S → BoundGame.Perfect S
~~~

### `BoundGame.tiles_perfect`

[BoundGame.lean, line 960](../lean/BoundGame.lean#L960) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.tiles_perfect : ∃ n,
  BoundGame.Alive (BoundGame.tilesPower n) ∧
    BoundGame.PT (BoundGame.tilesPower n) ∧ BoundGame.Perfect (BoundGame.tilesPower n)
~~~

### `BoundGame.exists_ppt_perfect`

[BoundGame.lean, line 965](../lean/BoundGame.lean#L965) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
BoundGame.exists_ppt_perfect : ∃ I T x x_1 x_2 S, BoundGame.Alive S ∧ BoundGame.PT S ∧ BoundGame.Perfect S
~~~

## PPTGame theorems

### `PPTGame.effect_entry`

[PPTGame.lean, line 31](../lean/PPTGame.lean#L31) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.effect_entry : ∀ {I : Type} (F : BoundGame.Frame I) (a : F.L) (i j : I),
  PPTGame.effect F a i j = ↑(F.w a * (F.x a i * F.x a j))
~~~

### `PPTGame.effect_psd`

[PPTGame.lean, line 35](../lean/PPTGame.lean#L35) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.effect_psd : ∀ {I : Type} [Finite I] (F : BoundGame.Frame I) (a : F.L), (PPTGame.effect F a).PosSemidef
~~~

### `PPTGame.effect_sum`

[PPTGame.lean, line 40](../lean/PPTGame.lean#L40) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.effect_sum : ∀ {I : Type} [inst : DecidableEq I] {F : BoundGame.Frame I},
  F.gives BoundGame.diag → ∑ a, PPTGame.effect F a = 1
~~~

### `PPTGame.labels_nonempty`

[PPTGame.lean, line 48](../lean/PPTGame.lean#L48) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.labels_nonempty : ∀ {I : Type} [Nonempty I] [inst : DecidableEq I] {F : BoundGame.Frame I},
  F.gives BoundGame.diag → Nonempty F.L
~~~

### `PPTGame.density_entry`

[PPTGame.lean, line 61](../lean/PPTGame.lean#L61) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.density_entry : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] (S : BoundGame.State I T) (i j a b : I),
  PPTGame.density S (i, j) (a, b) = ↑((∑ t, S t i j * S t a b) / S.mass)
~~~

### `PPTGame.density_psd`

[PPTGame.lean, line 65](../lean/PPTGame.lean#L65) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.density_psd : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S → (PPTGame.density S).PosSemidef
~~~

### `PPTGame.density_trace`

[PPTGame.lean, line 70](../lean/PPTGame.lean#L70) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.density_trace : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S → (PPTGame.density S).trace = 1
~~~

### `PPTGame.ptB_density`

[PPTGame.lean, line 87](../lean/PPTGame.lean#L87) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.ptB_density : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.PT S → PPTGame.ptB (PPTGame.density S) = PPTGame.density S
~~~

### `PPTGame.ptA_density`

[PPTGame.lean, line 91](../lean/PPTGame.lean#L91) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.ptA_density : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.PT S → PPTGame.ptA (PPTGame.density S) = PPTGame.density S
~~~

### `PPTGame.born_identity`

[PPTGame.lean, line 98](../lean/PPTGame.lean#L98) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.born_identity : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] (S : BoundGame.State I T)
  (F G : BoundGame.Frame I) (a : F.L) (b : G.L),
  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PPTGame.effect F a) (PPTGame.effect G b) * PPTGame.density S).trace =
    ↑(BoundGame.prob S F G a b)
~~~

### `PPTGame.trace_mul_nonneg`

[PPTGame.lean, line 121](../lean/PPTGame.lean#L121) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.trace_mul_nonneg : ∀ {I : Type} [inst : Fintype I] {A B : Matrix I I ℂ},
  A.PosSemidef → B.PosSemidef → 0 ≤ (A * B).trace
~~~

### `PPTGame.trace_mul_real`

[PPTGame.lean, line 128](../lean/PPTGame.lean#L128) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.trace_mul_real : ∀ {I : Type} [inst : Fintype I] {A B : Matrix I I ℂ},
  A.PosSemidef → B.PosSemidef → ↑(A * B).trace.re = (A * B).trace
~~~

### `PPTGame.local_sum`

[PPTGame.lean, line 134](../lean/PPTGame.lean#L134) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.local_sum : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {A : Type} [inst_2 : Fintype A]
  {E : A → Matrix I I ℂ}, ∑ a, E a = 1 → ∀ {R : Matrix I I ℂ}, R.trace = 1 → ∑ a, (E a * R).trace.re = 1
~~~

### `PPTGame.born_product`

[PPTGame.lean, line 144](../lean/PPTGame.lean#L144) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.born_product : ∀ {I : Type} [inst : Fintype I] {X Y E H : Matrix I I ℂ},
  X.PosSemidef →
    Y.PosSemidef →
      E.PosSemidef →
        H.PosSemidef →
          PPTGame.born (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) X Y) E H = (E * X).trace.re * (H * Y).trace.re
~~~

### `PPTGame.born_sum_right`

[PPTGame.lean, line 151](../lean/PPTGame.lean#L151) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.born_sum_right : ∀ {I : Type} [inst : Fintype I] {B : Type} [inst_1 : Fintype B] (R : Matrix (I × I) (I × I) ℂ)
  (E : Matrix I I ℂ) (H : B → Matrix I I ℂ), ∑ b, PPTGame.born R E (H b) = PPTGame.born R E (∑ b, H b)
~~~

### `PPTGame.born_sum_left`

[PPTGame.lean, line 160](../lean/PPTGame.lean#L160) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.born_sum_left : ∀ {I : Type} [inst : Fintype I] {A : Type} [inst_1 : Fintype A] (R : Matrix (I × I) (I × I) ℂ)
  (E : A → Matrix I I ℂ) (H : Matrix I I ℂ), ∑ a, PPTGame.born R (E a) H = PPTGame.born R (∑ a, E a) H
~~~

### `PPTGame.score_one`

[PPTGame.lean, line 179](../lean/PPTGame.lean#L179) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.score_one : ∀ {Q A B : Type} [inst : Fintype Q] [inst_1 : Fintype A] [inst_2 : Fintype B] [Nonempty Q]
  {V p : Q → Q → A → B → ℝ}, (∀ (q r : Q), ∑ a, ∑ b, V q r a b * p q r a b = 1) → PPTGame.score V p = 1
~~~

### `PPTGame.gap_pos`

[PPTGame.lean, line 186](../lean/PPTGame.lean#L186) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.gap_pos : ∀ {Q : Type} [inst : Fintype Q] [Nonempty Q], 0 < 1 / ↑(Fintype.card Q) ^ 2
~~~

### `PPTGame.pick_max`

[PPTGame.lean, line 191](../lean/PPTGame.lean#L191) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.pick_max : ∀ {A : Type} [inst : Fintype A] [Nonempty A] (p v : A → ℝ),
  (∀ (a : A), 0 ≤ p a) → ∑ a, p a = 1 → ∃ c, ∑ a, p a * v a ≤ v c
~~~

### `PPTGame.product_bound`

[PPTGame.lean, line 202](../lean/PPTGame.lean#L202) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.product_bound : ∀ {Q A B : Type} [inst : Fintype Q] [inst_1 : Fintype A] [inst_2 : Fintype B] [Nonempty Q]
  [Nonempty A] [Nonempty B] {V : Q → Q → A → B → ℝ},
  (∀ (f : Q → A) (g : Q → B), ∑ q, ∑ r, V q r (f q) (g r) ≤ ↑(Fintype.card Q) ^ 2 - 1) →
    ∀ (p : Q → A → ℝ) (s : Q → B → ℝ),
      (∀ (q : Q) (a : A), 0 ≤ p q a) →
        (∀ (r : Q) (b : B), 0 ≤ s r b) →
          (∀ (q : Q), ∑ a, p q a = 1) →
            (∀ (r : Q), ∑ b, s r b = 1) → (PPTGame.score V fun q r a b => p q a * s r b) ≤ 1 - 1 / ↑(Fintype.card Q) ^ 2
~~~

### `PPTGame.shared_bound`

[PPTGame.lean, line 235](../lean/PPTGame.lean#L235) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.shared_bound : ∀ {Q A B : Type} [inst : Fintype Q] [inst_1 : Fintype A] [inst_2 : Fintype B] [Nonempty Q]
  [Nonempty A] [Nonempty B] {V : Q → Q → A → B → ℝ},
  (∀ (f : Q → A) (g : Q → B), ∑ q, ∑ r, V q r (f q) (g r) ≤ ↑(Fintype.card Q) ^ 2 - 1) →
    ∀ {Ω : Type u_1} [inst_6 : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (p : Ω → Q → A → ℝ) (s : Ω → Q → B → ℝ),
      (∀ (z : Ω) (q : Q) (a : A), 0 ≤ p z q a) →
        (∀ (z : Ω) (r : Q) (b : B), 0 ≤ s z r b) →
          (∀ (z : Ω) (q : Q), ∑ a, p z q a = 1) →
            (∀ (z : Ω) (r : Q), ∑ b, s z r b = 1) →
              (∀ (q : Q) (a : A), Measurable fun z => p z q a) →
                (∀ (r : Q) (b : B), Measurable fun z => s z r b) →
                  (PPTGame.score V fun q r a b => ∫ (z : Ω), p z q a * s z r b ∂μ) ≤ 1 - 1 / ↑(Fintype.card Q) ^ 2
~~~

### `PPTGame.separable_bound`

[PPTGame.lean, line 298](../lean/PPTGame.lean#L298) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.separable_bound : ∀ {I : Type} [inst : Fintype I] {Q A B : Type} [inst_1 : Fintype Q] [inst_2 : Fintype A]
  [inst_3 : Fintype B] [inst_4 : DecidableEq I] [Nonempty Q] [Nonempty A] [Nonempty B] {V : Q → Q → A → B → ℝ},
  (∀ (f : Q → A) (g : Q → B), ∑ q, ∑ r, V q r (f q) (g r) ≤ ↑(Fintype.card Q) ^ 2 - 1) →
    ∀ {E : Q → A → Matrix I I ℂ} {H : Q → B → Matrix I I ℂ},
      (∀ (q : Q) (a : A), (E q a).PosSemidef) →
        (∀ (r : Q) (b : B), (H r b).PosSemidef) →
          (∀ (q : Q), ∑ a, E q a = 1) →
            (∀ (r : Q), ∑ b, H r b = 1) →
              ∀ {R : Matrix (I × I) (I × I) ℂ},
                R ∈ closure ((convexHull ℝ) (PPTGame.productStates I)) →
                  (PPTGame.bell V E H) R ≤ 1 - 1 / ↑(Fintype.card Q) ^ 2
~~~

### `PPTGame.pad_gives`

[PPTGame.lean, line 337](../lean/PPTGame.lean#L337) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.pad_gives : ∀ {I Q : Type} [inst : Fintype Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableEq I]
  {F : Q → BoundGame.Frame I},
  (∀ (q : Q), (F q).gives BoundGame.diag) → ∀ (q : Q), (PPTGame.pad F q).gives BoundGame.diag
~~~

### `PPTGame.pad_pick`

[PPTGame.lean, line 350](../lean/PPTGame.lean#L350) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.pad_pick : ∀ {I Q : Type} [inst : Fintype Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableEq I] [Nonempty I]
  {F : Q → BoundGame.Frame I},
  (∀ (q : Q), (F q).gives BoundGame.diag) →
    ∀ (q : Q) (a : (PPTGame.pad F q).L),
      ∃ c, (PPTGame.pad F q).w a = 0 ∨ (PPTGame.pad F q).w a = (F q).w c ∧ (PPTGame.pad F q).x a = (F q).x c
~~~

### `PPTGame.pad_bound`

[PPTGame.lean, line 361](../lean/PPTGame.lean#L361) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.pad_bound : ∀ {I T Q : Type} [inst : Fintype Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableEq I] [Nonempty I]
  [inst_4 : Fintype I] [inst_5 : Fintype T] {F G : Q → BoundGame.Frame I} {S : BoundGame.State I T},
  (∀ (q : Q), (F q).gives BoundGame.diag) →
    (∀ (r : Q), (G r).gives BoundGame.diag) →
      (∀ (a : (q : Q) → (F q).L) (b : (r : Q) → (G r).L),
          ∑ q, ∑ r, BoundGame.win S (F q) (G r) (a q) (b r) ≤ ↑(Fintype.card Q) ^ 2 - 1) →
        ∀ (f : Q → (q : Q) × (F q).L) (g : Q → (r : Q) × (G r).L),
          ∑ q, ∑ r, BoundGame.win S (PPTGame.pad F q) (PPTGame.pad G r) (f q) (g r) ≤ ↑(Fintype.card Q) ^ 2 - 1
~~~

### `PPTGame.mass_blocks`

[PPTGame.lean, line 386](../lean/PPTGame.lean#L386) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.mass_blocks : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] (K : Type) [inst_2 : DecidableEq K]
  [inst_3 : Fintype K] (S : BoundGame.State I T), (BoundGame.blocks K S).mass = ∏ x, S.mass
~~~

### `PPTGame.density_blocks`

[PPTGame.lean, line 396](../lean/PPTGame.lean#L396) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.density_blocks : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] (K : Type) [inst_2 : DecidableEq K]
  [inst_3 : Fintype K] (S : BoundGame.State I T) (i j a b : K → I),
  PPTGame.density (BoundGame.blocks K S) (i, j) (a, b) = ∏ k, PPTGame.density S (i k, j k) (a k, b k)
~~~

### `PPTGame.tiles_mass`

[PPTGame.lean, line 406](../lean/PPTGame.lean#L406) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.tiles_mass : BoundGame.Tiles.S.mass = 288
~~~

### `PPTGame.tiles_entries`

[PPTGame.lean, line 410](../lean/PPTGame.lean#L410) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.tiles_entries : ∀ (i j a b : BoundGame.Tiles.D),
  ∑ t, BoundGame.Tiles.S t i j * BoundGame.Tiles.S t a b =
    72 * ((if i = a ∧ j = b then 1 else 0) - ∑ k, PPTGame.tileProjector k i j a b)
~~~

### `PPTGame.tiles_density`

[PPTGame.lean, line 416](../lean/PPTGame.lean#L416) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.tiles_density : ∀ (i j a b : BoundGame.Tiles.D),
  PPTGame.density BoundGame.Tiles.S (i, j) (a, b) =
    ↑(((if i = a ∧ j = b then 1 else 0) - ∑ k, PPTGame.tileProjector k i j a b) / 4)
~~~

### `PPTGame.tiles_power_entries`

[PPTGame.lean, line 423](../lean/PPTGame.lean#L423) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.tiles_power_entries : ∀ (n : ℕ) (i j a b : Fin n → BoundGame.Cell → BoundGame.Tiles.D),
  PPTGame.density (BoundGame.tilesPower n) (i, j) (a, b) =
    ∏ k, ∏ c, PPTGame.density BoundGame.Tiles.S (i k c, j k c) (a k c, b k c)
~~~

### `PPTGame.HasPerfectGame.entangled`

[PPTGame.lean, line 470](../lean/PPTGame.lean#L470) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.HasPerfectGame.entangled : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {R : Matrix (I × I) (I × I) ℂ}, PPTGame.HasPerfectGame R → R ∉ closure ((convexHull ℝ) (PPTGame.productStates I))
~~~

### `PPTGame.prob_real`

[PPTGame.lean, line 482](../lean/PPTGame.lean#L482) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.prob_real : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] (S : BoundGame.State I T)
  (F G : BoundGame.Frame I) (a : F.L) (b : G.L),
  PPTGame.born (PPTGame.density S) (PPTGame.effect F a) (PPTGame.effect G b) = ↑(BoundGame.prob S F G a b)
~~~

### `PPTGame.accept_iff`

[PPTGame.lean, line 487](../lean/PPTGame.lean#L487) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.accept_iff : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S →
    ∀ (F G : BoundGame.Frame I) (a : F.L) (b : G.L),
      ↑(BoundGame.win S F G a b) = 1 ↔ 0 < PPTGame.born (PPTGame.density S) (PPTGame.effect F a) (PPTGame.effect G b)
~~~

### `PPTGame.of_frames`

[PPTGame.lean, line 497](../lean/PPTGame.lean#L497) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.of_frames : ∀ {I T : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype T]
  {S : BoundGame.State I T},
  BoundGame.Alive S →
    ∀ {Q : Type} [inst_3 : Fintype Q] [nq : Nonempty Q] {F G : Q → BoundGame.Frame I},
      (∀ (q : Q), (F q).gives BoundGame.diag) →
        (∀ (r : Q), (G r).gives BoundGame.diag) →
          (∀ (a : (q : Q) → (F q).L) (b : (r : Q) → (G r).L),
              ∑ q, ∑ r, BoundGame.win S (F q) (G r) (a q) (b r) ≤ ↑(Fintype.card Q) ^ 2 - 1) →
            PPTGame.GameOn (PPTGame.density S) Q
~~~

### `PPTGame.of_perfect`

[PPTGame.lean, line 553](../lean/PPTGame.lean#L553) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.of_perfect : ∀ {I T : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype T]
  {S : BoundGame.State I T}, BoundGame.Alive S → BoundGame.Perfect S → PPTGame.HasPerfectGame (PPTGame.density S)
~~~

### `PPTGame.singleton_product`

[PPTGame.lean, line 563](../lean/PPTGame.lean#L563) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.singleton_product : ∀ {I : Type} [inst : Fintype I] [DecidableEq I] [Subsingleton I] [Nonempty I]
  {R : Matrix (I × I) (I × I) ℂ}, R.trace = 1 → R ∈ closure ((convexHull ℝ) (PPTGame.productStates I))
~~~

### `PPTGame.tiles_power_pos`

[PPTGame.lean, line 583](../lean/PPTGame.lean#L583) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.tiles_power_pos : ∀ {n : ℕ}, PPTGame.HasPerfectGame (PPTGame.density (BoundGame.tilesPower n)) → 0 < n
~~~

### `PPTGame.tiles_strategy`

[PPTGame.lean, line 591](../lean/PPTGame.lean#L591) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.tiles_strategy : ∃ n,
  0 < n ∧
    (PPTGame.density (BoundGame.tilesPower n)).PosSemidef ∧
      (PPTGame.density (BoundGame.tilesPower n)).trace = 1 ∧
        PPTGame.ptA (PPTGame.density (BoundGame.tilesPower n)) = PPTGame.density (BoundGame.tilesPower n) ∧
          PPTGame.ptB (PPTGame.density (BoundGame.tilesPower n)) = PPTGame.density (BoundGame.tilesPower n) ∧
            PPTGame.density (BoundGame.tilesPower n) ∉
                closure ((convexHull ℝ) (PPTGame.productStates (Fin n → BoundGame.Cell → BoundGame.Tiles.D))) ∧
              PPTGame.HasPerfectGame (PPTGame.density (BoundGame.tilesPower n))
~~~

### `PPTGame.exists_ppt_strategy`

[PPTGame.lean, line 604](../lean/PPTGame.lean#L604) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.exists_ppt_strategy : ∃ I x x_1,
  ∃ (_ : Nonempty I),
    ∃ R,
      R.PosSemidef ∧
        R.trace = 1 ∧
          PPTGame.ptA R = R ∧
            PPTGame.ptB R = R ∧
              (PPTGame.ptA R).PosSemidef ∧
                (PPTGame.ptB R).PosSemidef ∧
                  R ∉ closure ((convexHull ℝ) (PPTGame.productStates I)) ∧ PPTGame.HasPerfectGame R
~~~

### `PPTGame.ptB_filter`

[PPTGame.lean, line 622](../lean/PPTGame.lean#L622) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.ptB_filter : ∀ {I J U W : Type} [inst : Fintype I] [inst_1 : Fintype J] (R : Matrix (I × J) (I × J) ℂ)
  (A : Matrix U I ℂ) (B : Matrix W J ℂ),
  PPTGame.ptB
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B * R *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B).conjTranspose) =
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A (B.map Star.star) * PPTGame.ptB R *
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A (B.map Star.star)).conjTranspose
~~~

### `PPTGame.ptB_separable_map`

[PPTGame.lean, line 641](../lean/PPTGame.lean#L641) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.ptB_separable_map : ∀ {I J U W L : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : Fintype L]
  [Finite U] [Finite W] {R : Matrix (I × J) (I × J) ℂ},
  (PPTGame.ptB R).PosSemidef →
    ∀ (A : L → Matrix U I ℂ) (B : L → Matrix W J ℂ),
      (PPTGame.ptB
          (∑ l,
            Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (A l) (B l) * R *
              (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (A l) (B l)).conjTranspose)).PosSemidef
~~~

### `PPTGame.ppt_singlet_bound`

[PPTGame.lean, line 664](../lean/PPTGame.lean#L664) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.ppt_singlet_bound : ∀ {R : Matrix (PPTGame.Bit × PPTGame.Bit) (PPTGame.Bit × PPTGame.Bit) ℂ},
  (PPTGame.ptB R).PosSemidef → (PPTGame.singlet * R).trace.re ≤ R.trace.re / 2
~~~

### `PPTGame.filtered_bound`

[PPTGame.lean, line 691](../lean/PPTGame.lean#L691) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.filtered_bound : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S →
    BoundGame.PT S →
      ∀ {R : Matrix (PPTGame.Bit × PPTGame.Bit) (PPTGame.Bit × PPTGame.Bit) ℂ},
        R ∈ closure (PPTGame.filtered S) → (PPTGame.singlet * R).trace.re ≤ R.trace.re / 2
~~~

### `PPTGame.success_fidelity`

[PPTGame.lean, line 704](../lean/PPTGame.lean#L704) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.success_fidelity : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S →
    BoundGame.PT S →
      ∀ {R : Matrix (PPTGame.Bit × PPTGame.Bit) (PPTGame.Bit × PPTGame.Bit) ℂ},
        R ∈ closure (PPTGame.filtered S) → 0 < R.trace.re → (PPTGame.singlet * R).trace.re / R.trace.re ≤ 1 / 2
~~~

### `PPTGame.singlet_checks`

[PPTGame.lean, line 710](../lean/PPTGame.lean#L710) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.singlet_checks : PPTGame.singlet.PosSemidef ∧
  PPTGame.singlet.trace = 1 ∧ PPTGame.singlet * PPTGame.singlet = PPTGame.singlet
~~~

### `PPTGame.no_singlet`

[PPTGame.lean, line 720](../lean/PPTGame.lean#L720) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.no_singlet : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S → BoundGame.PT S → PPTGame.singlet ∉ closure (PPTGame.filtered S)
~~~

### `PPTGame.perfect_bound_entanglement`

[PPTGame.lean, line 728](../lean/PPTGame.lean#L728) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.perfect_bound_entanglement : ∃ n,
  0 < n ∧
    (PPTGame.density (BoundGame.tilesPower n)).PosSemidef ∧
      (PPTGame.density (BoundGame.tilesPower n)).trace = 1 ∧
        PPTGame.ptA (PPTGame.density (BoundGame.tilesPower n)) = PPTGame.density (BoundGame.tilesPower n) ∧
          PPTGame.ptB (PPTGame.density (BoundGame.tilesPower n)) = PPTGame.density (BoundGame.tilesPower n) ∧
            PPTGame.density (BoundGame.tilesPower n) ∉
                closure ((convexHull ℝ) (PPTGame.productStates (Fin n → BoundGame.Cell → BoundGame.Tiles.D))) ∧
              PPTGame.HasPerfectGame (PPTGame.density (BoundGame.tilesPower n)) ∧
                PPTGame.singlet ∉ closure (PPTGame.filtered (BoundGame.tilesPower n)) ∧
                  ∀ R ∈ closure (PPTGame.filtered (BoundGame.tilesPower n)),
                    0 < R.trace.re → (PPTGame.singlet * R).trace.re / R.trace.re ≤ 1 / 2
~~~

### `PPTGame.Quantitative.realM_injective`

[PPTGame.lean, line 760](../lean/PPTGame.lean#L760) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.realM_injective : ∀ {I : Type}, Function.Injective PPTGame.Quantitative.realM
~~~

### `PPTGame.Quantitative.realM_diag`

[PPTGame.lean, line 766](../lean/PPTGame.lean#L766) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.realM_diag : ∀ {I : Type} [inst : DecidableEq I], PPTGame.Quantitative.realM BoundGame.diag = 1
~~~

### `PPTGame.Quantitative.realM_add`

[PPTGame.lean, line 771](../lean/PPTGame.lean#L771) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.realM_add : ∀ {I : Type} (A B : BoundGame.M I),
  PPTGame.Quantitative.realM (A + B) = PPTGame.Quantitative.realM A + PPTGame.Quantitative.realM B
~~~

### `PPTGame.Quantitative.realM_sub`

[PPTGame.lean, line 775](../lean/PPTGame.lean#L775) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.realM_sub : ∀ {I : Type} (A B : BoundGame.M I),
  PPTGame.Quantitative.realM (A - B) = PPTGame.Quantitative.realM A - PPTGame.Quantitative.realM B
~~~

### `PPTGame.Quantitative.realM_smul`

[PPTGame.lean, line 779](../lean/PPTGame.lean#L779) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.realM_smul : ∀ {I : Type} (c : ℚ) (A : BoundGame.M I),
  PPTGame.Quantitative.realM (c • A) = ↑c • PPTGame.Quantitative.realM A
~~~

### `PPTGame.Quantitative.realM_zero`

[PPTGame.lean, line 783](../lean/PPTGame.lean#L783) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.realM_zero : ∀ {I : Type}, PPTGame.Quantitative.realM 0 = 0
~~~

### `PPTGame.Quantitative.cone_psd`

[PPTGame.lean, line 787](../lean/PPTGame.lean#L787) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.cone_psd : ∀ {I : Type} [Fintype I] {P : BoundGame.V I → Prop} {A : BoundGame.M I},
  BoundGame.Cone P A → (PPTGame.Quantitative.realM A).PosSemidef
~~~

### `PPTGame.Quantitative.peel_add`

[PPTGame.lean, line 805](../lean/PPTGame.lean#L805) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.peel_add : ∀ {I : Type} {A : BoundGame.M I} {k : I},
  0 ≤ A k k → BoundGame.Positive (PPTGame.Quantitative.peel A k) → BoundGame.Positive A
~~~

### `PPTGame.Quantitative.peel_psd`

[PPTGame.lean, line 811](../lean/PPTGame.lean#L811) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.peel_psd : ∀ {I : Type} [Fintype I] {A : BoundGame.M I},
  (PPTGame.Quantitative.realM A).PosSemidef →
    ∀ (k : I), (PPTGame.Quantitative.realM (PPTGame.Quantitative.peel A k)).PosSemidef
~~~

### `PPTGame.Quantitative.psd_cone`

[PPTGame.lean, line 843](../lean/PPTGame.lean#L843) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.psd_cone : ∀ {I : Type} [Fintype I] {A : BoundGame.M I},
  (PPTGame.Quantitative.realM A).PosSemidef → BoundGame.Positive A
~~~

### `PPTGame.Quantitative.gram_matrix`

[PPTGame.lean, line 895](../lean/PPTGame.lean#L895) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.gram_matrix : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (w : I → ℚ)
  (x : I → BoundGame.V I),
  PPTGame.Quantitative.realM (PPTGame.Quantitative.gram w x) =
    (PPTGame.Quantitative.col x * Matrix.diagonal fun r => ↑(w r)) * (PPTGame.Quantitative.col x).transpose
~~~

### `PPTGame.Quantitative.gram_cone`

[PPTGame.lean, line 905](../lean/PPTGame.lean#L905) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.gram_cone : ∀ {I : Type} [inst : Fintype I] {P : BoundGame.V I → Prop} {w : I → ℚ}
  {x : I → BoundGame.V I},
  (∀ (r : I), 0 ≤ w r) → (∀ (r : I), P (x r)) → BoundGame.Cone P (PPTGame.Quantitative.gram w x)
~~~

### `PPTGame.Quantitative.Dual.FG`

[PPTGame.lean, line 918](../lean/PPTGame.lean#L918) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.Dual.FG : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {D : PPTGame.Quantitative.Twins I}, PPTGame.Quantitative.Dual D → D.F * D.G = 1
~~~

### `PPTGame.Quantitative.Dual.psd`

[PPTGame.lean, line 944](../lean/PPTGame.lean#L944) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.Dual.psd : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {D : PPTGame.Quantitative.Twins I}, PPTGame.Quantitative.Dual D → D.F.PosSemidef ∧ D.G.PosSemidef
~~~

### `PPTGame.Quantitative.root30_sq`

[PPTGame.lean, line 959](../lean/PPTGame.lean#L959) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.root30_sq : √30 ^ 2 = 30
~~~

### `PPTGame.Quantitative.alpha_pos`

[PPTGame.lean, line 961](../lean/PPTGame.lean#L961) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.alpha_pos : 0 < PPTGame.Quantitative.alpha
~~~

### `PPTGame.Quantitative.cap_pos`

[PPTGame.lean, line 963](../lean/PPTGame.lean#L963) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.cap_pos : 0 < PPTGame.Quantitative.cap
~~~

### `PPTGame.Quantitative.cap_eq`

[PPTGame.lean, line 965](../lean/PPTGame.lean#L965) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.cap_eq : 36 * PPTGame.Quantitative.alpha ^ 4 = PPTGame.Quantitative.cap
~~~

### `PPTGame.Quantitative.unscale_psd`

[PPTGame.lean, line 973](../lean/PPTGame.lean#L973) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.unscale_psd : ∀ {I : Type} {c : ℝ},
  0 < c → ∀ {X : Matrix I I ℝ}, (c • X).PosSemidef → X.PosSemidef
~~~

### `PPTGame.Quantitative.local_bound`

[PPTGame.lean, line 979](../lean/PPTGame.lean#L979) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.local_bound : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {X Y : Matrix I I ℝ},
  X.PosSemidef →
    Y.PosSemidef →
      X * Y = 1 → ∀ {a b : ℝ}, 0 ≤ b → a * b = 6 → a • X + b • Y ≤ 12 • 1 → X ≤ (b * PPTGame.Quantitative.alpha) • 1
~~~

### `PPTGame.Quantitative.reciprocal_bound`

[PPTGame.lean, line 1013](../lean/PPTGame.lean#L1013) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.reciprocal_bound : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {X Y : Matrix I I ℝ},
  X * Y = 1 → X ≤ PPTGame.Quantitative.cap • 1 → Y ≤ PPTGame.Quantitative.cap • 1 → X + Y ≤ 482 • 1
~~~

### `PPTGame.Quantitative.polarized_cone`

[PPTGame.lean, line 1044](../lean/PPTGame.lean#L1044) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.polarized_cone : ∀ {I : Type} [inst : Fintype I] {D : PPTGame.Quantitative.Twins I},
  (∀ (i : I), 0 < D.w i) →
    ∀ {P : BoundGame.V I → Prop},
      (∀ (r : I) (a b : ℚ), P (a • D.x r + b • D.y r)) →
        ∀ (t : ℚ), BoundGame.Cone P (PPTGame.Quantitative.polarized D t)
~~~

### `PPTGame.Quantitative.polarized_eq`

[PPTGame.lean, line 1051](../lean/PPTGame.lean#L1051) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.polarized_eq : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {D : PPTGame.Quantitative.Twins I},
  PPTGame.Quantitative.Dual D →
    ∀ (t : ℚ),
      t ^ 2 = 1 →
        4 • PPTGame.Quantitative.polarized D t =
          PPTGame.Quantitative.gram D.w D.x + PPTGame.Quantitative.gram (fun i => (D.w i)⁻¹) D.y +
            (2 * t) • BoundGame.diag
~~~

### `PPTGame.Quantitative.split_at_121`

[PPTGame.lean, line 1071](../lean/PPTGame.lean#L1071) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.split_at_121 : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {D : PPTGame.Quantitative.Twins I},
  PPTGame.Quantitative.Bounded D PPTGame.Quantitative.cap PPTGame.Quantitative.cap →
    ∀ {P : BoundGame.V I → Prop}, (∀ (r : I) (a b : ℚ), P (a • D.x r + b • D.y r)) → ∃ s, s.p = 1 / 121
~~~

### `PPTGame.Quantitative.branch_dual`

[PPTGame.lean, line 1134](../lean/PPTGame.lean#L1134) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.branch_dual : ∀ {I J : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] {D : PPTGame.Quantitative.Twins I} {E : I → PPTGame.Quantitative.Twins J},
  PPTGame.Quantitative.Dual D →
    (∀ (i : I), PPTGame.Quantitative.Dual (E i)) → PPTGame.Quantitative.Dual (PPTGame.Quantitative.branch D E)
~~~

### `PPTGame.Quantitative.branch_gram`

[PPTGame.lean, line 1152](../lean/PPTGame.lean#L1152) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.branch_gram : ∀ {I J : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] {x : I → BoundGame.V I} {w : I → ℚ} {y : I → J → BoundGame.V J} {v : I → J → ℚ} {a c : ℝ},
  (∀ (i : I), 0 < w i) →
    0 ≤ c →
      PPTGame.Quantitative.realM (PPTGame.Quantitative.gram w x) ≤ a • 1 →
        (∀ (r : I), PPTGame.Quantitative.realM (PPTGame.Quantitative.gram (v r) (y r)) ≤ c • 1) →
          PPTGame.Quantitative.realM
              (PPTGame.Quantitative.gram (fun r => w r.1 * v r.1 r.2) fun r =>
                PPTGame.Quantitative.pairVec (x r.1) (y r.1 r.2)) ≤
            (a * c) • 1
~~~

### `PPTGame.Quantitative.branch_bounded`

[PPTGame.lean, line 1189](../lean/PPTGame.lean#L1189) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.branch_bounded : ∀ {I J : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] {D : PPTGame.Quantitative.Twins I} {E : I → PPTGame.Quantitative.Twins J} {a b c d : ℝ},
  0 ≤ c →
    0 ≤ d →
      PPTGame.Quantitative.Bounded D a b →
        (∀ (i : I), PPTGame.Quantitative.Bounded (E i) c d) →
          PPTGame.Quantitative.Bounded (PPTGame.Quantitative.branch D E) (a * c) (b * d)
~~~

### `PPTGame.Quantitative.checked_pos`

[PPTGame.lean, line 1212](../lean/PPTGame.lean#L1212) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.checked_pos : ∀ {A : BoundGame.M BoundGame.Tiles.D},
  PPTGame.Quantitative.checked A → BoundGame.Positive A
~~~

### `PPTGame.Quantitative.tables`

[PPTGame.lean, line 1239](../lean/PPTGame.lean#L1239) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.tables : ∀ (s : Bool) (i j k : BoundGame.Tiles.J),
  i < j →
    j < k →
      have T :=
        PPTGame.Quantitative.triple (PPTGame.Quantitative.family s i) (PPTGame.Quantitative.family s j)
          (PPTGame.Quantitative.family s k);
      PPTGame.Quantitative.Dual T ∧ PPTGame.Quantitative.checked (PPTGame.Quantitative.slack T)
~~~

### `PPTGame.Quantitative.triple_bound`

[PPTGame.lean, line 1245](../lean/PPTGame.lean#L1245) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.triple_bound : ∀ {T : PPTGame.Quantitative.Twins BoundGame.Tiles.D},
  PPTGame.Quantitative.Dual T →
    PPTGame.Quantitative.checked (PPTGame.Quantitative.slack T) →
      PPTGame.Quantitative.Bounded T PPTGame.Quantitative.alpha (6 * PPTGame.Quantitative.alpha)
~~~

### `PPTGame.Quantitative.picks_glue`

[PPTGame.lean, line 1278](../lean/PPTGame.lean#L1278) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.picks_glue : ∀ {I J K L : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] {P : K → BoundGame.V I → BoundGame.V I → Prop} {R : L → BoundGame.V J → BoundGame.V J → Prop}
  {a b c d : ℝ} {p : K → Prop} {q : K × L → Prop},
  0 ≤ c →
    0 ≤ d →
      PPTGame.Quantitative.Picks P p a b →
        (∀ (k : K), p k → PPTGame.Quantitative.Picks R (fun l => q (k, l)) c d) →
          PPTGame.Quantitative.Picks (PPTGame.Quantitative.glue P R) q (a * c) (b * d)
~~~

### `PPTGame.Quantitative.either_glue`

[PPTGame.lean, line 1291](../lean/PPTGame.lean#L1291) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.either_glue : ∀ {I J K L : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] {P R : K → BoundGame.V I → BoundGame.V I → Prop}
  {P' R' : L → BoundGame.V J → BoundGame.V J → Prop} {a b c d e f g h : ℝ},
  0 ≤ e →
    0 ≤ f →
      0 ≤ g →
        0 ≤ h →
          PPTGame.Quantitative.EitherSide P R a b c d →
            PPTGame.Quantitative.EitherSide P' R' e f g h →
              PPTGame.Quantitative.EitherSide (PPTGame.Quantitative.glue P P') (PPTGame.Quantitative.glue R R') (a * e)
                (b * f) (c * g) (d * h)
~~~

### `PPTGame.Quantitative.swap_bounded`

[PPTGame.lean, line 1302](../lean/PPTGame.lean#L1302) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.swap_bounded : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {D : PPTGame.Quantitative.Twins I} {a b : ℝ},
  PPTGame.Quantitative.Bounded D a b → PPTGame.Quantitative.Bounded { x := D.y, y := D.x, w := fun i => (D.w i)⁻¹ } b a
~~~

### `PPTGame.Quantitative.cost_pos`

[PPTGame.lean, line 1320](../lean/PPTGame.lean#L1320) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.cost_pos : ∀ (b : Bool), 0 ≤ PPTGame.Quantitative.cost b
~~~

### `PPTGame.Quantitative.pick_triple`

[PPTGame.lean, line 1323](../lean/PPTGame.lean#L1323) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.pick_triple : ∀ (s b : Bool) (p : BoundGame.Tiles.J → Prop) {i j k : BoundGame.Tiles.J},
  i < j →
    j < k →
      p i →
        p j →
          p k →
            PPTGame.Quantitative.Picks (PPTGame.Quantitative.tag b (PPTGame.Quantitative.family s)) p
              (PPTGame.Quantitative.cost b) (PPTGame.Quantitative.cost !b)
~~~

### `PPTGame.Quantitative.slot`

[PPTGame.lean, line 1338](../lean/PPTGame.lean#L1338) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.slot : ∀ (b d : Bool),
  PPTGame.Quantitative.EitherSide (PPTGame.Quantitative.tag b BoundGame.Tiles.u)
    (PPTGame.Quantitative.tag d BoundGame.Tiles.v) (PPTGame.Quantitative.cost b) (PPTGame.Quantitative.cost !b)
    (PPTGame.Quantitative.cost d) (PPTGame.Quantitative.cost !d)
~~~

### `PPTGame.Quantitative.four_slots`

[PPTGame.lean, line 1362](../lean/PPTGame.lean#L1362) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.four_slots : PPTGame.Quantitative.EitherSide (PPTGame.Quantitative.grid Prod.fst BoundGame.Tiles.u)
  (PPTGame.Quantitative.grid Prod.snd BoundGame.Tiles.v) PPTGame.Quantitative.cap PPTGame.Quantitative.cap
  PPTGame.Quantitative.cap PPTGame.Quantitative.cap
~~~

### `PPTGame.Quantitative.relabel_le`

[PPTGame.lean, line 1386](../lean/PPTGame.lean#L1386) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.relabel_le : ∀ {I J : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] (e : J ≃ I) {w : I → ℚ} {x : I → BoundGame.V I} {c : ℝ},
  PPTGame.Quantitative.realM (PPTGame.Quantitative.gram w x) ≤ c • 1 →
    PPTGame.Quantitative.realM (PPTGame.Quantitative.gram (fun r => w (e r)) fun r i => x (e r) (e i)) ≤ c • 1
~~~

### `PPTGame.Quantitative.relabel_bounded`

[PPTGame.lean, line 1399](../lean/PPTGame.lean#L1399) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.relabel_bounded : ∀ {I J : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] (e : J ≃ I) {D : PPTGame.Quantitative.Twins I} {a b : ℝ},
  PPTGame.Quantitative.Bounded D a b → PPTGame.Quantitative.Bounded (PPTGame.Quantitative.relabel e D) a b
~~~

### `PPTGame.Quantitative.ten_four`

[PPTGame.lean, line 1426](../lean/PPTGame.lean#L1426) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.ten_four : ∀ (w : PPTGame.Quantitative.Quad (BoundGame.V BoundGame.Tiles.D)),
  BoundGame.ten (PPTGame.Quantitative.unpack w) =
    PPTGame.Quantitative.pairVec w.1
        (PPTGame.Quantitative.pairVec w.2.1 (PPTGame.Quantitative.pairVec w.2.2.1 w.2.2.2)) ∘
      ⇑(PPTGame.Quantitative.coords BoundGame.Tiles.D)
~~~

### `PPTGame.Quantitative.grid_plane`

[PPTGame.lean, line 1432](../lean/PPTGame.lean#L1432) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.grid_plane : ∀ {b : BoundGame.Cell → Bool} {f : BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D}
  {w : PPTGame.Quantitative.Quad BoundGame.Tiles.J} {x y : BoundGame.V (PPTGame.Quantitative.Quad BoundGame.Tiles.D)},
  PPTGame.Quantitative.grid b f w x y →
    ∀ (a d : ℚ),
      BoundGame.plane b f (PPTGame.Quantitative.unpack w)
        (a • x ∘ ⇑(PPTGame.Quantitative.coords BoundGame.Tiles.D) +
          d • y ∘ ⇑(PPTGame.Quantitative.coords BoundGame.Tiles.D))
~~~

### `PPTGame.Quantitative.picks_to_split`

[PPTGame.lean, line 1449](../lean/PPTGame.lean#L1449) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.picks_to_split : ∀ {b : BoundGame.Cell → Bool}
  {f : BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D} {c : PPTGame.Quantitative.Quad BoundGame.Tiles.J → Bool}
  {p : PPTGame.Quantitative.Quad BoundGame.Tiles.J → Prop} {t : Bool},
  (∀ (w : PPTGame.Quantitative.Quad BoundGame.Tiles.J), p w → c w = t) →
    PPTGame.Quantitative.Picks (PPTGame.Quantitative.grid b f) p PPTGame.Quantitative.cap PPTGame.Quantitative.cap →
      ∃ s, s.p = 1 / 121
~~~

### `PPTGame.Quantitative.one_block`

[PPTGame.lean, line 1459](../lean/PPTGame.lean#L1459) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.one_block : ∀ (c : PPTGame.Quantitative.Quad BoundGame.Tiles.J → Bool),
  (∃ s, s.p = 1 / 121) ∨ ∃ s, s.p = 1 / 121
~~~

### `PPTGame.Quantitative.threshold_cover`

[PPTGame.lean, line 1474](../lean/PPTGame.lean#L1474) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.threshold_cover : ∀ {I K : Type} [inst : Fintype K] [DecidableEq K] [Fintype I]
  [inst_3 : DecidableEq I] {P : K → BoundGame.V I → Prop} (s : Finset K),
  121 ≤ s.card → (∀ k ∈ s, ∃ a, a.p = 1 / 121) → BoundGame.Cone (BoundGame.hits P) BoundGame.diag
~~~

### `PPTGame.Quantitative.two_sides`

[PPTGame.lean, line 1489](../lean/PPTGame.lean#L1489) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.two_sides : ∀ {I K : Type} [inst : Fintype K] [DecidableEq K] [Fintype I] [inst_3 : DecidableEq I]
  {P R : K → BoundGame.V I → Prop},
  Fintype.card K = 241 →
    (∀ (k : K), (∃ a, a.p = 1 / 121) ∨ ∃ b, b.p = 1 / 121) →
      BoundGame.Cone (BoundGame.hits P) BoundGame.diag ∨ BoundGame.Cone (BoundGame.hits R) BoundGame.diag
~~~

### `PPTGame.Quantitative.fixed_game`

[PPTGame.lean, line 1510](../lean/PPTGame.lean#L1510) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Quantitative.fixed_game : ∀ {I T K L : Type} [inst : Fintype K] [inst_1 : DecidableEq K] [inst_2 : Fintype L]
  [inst_3 : DecidableEq L] [inst_4 : Fintype I] [inst_5 : DecidableEq I] [inst_6 : Fintype T]
  {P R : L → BoundGame.V I → Prop} {S : BoundGame.State I T},
  BoundGame.Alive S →
    Fintype.card K = 241 →
      (∀ (j : L) (x y : BoundGame.V I), P j x → R j y → BoundGame.blocked S x y) →
        (∀ (c : L → Bool), (∃ a, a.p = 1 / 121) ∨ ∃ b, b.p = 1 / 121) →
          PPTGame.GameOn (PPTGame.density (BoundGame.blocks K S)) (K → L → Bool)
~~~

### `PPTGame.Quantitative.question_count`

[PPTGame.lean, line 1542](../lean/PPTGame.lean#L1542) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.question_count : Fintype.card PPTGame.Quantitative.Questions = 2 ^ 150625
~~~

### `PPTGame.Quantitative.tiles_964`

[PPTGame.lean, line 1546](../lean/PPTGame.lean#L1546) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.tiles_964 : PPTGame.GameOn (PPTGame.density (BoundGame.tilesPower 241))
  PPTGame.Quantitative.Questions
~~~

### `PPTGame.Quantitative.question_pairs`

[PPTGame.lean, line 1555](../lean/PPTGame.lean#L1555) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.question_pairs : Fintype.card PPTGame.Quantitative.Questions ^ 2 = 2 ^ 301250
~~~

### `PPTGame.Quantitative.local_dimension`

[PPTGame.lean, line 1558](../lean/PPTGame.lean#L1558) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.local_dimension : Fintype.card (Fin 241 → BoundGame.Cell → BoundGame.Tiles.D) = 3 ^ 964
~~~

### `PPTGame.Quantitative.uniform_gap`

[PPTGame.lean, line 1562](../lean/PPTGame.lean#L1562) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.uniform_gap : 1 / ↑(Fintype.card PPTGame.Quantitative.Questions) ^ 2 = 1 / 2 ^ 301250
~~~

### `PPTGame.Quantitative.explicit_bound_entanglement`

[PPTGame.lean, line 1567](../lean/PPTGame.lean#L1567) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Quantitative.explicit_bound_entanglement : Fintype.card PPTGame.Quantitative.Questions = 2 ^ 150625 ∧
  Fintype.card (Fin 241 → BoundGame.Cell → BoundGame.Tiles.D) = 3 ^ 964 ∧
    (PPTGame.density (BoundGame.tilesPower 241)).PosSemidef ∧
      (PPTGame.density (BoundGame.tilesPower 241)).trace = 1 ∧
        PPTGame.ptA (PPTGame.density (BoundGame.tilesPower 241)) = PPTGame.density (BoundGame.tilesPower 241) ∧
          PPTGame.ptB (PPTGame.density (BoundGame.tilesPower 241)) = PPTGame.density (BoundGame.tilesPower 241) ∧
            PPTGame.density (BoundGame.tilesPower 241) ∉
                closure ((convexHull ℝ) (PPTGame.productStates (Fin 241 → BoundGame.Cell → BoundGame.Tiles.D))) ∧
              PPTGame.GameOn (PPTGame.density (BoundGame.tilesPower 241)) PPTGame.Quantitative.Questions ∧
                1 / ↑(Fintype.card PPTGame.Quantitative.Questions) ^ 2 = 1 / 2 ^ 301250 ∧
                  PPTGame.singlet ∉ closure (PPTGame.filtered (BoundGame.tilesPower 241)) ∧
                    ∀ R ∈ closure (PPTGame.filtered (BoundGame.tilesPower 241)),
                      0 < R.trace.re → (PPTGame.singlet * R).trace.re / R.trace.re ≤ 1 / 2
~~~

### `PPTGame.alive_iff`

[PPTGame.lean, line 1593](../lean/PPTGame.lean#L1593) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.alive_iff : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S ↔ 0 < S.mass
~~~

### `PPTGame.prob_zero_iff`

[PPTGame.lean, line 1603](../lean/PPTGame.lean#L1603) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.prob_zero_iff : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S →
    ∀ (F G : BoundGame.Frame I) (a : F.L) (b : G.L),
      BoundGame.prob S F G a b = 0 ↔ F.w a = 0 ∨ G.w b = 0 ∨ BoundGame.blocked S (F.x a) (G.x b)
~~~

### `PPTGame.pt_iff`

[PPTGame.lean, line 1627](../lean/PPTGame.lean#L1627) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.pt_iff : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S → (BoundGame.PT S ↔ PPTGame.ptB (PPTGame.density S) = PPTGame.density S)
~~~

### `PPTGame.tiles_orthogonal`

[PPTGame.lean, line 1635](../lean/PPTGame.lean#L1635) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.tiles_orthogonal : ∀ (s t : BoundGame.Tiles.T),
  ∑ i, ∑ j, BoundGame.Tiles.S s i j * BoundGame.Tiles.S t i j = if s = t then 72 else 0
~~~

### `PPTGame.tiles_kernel_gram`

[PPTGame.lean, line 1640](../lean/PPTGame.lean#L1640) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.tiles_kernel_gram : ∀ (a b : BoundGame.Tiles.J),
  ∑ i, ∑ j, BoundGame.Tiles.u a i * BoundGame.Tiles.v a j * (BoundGame.Tiles.u b i * BoundGame.Tiles.v b j) =
    if a = b then if a = 4 then 9 else 2 else 0
~~~

### `PPTGame.filter_success`

[PPTGame.lean, line 1648](../lean/PPTGame.lean#L1648) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.filter_success : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] {S : BoundGame.State I T},
  BoundGame.Alive S →
    ∀ (m : ℕ),
      ∃ A B,
        0 <
            (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B * PPTGame.density (BoundGame.blocks (Fin m) S) *
                  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B).conjTranspose).trace.re ∧
          Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B * PPTGame.density (BoundGame.blocks (Fin m) S) *
              (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B).conjTranspose ∈
            PPTGame.filtered S
~~~

### `PPTGame.SelectionGame.binary`

[PPTGame.lean, line 1711](../lean/PPTGame.lean#L1711) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.binary : ∀ (q r : PPTGame.SelectionGame.Question) (a b : PPTGame.SelectionGame.Answer),
  PPTGame.SelectionGame.payoff q r a b = 0 ∨ PPTGame.SelectionGame.payoff q r a b = 1
~~~

### `PPTGame.SelectionGame.step_injective`

[PPTGame.lean, line 1716](../lean/PPTGame.lean#L1716) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.step_injective : ∀ {m n : ℕ} {Q A L : Type} {p : Q → A → L},
  (∀ (q : Q), Function.Injective (p q)) →
    ∀ (q : PPTGame.SelectionGame.Node m n Q), Function.Injective (PPTGame.SelectionGame.step p q)
~~~

### `PPTGame.SelectionGame.position_injective`

[PPTGame.lean, line 1723](../lean/PPTGame.lean#L1723) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.position_injective : ∀ (q : PPTGame.SelectionGame.Question),
  Function.Injective (PPTGame.SelectionGame.position q)
~~~

### `PPTGame.SelectionGame.pick_card`

[PPTGame.lean, line 1727](../lean/PPTGame.lean#L1727) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.pick_card : ∀ (m n : ℕ), Fintype.card (PPTGame.SelectionGame.Pick m n) = n.choose m
~~~

### `PPTGame.SelectionGame.node_card`

[PPTGame.lean, line 1731](../lean/PPTGame.lean#L1731) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.node_card : ∀ (m n : ℕ) (Q : Type) [inst : Fintype Q],
  Fintype.card (PPTGame.SelectionGame.Node m n Q) = n.choose m * Fintype.card Q ^ m
~~~

### `PPTGame.SelectionGame.question_count`

[PPTGame.lean, line 1736](../lean/PPTGame.lean#L1736) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.question_count : Fintype.card PPTGame.SelectionGame.Question = Nat.choose 241 121 * 10 ^ 4840
~~~

### `PPTGame.SelectionGame.answer_count`

[PPTGame.lean, line 1746](../lean/PPTGame.lean#L1746) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.answer_count : Fintype.card PPTGame.SelectionGame.Answer = 9801
~~~

### `PPTGame.SelectionGame.board_count`

[PPTGame.lean, line 1749](../lean/PPTGame.lean#L1749) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.board_count : Fintype.card PPTGame.SelectionGame.Board = 150625
~~~

### `PPTGame.SelectionGame.pick_color`

[PPTGame.lean, line 1762](../lean/PPTGame.lean#L1762) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.pick_color : ∀ {m n : ℕ},
  n + 1 = 2 * m →
    ∀ (c : Fin n → Prop),
      (∃ s, ∀ (i : Fin m), c ((PPTGame.SelectionGame.enumPick s) i)) ∨
        ∃ s, ∀ (i : Fin m), ¬c ((PPTGame.SelectionGame.enumPick s) i)
~~~

### `PPTGame.SelectionGame.step_color`

[PPTGame.lean, line 1779](../lean/PPTGame.lean#L1779) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.step_color : ∀ {m n : ℕ} {Q A L : Type},
  n + 1 = 2 * m →
    ∀ {p : Q → A → L},
      PPTGame.SelectionGame.Monochromatic p → PPTGame.SelectionGame.Monochromatic (PPTGame.SelectionGame.step p)
~~~

### `PPTGame.SelectionGame.monochromatic`

[PPTGame.lean, line 1791](../lean/PPTGame.lean#L1791) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.monochromatic : PPTGame.SelectionGame.Monochromatic PPTGame.SelectionGame.position
~~~

### `PPTGame.SelectionGame.has_question`

[PPTGame.lean, line 1799](../lean/PPTGame.lean#L1799) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.has_question : Nonempty PPTGame.SelectionGame.Question
~~~

### `PPTGame.SelectionGame.collision`

[PPTGame.lean, line 1802](../lean/PPTGame.lean#L1802) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.collision : ∀ (f g : PPTGame.SelectionGame.Question → PPTGame.SelectionGame.Answer),
  ∃ q r, PPTGame.SelectionGame.position q (f q) = PPTGame.SelectionGame.position r (g r)
~~~

### `PPTGame.SelectionGame.deterministic`

[PPTGame.lean, line 1808](../lean/PPTGame.lean#L1808) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.deterministic : ∀ (f g : PPTGame.SelectionGame.Question → PPTGame.SelectionGame.Answer),
  ∑ q, ∑ r, PPTGame.SelectionGame.payoff q r (f q) (g r) ≤ ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2 - 1
~~~

### `PPTGame.SelectionGame.randomized`

[PPTGame.lean, line 1822](../lean/PPTGame.lean#L1822) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.randomized : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] (p s : Ω → PPTGame.SelectionGame.Question → PPTGame.SelectionGame.Answer → ℝ),
  (∀ (z : Ω) (q : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer), 0 ≤ p z q a) →
    (∀ (z : Ω) (r : PPTGame.SelectionGame.Question) (b : PPTGame.SelectionGame.Answer), 0 ≤ s z r b) →
      (∀ (z : Ω) (q : PPTGame.SelectionGame.Question), ∑ a, p z q a = 1) →
        (∀ (z : Ω) (r : PPTGame.SelectionGame.Question), ∑ b, s z r b = 1) →
          (∀ (q : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer), Measurable fun z => p z q a) →
            (∀ (r : PPTGame.SelectionGame.Question) (b : PPTGame.SelectionGame.Answer), Measurable fun z => s z r b) →
              (PPTGame.score PPTGame.SelectionGame.payoff fun q r a b => ∫ (z : Ω), p z q a * s z r b ∂μ) ≤
                1 - 1 / ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2
~~~

### `PPTGame.SelectionGame.strict_gap`

[PPTGame.lean, line 1832](../lean/PPTGame.lean#L1832) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.strict_gap : 0 < 1 / ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2 ∧
  1 / ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2 = 1 / (↑(Nat.choose 241 121) * 10 ^ 4840) ^ 2
~~~

### `PPTGame.SelectionGame.first_picks`

[PPTGame.lean, line 1842](../lean/PPTGame.lean#L1842) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.first_picks : ∀ (s b : Bool) (t : PPTGame.SelectionGame.Pick 3 5),
  PPTGame.Quantitative.Picks (PPTGame.Quantitative.tag b (PPTGame.Quantitative.family s))
    (Set.range (PPTGame.SelectionGame.first t)) (PPTGame.Quantitative.cost b) (PPTGame.Quantitative.cost !b)
~~~

### `PPTGame.SelectionGame.step_picks`

[PPTGame.lean, line 1851](../lean/PPTGame.lean#L1851) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.step_picks : ∀ {Q A L I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {p : Q → A → L}
  {P : BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D → BoundGame.V BoundGame.Tiles.D → Prop}
  {R : L → BoundGame.V I → BoundGame.V I → Prop} {a b c d : ℝ},
  0 ≤ c →
    0 ≤ d →
      (∀ (t : PPTGame.SelectionGame.Pick 3 5),
          PPTGame.Quantitative.Picks P (Set.range (PPTGame.SelectionGame.first t)) a b) →
        (∀ (u : Q), PPTGame.Quantitative.Picks R (Set.range (p u)) c d) →
          ∀ (q : PPTGame.SelectionGame.Node 3 5 Q),
            PPTGame.Quantitative.Picks (PPTGame.Quantitative.glue P R) (Set.range (PPTGame.SelectionGame.step p q))
              (a * c) (b * d)
~~~

### `PPTGame.SelectionGame.tree_picks`

[PPTGame.lean, line 1864](../lean/PPTGame.lean#L1864) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.tree_picks : ∀ (q : PPTGame.SelectionGame.Tree),
  PPTGame.Quantitative.Picks (PPTGame.Quantitative.grid Prod.fst BoundGame.Tiles.u)
      (Set.range (PPTGame.SelectionGame.word q)) PPTGame.Quantitative.cap PPTGame.Quantitative.cap ∧
    PPTGame.Quantitative.Picks (PPTGame.Quantitative.grid Prod.snd BoundGame.Tiles.v)
      (Set.range (PPTGame.SelectionGame.word q)) PPTGame.Quantitative.cap PPTGame.Quantitative.cap
~~~

### `PPTGame.SelectionGame.frame_for`

[PPTGame.lean, line 1891](../lean/PPTGame.lean#L1891) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.frame_for : ∀ (b : BoundGame.Cell → Bool) (f : BoundGame.Tiles.J → BoundGame.V BoundGame.Tiles.D),
  (∀ (t : PPTGame.SelectionGame.Tree),
      PPTGame.Quantitative.Picks (PPTGame.Quantitative.grid b f) (Set.range (PPTGame.SelectionGame.word t))
        PPTGame.Quantitative.cap PPTGame.Quantitative.cap) →
    ∀ (q : PPTGame.SelectionGame.Question),
      ∃ F a,
        F.gives BoundGame.diag ∧
          ∀ (l : F.L),
            ∃ x,
              F.x l = BoundGame.ten x ∧
                PPTGame.Quantitative.faces b f (PPTGame.SelectionGame.position q (a l)).2
                  (x (PPTGame.SelectionGame.position q (a l)).1)
~~~

### `PPTGame.SelectionGame.group_sum`

[PPTGame.lean, line 1929](../lean/PPTGame.lean#L1929) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.group_sum : ∀ {I A : Type} [inst : DecidableEq A] [inst_1 : DecidableEq I] [inst_2 : Fintype A]
  {F : BoundGame.Frame I}, F.gives BoundGame.diag → ∀ (f : F.L → A), ∑ a, PPTGame.SelectionGame.group F f a = 1
~~~

### `PPTGame.SelectionGame.group_psd`

[PPTGame.lean, line 1934](../lean/PPTGame.lean#L1934) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.group_psd : ∀ {I A : Type} [inst : DecidableEq A] [Fintype I] (F : BoundGame.Frame I)
  (f : F.L → A) (a : A), (PPTGame.SelectionGame.group F f a).PosSemidef
~~~

### `PPTGame.SelectionGame.group_entry`

[PPTGame.lean, line 1938](../lean/PPTGame.lean#L1938) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.group_entry : ∀ {I A : Type} [inst : DecidableEq A] (F : BoundGame.Frame I) (f : F.L → A) (a : A)
  (i j : I), ∃ w, PPTGame.SelectionGame.group F f a i j = ↑w
~~~

### `PPTGame.SelectionGame.group_identity`

[PPTGame.lean, line 1947](../lean/PPTGame.lean#L1947) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.group_identity : ∀ {I T A : Type} [inst : DecidableEq A] [inst_1 : Fintype I]
  [inst_2 : Fintype T] (S : BoundGame.State I T) (F G : BoundGame.Frame I) (f : F.L → A) (g : G.L → A) (a b : A),
  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PPTGame.SelectionGame.group F f a) (PPTGame.SelectionGame.group G g b) *
        PPTGame.density S).trace =
    ↑(∑ i with f i = a, ∑ j with g j = b, BoundGame.prob S F G i j)
~~~

### `PPTGame.SelectionGame.group_zero`

[PPTGame.lean, line 1961](../lean/PPTGame.lean#L1961) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.group_zero : ∀ {I T A : Type} [inst : DecidableEq A] [inst_1 : Fintype I] [inst_2 : Fintype T]
  (S : BoundGame.State I T) (F G : BoundGame.Frame I) (f : F.L → A) (g : G.L → A) (a b : A),
  (∀ (i : F.L) (j : G.L), f i = a → g j = b → BoundGame.blocked S (F.x i) (G.x j)) →
    PPTGame.born (PPTGame.density S) (PPTGame.SelectionGame.group F f a) (PPTGame.SelectionGame.group G g b) = 0
~~~

### `PPTGame.SelectionGame.Realizes.entangled`

[PPTGame.lean, line 1997](../lean/PPTGame.lean#L1997) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.Realizes.entangled : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {R : Matrix (I × I) (I × I) ℂ},
  PPTGame.SelectionGame.Realizes R → R ∉ closure ((convexHull ℝ) (PPTGame.productStates I))
~~~

### `PPTGame.SelectionGame.of_assignment`

[PPTGame.lean, line 2007](../lean/PPTGame.lean#L2007) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.of_assignment : ∀ {I T Q A L : Type} [inst : Fintype Q] [Nonempty Q] [inst_2 : Fintype A]
  [DecidableEq A] [inst_4 : DecidableEq L] [inst_5 : Fintype I] [inst_6 : Fintype T] [inst_7 : DecidableEq I]
  (p : Q → A → L) (V : Q → Q → A → A → ℝ),
  (∀ (q r : Q) (a b : A), V q r a b = if p q a = p r b then 0 else 1) →
    ∀ {S : BoundGame.State I T},
      BoundGame.Alive S →
        ∀ (F G : Q → BoundGame.Frame I) (f : (q : Q) → (F q).L → A) (g : (q : Q) → (G q).L → A),
          (∀ (q : Q), (F q).gives BoundGame.diag) →
            (∀ (q : Q), (G q).gives BoundGame.diag) →
              (∀ (q r : Q) (i : (F q).L) (j : (G r).L),
                  p q (f q i) = p r (g r j) → BoundGame.blocked S ((F q).x i) ((G r).x j)) →
                PPTGame.SelectionGame.Scored p V (PPTGame.density S)
~~~

### `PPTGame.SelectionGame.measurements`

[PPTGame.lean, line 2051](../lean/PPTGame.lean#L2051) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.measurements : PPTGame.SelectionGame.Realizes (PPTGame.density (BoundGame.tilesPower 241))
~~~

### `PPTGame.SelectionGame.selection_bound_entanglement`

[PPTGame.lean, line 2067](../lean/PPTGame.lean#L2067) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.selection_bound_entanglement : Nonempty PPTGame.SelectionGame.Question ∧
  Nonempty PPTGame.SelectionGame.Answer ∧
    Fintype.card PPTGame.SelectionGame.Question = Nat.choose 241 121 * 10 ^ 4840 ∧
      Fintype.card PPTGame.SelectionGame.Answer = 9801 ∧
        Fintype.card PPTGame.SelectionGame.Local = 3 ^ 964 ∧
          (PPTGame.density (BoundGame.tilesPower 241)).PosSemidef ∧
            (PPTGame.density (BoundGame.tilesPower 241)).trace = 1 ∧
              PPTGame.ptA (PPTGame.density (BoundGame.tilesPower 241)) = PPTGame.density (BoundGame.tilesPower 241) ∧
                PPTGame.ptB (PPTGame.density (BoundGame.tilesPower 241)) = PPTGame.density (BoundGame.tilesPower 241) ∧
                  PPTGame.density (BoundGame.tilesPower 241) ∉
                      closure ((convexHull ℝ) (PPTGame.productStates PPTGame.SelectionGame.Local)) ∧
                    PPTGame.SelectionGame.Realizes (PPTGame.density (BoundGame.tilesPower 241)) ∧
                      PPTGame.singlet ∉ closure (PPTGame.filtered (BoundGame.tilesPower 241)) ∧
                        (∀ R ∈ closure (PPTGame.filtered (BoundGame.tilesPower 241)),
                            0 < R.trace.re → (PPTGame.singlet * R).trace.re / R.trace.re ≤ 1 / 2) ∧
                          (∀ (f g : PPTGame.SelectionGame.Question → PPTGame.SelectionGame.Answer),
                              ∑ q, ∑ r, PPTGame.SelectionGame.payoff q r (f q) (g r) ≤
                                ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2 - 1) ∧
                            0 < 1 / ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2 ∧
                              ∀ (Ω : Type) (x : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω),
                                MeasureTheory.IsProbabilityMeasure μ →
                                  ∀ (p s : Ω → PPTGame.SelectionGame.Question → PPTGame.SelectionGame.Answer → ℝ),
                                    (∀ (z : Ω) (q : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer),
                                        0 ≤ p z q a) →
                                      (∀ (z : Ω) (r : PPTGame.SelectionGame.Question)
                                          (b : PPTGame.SelectionGame.Answer), 0 ≤ s z r b) →
                                        (∀ (z : Ω) (q : PPTGame.SelectionGame.Question), ∑ a, p z q a = 1) →
                                          (∀ (z : Ω) (r : PPTGame.SelectionGame.Question), ∑ b, s z r b = 1) →
                                            (∀ (q : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer),
                                                Measurable fun z => p z q a) →
                                              (∀ (r : PPTGame.SelectionGame.Question)
                                                  (b : PPTGame.SelectionGame.Answer), Measurable fun z => s z r b) →
                                                (PPTGame.score PPTGame.SelectionGame.payoff fun q r a b =>
                                                    ∫ (z : Ω), p z q a * s z r b ∂μ) ≤
                                                  1 - 1 / ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2
~~~

### `PPTGame.SelectionGame.paired_pick`

[PPTGame.lean, line 2119](../lean/PPTGame.lean#L2119) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.paired_pick : ∀ {m n : ℕ} [NeZero m],
  n + 1 = 2 * m → ∀ (s : PPTGame.SelectionGame.Pick m n), ∃ t, ∃ c ∈ ↑s, c ∈ ↑t ∧ ∀ (k : Fin n), k ∈ ↑s ∨ k ∈ ↑t
~~~

### `PPTGame.SelectionGame.pick_rank`

[PPTGame.lean, line 2135](../lean/PPTGame.lean#L2135) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.pick_rank : ∀ {m n : ℕ} (s : PPTGame.SelectionGame.Pick m n) {c : Fin n},
  c ∈ ↑s →
    ∀ (x : PPTGame.SelectionGame.Pick m n),
      ∃ i, (PPTGame.SelectionGame.enumPick x) i ∈ ↑s → x = s ∧ (PPTGame.SelectionGame.enumPick x) i = c
~~~

### `PPTGame.SelectionGame.first_exception`

[PPTGame.lean, line 2155](../lean/PPTGame.lean#L2155) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.first_exception : ∀ (s : PPTGame.SelectionGame.Pick 3 5),
  ∃ t f g,
    ∀ (x y : PPTGame.SelectionGame.Pick 3 5),
      PPTGame.SelectionGame.first x (f x) = PPTGame.SelectionGame.first y (g y) → x = s ∧ y = t
~~~

### `PPTGame.SelectionGame.branch_rank`

[PPTGame.lean, line 2169](../lean/PPTGame.lean#L2169) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.branch_rank : ∀ {m n : ℕ} {Q : Type} (s : PPTGame.SelectionGame.Pick m n) {c : Fin n},
  c ∈ ↑s →
    ∀ (u : Fin n → Q) (x : PPTGame.SelectionGame.Node m n Q),
      ∃ i,
        (PPTGame.SelectionGame.enumPick x.1) i ∈ ↑s →
          x.2 i = u ((PPTGame.SelectionGame.enumPick x.1) i) →
            x = (s, fun j => u ((PPTGame.SelectionGame.enumPick s) j)) ∧ (PPTGame.SelectionGame.enumPick x.1) i = c
~~~

### `PPTGame.SelectionGame.step_exception`

[PPTGame.lean, line 2182](../lean/PPTGame.lean#L2182) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.step_exception : ∀ {m n : ℕ} {Q A L : Type} [NeZero m],
  n + 1 = 2 * m →
    ∀ {p : Q → A → L},
      (∀ (q : Q), ∃ r f g, ∀ (x y : Q), p x (f x) = p y (g y) → x = q ∧ y = r) →
        ∀ (q : PPTGame.SelectionGame.Node m n Q),
          ∃ r f g,
            ∀ (x y : PPTGame.SelectionGame.Node m n Q),
              PPTGame.SelectionGame.step p x (f x) = PPTGame.SelectionGame.step p y (g y) → x = q ∧ y = r
~~~

### `PPTGame.SelectionGame.unique_loss`

[PPTGame.lean, line 2210](../lean/PPTGame.lean#L2210) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.unique_loss : ∀ (q : PPTGame.SelectionGame.Question),
  ∃ r f g,
    ∀ (x y : PPTGame.SelectionGame.Question),
      PPTGame.SelectionGame.position x (f x) = PPTGame.SelectionGame.position y (g y) ↔ x = q ∧ y = r
~~~

### `PPTGame.SelectionGame.sum_except`

[PPTGame.lean, line 2229](../lean/PPTGame.lean#L2229) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.SelectionGame.sum_except : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X] (q r : X),
  ∑ x, ∑ y, (1 - if y = r then if x = q then 1 else 0 else 0) = ↑(Fintype.card X) ^ 2 - 1
~~~

### `PPTGame.SelectionGame.exact_classical`

[PPTGame.lean, line 2235](../lean/PPTGame.lean#L2235) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.exact_classical : ∀ (q : PPTGame.SelectionGame.Question),
  ∃ r f g,
    (∀ (x y : PPTGame.SelectionGame.Question), PPTGame.SelectionGame.payoff x y (f x) (g y) = 0 ↔ x = q ∧ y = r) ∧
      ∑ x, ∑ y, PPTGame.SelectionGame.payoff x y (f x) (g y) = ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2 - 1 ∧
        (PPTGame.score PPTGame.SelectionGame.payoff fun x y a b =>
            (if a = f x then 1 else 0) * if b = g y then 1 else 0) =
          1 - 1 / ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2
~~~

### `PPTGame.SelectionGame.deletion`

[PPTGame.lean, line 2265](../lean/PPTGame.lean#L2265) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.SelectionGame.deletion : ∀ (q : PPTGame.SelectionGame.Question),
  ∃ f g,
    (∀ (x y : PPTGame.SelectionGame.Question), x ≠ q → PPTGame.SelectionGame.payoff x y (f x) (g y) = 1) ∧
      ∀ (x y : PPTGame.SelectionGame.Question), y ≠ q → PPTGame.SelectionGame.payoff x y (g x) (f y) = 1
~~~

### `PPTGame.Direct.slot_self`

[PPTGame.lean, line 2307](../lean/PPTGame.lean#L2307) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.slot_self : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] (U : K → BoundGame.M I) (k : K),
  (PPTGame.Direct.slotAt U k) (U k) = BoundGame.tenM U
~~~

### `PPTGame.Direct.switch_at`

[PPTGame.lean, line 2320](../lean/PPTGame.lean#L2320) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.switch_at : ∀ {I : Type} {n : ℕ} (X Y : Fin n → BoundGame.M I) (i : Fin n),
  (PPTGame.Direct.slotAt (PPTGame.Direct.front X Y ↑i) i) (Y i - X i) =
    BoundGame.tenM (PPTGame.Direct.front X Y ↑i) - BoundGame.tenM (PPTGame.Direct.front X Y (↑i + 1))
~~~

### `PPTGame.Direct.telescope`

[PPTGame.lean, line 2337](../lean/PPTGame.lean#L2337) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.telescope : ∀ {I : Type} {n : ℕ} (X Y : Fin n → BoundGame.M I),
  ∑ i, (PPTGame.Direct.slotAt (PPTGame.Direct.front X Y ↑i) i) (Y i - X i) = BoundGame.tenM Y - BoundGame.tenM X
~~~

### `PPTGame.Direct.tensor_gap`

[PPTGame.lean, line 2346](../lean/PPTGame.lean#L2346) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.tensor_gap : ∀ {I : Type} {n : ℕ} {X Y : Fin n → BoundGame.M I} {P : Fin n → BoundGame.V I → Prop},
  (∀ (i : Fin n), BoundGame.Cone (P i) (X i)) →
    (∀ (i : Fin n), BoundGame.Cone (P i) (Y i)) →
      (∀ (i : Fin n), BoundGame.Cone (P i) (Y i - X i)) →
        BoundGame.Cone (fun z => ∃ x, z = BoundGame.ten x ∧ ∀ (i : Fin n), P i (x i))
          (BoundGame.tenM Y - BoundGame.tenM X)
~~~

### `PPTGame.Direct.report_cone`

[PPTGame.lean, line 2370](../lean/PPTGame.lean#L2370) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.report_cone : ∀ {I : Type} {n : ℕ} [inst : DecidableEq I] [Fintype I] {P : BoundGame.V I → Prop}
  {R : Fin n → BoundGame.M I},
  (∀ (i : Fin n), BoundGame.Positive (R i)) →
    (∀ (i : Fin n), BoundGame.Positive (BoundGame.diag - R i)) →
      ∀ (i : Fin n) {A C : BoundGame.M I},
        BoundGame.Cone P A →
          BoundGame.Cone P C →
            BoundGame.Cone (fun z => ∃ x, z = BoundGame.ten x ∧ P (x i)) (PPTGame.Direct.report R i A C)
~~~

### `PPTGame.Direct.report_sum`

[PPTGame.lean, line 2408](../lean/PPTGame.lean#L2408) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.report_sum : ∀ {I : Type} {m n : ℕ} [inst : DecidableEq I] {L : Type} [inst_1 : Fintype L] [NeZero m]
  (e : Fin m ↪o Fin n) (R : Fin n → BoundGame.M I) (A C : Fin m → L → BoundGame.M I),
  (∀ k ∉ Set.range ⇑e, R k = BoundGame.diag) →
    (∀ (i : Fin m), ∑ a, C i a = BoundGame.diag - R (e i)) →
      (∀ (i : Fin m), ∑ a, A i a = ∑ a, C i a + (1 / ↑m) • R (e i)) →
        ∑ a, PPTGame.Direct.report R (e a.1) (A a.1 a.2) (C a.1 a.2) = BoundGame.diag
~~~

### `PPTGame.Direct.node_bound`

[PPTGame.lean, line 2450](../lean/PPTGame.lean#L2450) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.node_bound : ∀ (s b : Bool) (q : PPTGame.SelectionGame.Pick 3 5),
  PPTGame.Quantitative.Bounded (PPTGame.Direct.nodeData s b q) (PPTGame.Quantitative.cost b)
      (PPTGame.Quantitative.cost !b) ∧
    ∀ (r : BoundGame.Tiles.D),
      PPTGame.Quantitative.tag b (PPTGame.Quantitative.family s) (PPTGame.SelectionGame.first q r)
        ((PPTGame.Direct.nodeData s b q).x r) ((PPTGame.Direct.nodeData s b q).y r)
~~~

### `PPTGame.Direct.join_bound`

[PPTGame.lean, line 2464](../lean/PPTGame.lean#L2464) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.join_bound : ∀ {I J U W : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] {P : U → BoundGame.V I → BoundGame.V I → Prop} {Q : W → BoundGame.V J → BoundGame.V J → Prop}
  {u : I → U} {v : I → J → W} {B : PPTGame.Quantitative.Twins I} {E : I → PPTGame.Quantitative.Twins J} {a b c d : ℝ},
  0 ≤ c →
    0 ≤ d →
      (PPTGame.Quantitative.Bounded B a b ∧ ∀ (i : I), P (u i) (B.x i) (B.y i)) →
        (∀ (i : I), PPTGame.Quantitative.Bounded (E i) c d ∧ ∀ (j : J), Q (v i j) ((E i).x j) ((E i).y j)) →
          PPTGame.Quantitative.Bounded (PPTGame.Quantitative.branch B E) (a * c) (b * d) ∧
            ∀ (r : I × J),
              PPTGame.Quantitative.glue P Q (u r.1, v r.1 r.2) ((PPTGame.Quantitative.branch B E).x r)
                ((PPTGame.Quantitative.branch B E).y r)
~~~

### `PPTGame.Direct.tree_bound`

[PPTGame.lean, line 2489](../lean/PPTGame.lean#L2489) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.tree_bound : ∀ (s : Bool) (b : BoundGame.Cell → Bool) (q : PPTGame.SelectionGame.Tree),
  PPTGame.Quantitative.Bounded (PPTGame.Direct.treeData s b q) (PPTGame.Direct.treeCost b)
      (PPTGame.Direct.treeCost fun c => !b c) ∧
    ∀ (r : PPTGame.Quantitative.Quad BoundGame.Tiles.D),
      PPTGame.Quantitative.grid b (PPTGame.Quantitative.family s) (PPTGame.SelectionGame.word q r)
        ((PPTGame.Direct.treeData s b q).x r) ((PPTGame.Direct.treeData s b q).y r)
~~~

### `PPTGame.Direct.data_bound`

[PPTGame.lean, line 2504](../lean/PPTGame.lean#L2504) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.data_bound : ∀ (s : Bool) (q : PPTGame.SelectionGame.Tree),
  PPTGame.Quantitative.Bounded (PPTGame.Direct.dataAt s q) PPTGame.Quantitative.cap PPTGame.Quantitative.cap
~~~

### `PPTGame.Direct.data_plane`

[PPTGame.lean, line 2513](../lean/PPTGame.lean#L2513) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.data_plane : ∀ (s : Bool) (q : PPTGame.SelectionGame.Tree)
  (r : PPTGame.Quantitative.Quad BoundGame.Tiles.D) (a b : ℚ),
  PPTGame.Quantitative.faces (PPTGame.Direct.bit s) (PPTGame.Quantitative.family s) (PPTGame.SelectionGame.word q r)
    (a • (PPTGame.Direct.dataAt s q).x (PPTGame.Quantitative.unpack r) +
      b • (PPTGame.Direct.dataAt s q).y (PPTGame.Quantitative.unpack r))
~~~

### `PPTGame.Direct.leaf_cone`

[PPTGame.lean, line 2529](../lean/PPTGame.lean#L2529) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.leaf_cone : ∀ {I : Type} {P : BoundGame.V I → Prop} {B : PPTGame.Quantitative.Twins I} (r : I),
  0 < B.w r → (∀ (a b : ℚ), P (a • B.x r + b • B.y r)) → ∀ (t : ℚ), BoundGame.Cone P (PPTGame.Direct.leaf B t r)
~~~

### `PPTGame.Direct.leaf_sum`

[PPTGame.lean, line 2542](../lean/PPTGame.lean#L2542) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.leaf_sum : ∀ {I : Type} [inst : Fintype I] (B : PPTGame.Quantitative.Twins I) (t : ℚ),
  ∑ r, PPTGame.Direct.leaf B t r = PPTGame.Quantitative.polarized B t
~~~

### `PPTGame.Direct.residual_pos`

[PPTGame.lean, line 2547](../lean/PPTGame.lean#L2547) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.residual_pos : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {B : PPTGame.Quantitative.Twins I},
  PPTGame.Quantitative.Bounded B PPTGame.Quantitative.cap PPTGame.Quantitative.cap →
    BoundGame.Positive (PPTGame.Direct.residual B)
~~~

### `PPTGame.Direct.local_sum`

[PPTGame.lean, line 2565](../lean/PPTGame.lean#L2565) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.local_sum : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {B : PPTGame.Quantitative.Twins I},
  PPTGame.Quantitative.Dual B →
    ∑ r, PPTGame.Direct.minus B r = BoundGame.diag - PPTGame.Direct.residual B ∧
      ∑ r, PPTGame.Direct.plus B r = ∑ r, PPTGame.Direct.minus B r + (1 / 121) • PPTGame.Direct.residual B
~~~

### `PPTGame.Direct.complement_pos`

[PPTGame.lean, line 2581](../lean/PPTGame.lean#L2581) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.complement_pos : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  {B : PPTGame.Quantitative.Twins I},
  PPTGame.Quantitative.Dual B → BoundGame.Positive (BoundGame.diag - PPTGame.Direct.residual B)
~~~

### `PPTGame.Direct.remaining_in`

[PPTGame.lean, line 2597](../lean/PPTGame.lean#L2597) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.remaining_in : ∀ (s : Bool) (q : PPTGame.SelectionGame.Question) (i : Fin 121),
  PPTGame.Direct.remaining s q ((PPTGame.SelectionGame.enumPick q.1) i) =
    PPTGame.Direct.residual (PPTGame.Direct.dataAt s (q.2 i))
~~~

### `PPTGame.Direct.remaining_out`

[PPTGame.lean, line 2601](../lean/PPTGame.lean#L2601) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.remaining_out : ∀ (s : Bool) (q : PPTGame.SelectionGame.Question),
  ∀ k ∉ Set.range ⇑(PPTGame.SelectionGame.enumPick q.1), PPTGame.Direct.remaining s q k = BoundGame.diag
~~~

### `PPTGame.Direct.remaining_pos`

[PPTGame.lean, line 2605](../lean/PPTGame.lean#L2605) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.remaining_pos : ∀ (s : Bool) (q : PPTGame.SelectionGame.Question) (k : Fin 241),
  BoundGame.Positive (PPTGame.Direct.remaining s q k) ∧
    BoundGame.Positive (BoundGame.diag - PPTGame.Direct.remaining s q k)
~~~

### `PPTGame.Direct.entries_sum`

[PPTGame.lean, line 2619](../lean/PPTGame.lean#L2619) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.entries_sum : ∀ (s : Bool) (q : PPTGame.SelectionGame.Question),
  ∑ a, PPTGame.Direct.entries s q a = BoundGame.diag
~~~

### `PPTGame.Direct.entries_cone`

[PPTGame.lean, line 2633](../lean/PPTGame.lean#L2633) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.entries_cone : ∀ (s : Bool) (q : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer),
  BoundGame.Cone
    (fun z =>
      ∃ x,
        z = BoundGame.ten x ∧
          PPTGame.Quantitative.faces (PPTGame.Direct.bit s) (PPTGame.Quantitative.family s)
            (PPTGame.SelectionGame.position q a).2 (x (PPTGame.SelectionGame.position q a).1))
    (PPTGame.Direct.entries s q a)
~~~

### `PPTGame.Direct.toComplex_sum`

[PPTGame.lean, line 2649](../lean/PPTGame.lean#L2649) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.toComplex_sum : ∀ {I A : Type} [inst : Fintype A] [inst_1 : DecidableEq I] {U : A → BoundGame.M I},
  ∑ a, U a = BoundGame.diag → ∑ a, PPTGame.Direct.toComplex (U a) = 1
~~~

### `PPTGame.Direct.cone_frame`

[PPTGame.lean, line 2659](../lean/PPTGame.lean#L2659) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.cone_frame : ∀ {I : Type} {P : BoundGame.V I → Prop} {U : BoundGame.M I},
  BoundGame.Cone P U →
    ∃ F, PPTGame.SelectionGame.group F (fun x => ()) () = PPTGame.Direct.toComplex U ∧ ∀ (l : F.L), P (F.x l)
~~~

### `PPTGame.Direct.toComplex_pos`

[PPTGame.lean, line 2672](../lean/PPTGame.lean#L2672) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.toComplex_pos : ∀ {I : Type} [Fintype I] {P : BoundGame.V I → Prop} {U : BoundGame.M I},
  BoundGame.Cone P U → (PPTGame.Direct.toComplex U).PosSemidef
~~~

### `PPTGame.Direct.toComplex_trace`

[PPTGame.lean, line 2678](../lean/PPTGame.lean#L2678) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.toComplex_trace : ∀ {I T : Type} [inst : Fintype I] [inst_1 : Fintype T] (S : BoundGame.State I T)
  {P Q : BoundGame.V I → Prop} {U V' : BoundGame.M I},
  BoundGame.Cone P U →
    BoundGame.Cone Q V' →
      (∃ z,
          (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PPTGame.Direct.toComplex U) (PPTGame.Direct.toComplex V') *
                PPTGame.density S).trace =
            ↑z) ∧
        ((∀ (x y : BoundGame.V I), P x → Q y → BoundGame.blocked S x y) →
          PPTGame.born (PPTGame.density S) (PPTGame.Direct.toComplex U) (PPTGame.Direct.toComplex V') = 0)
~~~

### `PPTGame.Direct.povm_pos`

[PPTGame.lean, line 2694](../lean/PPTGame.lean#L2694) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.povm_pos : ∀ (s : Bool) (q : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer),
  (PPTGame.Direct.povm s q a).PosSemidef
~~~

### `PPTGame.Direct.povm_sum`

[PPTGame.lean, line 2698](../lean/PPTGame.lean#L2698) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.povm_sum : ∀ (s : Bool) (q : PPTGame.SelectionGame.Question), ∑ a, PPTGame.Direct.povm s q a = 1
~~~

### `PPTGame.Direct.povm_trace`

[PPTGame.lean, line 2701](../lean/PPTGame.lean#L2701) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.povm_trace : ∀ (q r : PPTGame.SelectionGame.Question) (a b : PPTGame.SelectionGame.Answer),
  (∃ z,
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PPTGame.Direct.povm Bool.false q a)
              (PPTGame.Direct.povm Bool.true r b) *
            PPTGame.density (BoundGame.tilesPower 241)).trace =
        ↑z) ∧
    (PPTGame.SelectionGame.position q a = PPTGame.SelectionGame.position r b →
      PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q a)
          (PPTGame.Direct.povm Bool.true r b) =
        0)
~~~

### `PPTGame.Direct.consequences`

[PPTGame.lean, line 2720](../lean/PPTGame.lean#L2720) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.consequences : ∀ {I Q A L : Type} [inst : Fintype Q] [Nonempty Q] [inst_2 : Fintype A]
  [inst_3 : DecidableEq L] [inst_4 : Fintype I] [inst_5 : DecidableEq I] (R : Matrix (I × I) (I × I) ℂ),
  R.PosSemidef →
    R.trace = 1 →
      ∀ (p : Q → A → L) (V : Q → Q → A → A → ℝ),
        (∀ (q r : Q) (a b : A), V q r a b = if p q a = p r b then 0 else 1) →
          ∀ (E H : Q → A → Matrix I I ℂ),
            (∀ (q : Q) (a : A), (E q a).PosSemidef) →
              (∀ (r : Q) (b : A), (H r b).PosSemidef) →
                (∀ (q : Q), ∑ a, E q a = 1) →
                  (∀ (r : Q), ∑ b, H r b = 1) →
                    (∀ (q r : Q) (a b : A),
                        (∃ z, (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E q a) (H r b) * R).trace = ↑z) ∧
                          (p q a = p r b → PPTGame.born R (E q a) (H r b) = 0)) →
                      (∀ (q r : Q) (a b : A), 0 ≤ PPTGame.born R (E q a) (H r b)) ∧
                        (∀ (q r : Q) (a b : A),
                            ∃ z, (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E q a) (H r b) * R).trace = ↑z) ∧
                          (∀ (q r : Q), ∑ a, ∑ b, PPTGame.born R (E q a) (H r b) = 1) ∧
                            (∀ (q r r' : Q) (a : A),
                                ∑ b, PPTGame.born R (E q a) (H r b) = ∑ b, PPTGame.born R (E q a) (H r' b)) ∧
                              (∀ (q q' r : Q) (b : A),
                                  ∑ a, PPTGame.born R (E q a) (H r b) = ∑ a, PPTGame.born R (E q' a) (H r b)) ∧
                                (∀ (q r : Q) (a b : A), p q a = p r b → PPTGame.born R (E q a) (H r b) = 0) ∧
                                  (∀ (q r : Q), ∑ a, ∑ b, V q r a b * PPTGame.born R (E q a) (H r b) = 1) ∧
                                    (PPTGame.score V fun q r a b => PPTGame.born R (E q a) (H r b)) = 1
~~~

### `PPTGame.Direct.formula_perfect`

[PPTGame.lean, line 2760](../lean/PPTGame.lean#L2760) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.formula_perfect : (∀ (s : Bool) (q : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer),
    (PPTGame.Direct.povm s q a).PosSemidef) ∧
  (∀ (s : Bool) (q : PPTGame.SelectionGame.Question), ∑ a, PPTGame.Direct.povm s q a = 1) ∧
    (∀ (s : Bool) (q : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer)
        (i j : PPTGame.SelectionGame.Local), ∃ t, PPTGame.Direct.povm s q a i j = ↑t) ∧
      (∀ (q r : PPTGame.SelectionGame.Question) (a b : PPTGame.SelectionGame.Answer),
          0 ≤
            PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q a)
              (PPTGame.Direct.povm Bool.true r b)) ∧
        (∀ (q r : PPTGame.SelectionGame.Question) (a b : PPTGame.SelectionGame.Answer),
            ∃ z,
              (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PPTGame.Direct.povm Bool.false q a)
                      (PPTGame.Direct.povm Bool.true r b) *
                    PPTGame.density (BoundGame.tilesPower 241)).trace =
                ↑z) ∧
          (∀ (q r : PPTGame.SelectionGame.Question),
              ∑ a,
                  ∑ b,
                    PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q a)
                      (PPTGame.Direct.povm Bool.true r b) =
                1) ∧
            (∀ (q r r' : PPTGame.SelectionGame.Question) (a : PPTGame.SelectionGame.Answer),
                ∑ b,
                    PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q a)
                      (PPTGame.Direct.povm Bool.true r b) =
                  ∑ b,
                    PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q a)
                      (PPTGame.Direct.povm Bool.true r' b)) ∧
              (∀ (q q' r : PPTGame.SelectionGame.Question) (b : PPTGame.SelectionGame.Answer),
                  ∑ a,
                      PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q a)
                        (PPTGame.Direct.povm Bool.true r b) =
                    ∑ a,
                      PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q' a)
                        (PPTGame.Direct.povm Bool.true r b)) ∧
                (∀ (q r : PPTGame.SelectionGame.Question) (a b : PPTGame.SelectionGame.Answer),
                    PPTGame.SelectionGame.position q a = PPTGame.SelectionGame.position r b →
                      PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q a)
                          (PPTGame.Direct.povm Bool.true r b) =
                        0) ∧
                  (∀ (q r : PPTGame.SelectionGame.Question),
                      ∑ a,
                          ∑ b,
                            PPTGame.SelectionGame.payoff q r a b *
                              PPTGame.born (PPTGame.density (BoundGame.tilesPower 241))
                                (PPTGame.Direct.povm Bool.false q a) (PPTGame.Direct.povm Bool.true r b) =
                        1) ∧
                    (PPTGame.score PPTGame.SelectionGame.payoff fun q r a b =>
                        PPTGame.born (PPTGame.density (BoundGame.tilesPower 241)) (PPTGame.Direct.povm Bool.false q a)
                          (PPTGame.Direct.povm Bool.true r b)) =
                      1
~~~

### `PPTGame.Direct.formula_realizes`

[PPTGame.lean, line 2787](../lean/PPTGame.lean#L2787) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.formula_realizes : PPTGame.SelectionGame.Realizes (PPTGame.density (BoundGame.tilesPower 241))
~~~

### `PPTGame.Direct.direct_separation`

[PPTGame.lean, line 2795](../lean/PPTGame.lean#L2795) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.direct_separation : (PPTGame.density (BoundGame.tilesPower 241)).PosSemidef ∧
  (PPTGame.density (BoundGame.tilesPower 241)).trace = 1 ∧
    PPTGame.ptA (PPTGame.density (BoundGame.tilesPower 241)) = PPTGame.density (BoundGame.tilesPower 241) ∧
      PPTGame.ptB (PPTGame.density (BoundGame.tilesPower 241)) = PPTGame.density (BoundGame.tilesPower 241) ∧
        (PPTGame.bell PPTGame.SelectionGame.payoff (PPTGame.Direct.povm Bool.false) (PPTGame.Direct.povm Bool.true))
              (PPTGame.density (BoundGame.tilesPower 241)) =
            1 ∧
          (∀ R ∈ closure ((convexHull ℝ) (PPTGame.productStates PPTGame.SelectionGame.Local)),
              (PPTGame.bell PPTGame.SelectionGame.payoff (PPTGame.Direct.povm Bool.false)
                    (PPTGame.Direct.povm Bool.true))
                  R ≤
                1 - 1 / ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2) ∧
            1 - 1 / ↑(Fintype.card PPTGame.SelectionGame.Question) ^ 2 < 1 ∧
              PPTGame.density (BoundGame.tilesPower 241) ∉
                  closure ((convexHull ℝ) (PPTGame.productStates PPTGame.SelectionGame.Local)) ∧
                PPTGame.singlet ∉ closure (PPTGame.filtered (BoundGame.tilesPower 241)) ∧
                  ∀ R ∈ closure (PPTGame.filtered (BoundGame.tilesPower 241)),
                    0 < R.trace.re → (PPTGame.singlet * R).trace.re / R.trace.re ≤ 1 / 2
~~~

### `PPTGame.Direct.unit_interval`

[PPTGame.lean, line 2826](../lean/PPTGame.lean#L2826) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
@PPTGame.Direct.unit_interval : ∀ {I A : Type} [inst : Fintype A] [inst_1 : Fintype I] (R : Matrix (I × I) (I × I) ℂ)
  (E H : A → Matrix I I ℂ),
  (∀ (x y : A), 0 ≤ PPTGame.born R (E x) (H y)) →
    ∑ x, ∑ y, PPTGame.born R (E x) (H y) = 1 →
      ∀ (a b : A),
        (∃ t, (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E a) (H b) * R).trace = ↑t) →
          ∃ t ∈ Set.Icc 0 1, (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E a) (H b) * R).trace = ↑t
~~~

### `PPTGame.Direct.formula_probability`

[PPTGame.lean, line 2840](../lean/PPTGame.lean#L2840) · Axioms `Classical.choice`, `Quot.sound`, `propext`

~~~lean
PPTGame.Direct.formula_probability : ∀ (q r : PPTGame.SelectionGame.Question) (a b : PPTGame.SelectionGame.Answer),
  ∃ t ∈ Set.Icc 0 1,
    (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PPTGame.Direct.povm Bool.false q a)
            (PPTGame.Direct.povm Bool.true r b) *
          PPTGame.density (BoundGame.tilesPower 241)).trace =
      ↑t
~~~
