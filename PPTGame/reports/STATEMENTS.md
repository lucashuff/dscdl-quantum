# Selected source statements

Direct extracts from the two proof modules. Theorems end before the proof term. Names in headings are fully qualified. Local notation, scoped opens, section variables, omitted instances and inferred types come from the original modules. For the complete, elaborated types use [Audit.lean](../lean/Audit.lean). The [declaration inventory](DECLARATIONS.tsv) covers all explicitly named declarations, including those outside this selected list.

## Rational support statements

### `BoundGame.tiles_perfect`

BoundGame.lean, line 960

```lean
theorem tiles_perfect :
    ∃ n : ℕ, Alive (tilesPower n) ∧ PT (tilesPower n) ∧ Perfect (tilesPower n)
```

### `BoundGame.exists_ppt_perfect`

BoundGame.lean, line 965

```lean
theorem exists_ppt_perfect :
    ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T) (_ : DecidableEq I)
      (S : State I T), Alive S ∧ PT S ∧ Perfect S
```

## Rational conventions

### `BoundGame.Frame`

BoundGame.lean, line 123

```lean
structure Frame (I : Type) where
  L : Type
  fin : Fintype L
  x : L → V I
  w : L → ℚ
  hw : ∀ l, 0 ≤ w l
```

### `BoundGame.Frame.gives`

BoundGame.lean, line 134

```lean
def Frame.gives (F : Frame I) (A : M I) : Prop :=
  ∀ i j, (∑ l, F.w l * (F.x l i * F.x l j)) = A i j
```

### `BoundGame.State`

BoundGame.lean, line 449

```lean
abbrev State (I T : Type) := T → M I
```

### `BoundGame.Alive`

BoundGame.lean, line 451

```lean
def Alive (S : State I T) := ∃ t i j, S t i j ≠ 0
```

### `BoundGame.PT`

BoundGame.lean, line 454

```lean
def PT [Fintype T] (S : State I T) : Prop :=
  ∀ i j a b, (∑ t, S t i j * S t a b) = ∑ t, S t i b * S t a j
```

### `BoundGame.amp`

BoundGame.lean, line 457

```lean
def amp [Fintype I] (S : State I T) (t : T) (x y : V I) : ℚ :=
  ∑ i, ∑ j, x i * y j * S t i j
```

### `BoundGame.blocked`

BoundGame.lean, line 460

```lean
def blocked [Fintype I] (S : State I T) (x y : V I) := ∀ t, amp S t x y = 0
```

### `BoundGame.blocks`

BoundGame.lean, line 478

```lean
def blocks (S : State I T) : State (K → I) (K → T) := fun t => tenM (fun k => S (t k))
```

### `BoundGame.Paradox`

BoundGame.lean, line 522

```lean
def Paradox [Fintype I] (S : State I T) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (F G : Q → Frame I),
    (∀ q, (F q).gives diag) ∧ (∀ r, (G r).gives diag) ∧
    ∀ (a : ∀ q, (F q).L) (b : ∀ r, (G r).L),
      ∃ q r, blocked S ((F q).x (a q)) ((G r).x (b r))
```

### `BoundGame.tilesPower`

BoundGame.lean, line 816

```lean
def tilesPower (n : ℕ) := blocks (Fin n) (blocks Cell Tiles.S)
```

### `BoundGame.State.mass`

BoundGame.lean, line 837

```lean
def State.mass (S : State I T) : ℚ := ∑ t, ∑ i, ∑ j, S t i j ^ 2
```

### `BoundGame.prob`

BoundGame.lean, line 863

```lean
def prob (S : State I T) (F G : Frame I) (a : F.L) (b : G.L) : ℚ :=
  (∑ t, F.w a * (G.w b * (amp S t (F.x a) (G.x b)) ^ 2)) / S.mass
```

### `BoundGame.win`

BoundGame.lean, line 903

```lean
def win (S : State I T) (F G : Frame I) (a : F.L) (b : G.L) : ℚ :=
  if prob S F G a b = 0 then 0 else 1
```

### `BoundGame.Perfect`

BoundGame.lean, line 935

```lean
def Perfect [DecidableEq I] (S : State I T) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (F G : Q → Frame I),
    (∀ q, (F q).gives diag) ∧ (∀ r, (G r).gives diag) ∧
    (∀ q r a b, 0 ≤ prob S (F q) (G r) a b) ∧
    (∀ q r, (∑ a, ∑ b, prob S (F q) (G r) a b) = 1) ∧
    (∀ q r, (∑ a, ∑ b, win S (F q) (G r) a b * prob S (F q) (G r) a b) = 1) ∧
    ∀ (a : ∀ q, (F q).L) (b : ∀ r, (G r).L),
      ∑ q, ∑ r, win S (F q) (G r) (a q) (b r) ≤ (Fintype.card Q : ℚ) ^ 2 - 1
```

## Operators and score

### `PPTGame.amplitudes`

PPTGame.lean, line 24

```lean
def amplitudes (S : State I T) : Matrix (I × I) T ℂ :=
  Matrix.of fun p t => (S t p.1 p.2 : ℂ)
```

### `PPTGame.effect`

PPTGame.lean, line 28

```lean
def effect (F : Frame I) (a : F.L) : Matrix I I ℂ :=
  (F.w a : ℂ) • Matrix.vecMulVec (fun i => (F.x a i : ℂ)) (star fun i => (F.x a i : ℂ))
```

### `PPTGame.density`

PPTGame.lean, line 58

```lean
def density (S : State I T) : Matrix (I × I) (I × I) ℂ :=
  (S.mass : ℂ)⁻¹ • (amplitudes S * (amplitudes S)ᴴ)
```

### `PPTGame.ptA`

PPTGame.lean, line 84

```lean
def ptA {J : Type} (R : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun p q => R (q.1,p.2) (p.1,q.2)
```

### `PPTGame.ptB`

PPTGame.lean, line 80

```lean
def ptB {J : Type} (R : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun p q => R (p.1,q.2) (q.1,p.2)
```

### `PPTGame.born_identity`

PPTGame.lean, line 98

```lean
theorem born_identity (S : State I T) (F G : Frame I) (a : F.L) (b : G.L) :
    ((effect F a ⊗ₖ effect G b) * density S).trace = ↑(prob S F G a b)
```

### `PPTGame.born`

PPTGame.lean, line 141

```lean
def born (R : Matrix (I × I) (I × I) ℂ) (E H : Matrix I I ℂ) : ℝ :=
  ((E ⊗ₖ H) * R).trace.re
```

### `PPTGame.score`

PPTGame.lean, line 176

```lean
def score (V p : Q → Q → A → B → ℝ) : ℝ :=
  (∑ q, ∑ r, ∑ a, ∑ b, V q r a b * p q r a b) / (Fintype.card Q : ℝ) ^ 2
```

### `PPTGame.productStates`

PPTGame.lean, line 278

```lean
def productStates (I : Type) [Fintype I] : Set (Matrix (I × I) (I × I) ℂ) :=
  {R | ∃ X Y : Matrix I I ℂ, X.PosSemidef ∧ X.trace = 1 ∧ Y.PosSemidef ∧ Y.trace = 1 ∧ R = X ⊗ₖ Y}
```

### `PPTGame.shared_bound`

PPTGame.lean, line 235

```lean
theorem shared_bound {V : Q → Q → A → B → ℝ}
    (det : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Q → A → ℝ) (s : Ω → Q → B → ℝ)
    (hp : ∀ z q a, 0 ≤ p z q a) (hs : ∀ z r b, 0 ≤ s z r b)
    (tp : ∀ z q, ∑ a, p z q a = 1) (ts : ∀ z r, ∑ b, s z r b = 1)
    (mp : ∀ q a, Measurable fun z => p z q a) (ms : ∀ r b, Measurable fun z => s z r b) :
    score V (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
      1 - 1 / (Fintype.card Q : ℝ) ^ 2
```

### `PPTGame.separable_bound`

PPTGame.lean, line 298

```lean
theorem separable_bound [DecidableEq I] [Nonempty Q] [Nonempty A] [Nonempty B]
    {V : Q → Q → A → B → ℝ}
    (det : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1)
    {E : Q → A → Matrix I I ℂ} {H : Q → B → Matrix I I ℂ}
    (he : ∀ q a, (E q a).PosSemidef) (hh : ∀ r b, (H r b).PosSemidef)
    (te : ∀ q, ∑ a, E q a = 1) (th : ∀ r, ∑ b, H r b = 1)
    {R : Matrix (I × I) (I × I) ℂ} (sep : R ∈ closure (convexHull ℝ (productStates I))) :
    bell V E H R ≤ 1 - 1 / (Fintype.card Q : ℝ)^2
```

## Support-game interpretation

### `PPTGame.GameOn`

PPTGame.lean, line 439

```lean
def GameOn (R : Matrix (I × I) (I × I) ℂ) (Q : Type) [Fintype Q] : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (_ : Nonempty Q) (_ : Nonempty A) (_ : Nonempty B)
    (V : Q → Q → A → B → ℝ) (E : Q → A → Matrix I I ℂ) (H : Q → B → Matrix I I ℂ),
    (∀ q r a b, V q r a b = 0 ∨ V q r a b = 1) ∧
    (∀ q a, (E q a).PosSemidef) ∧ (∀ r b, (H r b).PosSemidef) ∧
    (∀ q, ∑ a, E q a = 1) ∧ (∀ r, ∑ b, H r b = 1) ∧
    (∀ q a, ∃ (w : ℚ) (x : I → ℚ), 0 ≤ w ∧ ∀ i j, E q a i j = ↑(w * (x i * x j))) ∧
    (∀ r b, ∃ (w : ℚ) (x : I → ℚ), 0 ≤ w ∧ ∀ i j, H r b i j = ↑(w * (x i * x j))) ∧
    (∀ q r a b, 0 ≤ born R (E q a) (H r b)) ∧
    (∀ q r a b, ∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born R (E q a) (H r b) = 1) ∧
    (∀ q r a b, V q r a b = 1 ↔ 0 < born R (E q a) (H r b)) ∧
    (∀ q r r' a, ∑ b, born R (E q a) (H r b) = ∑ b, born R (E q a) (H r' b)) ∧
    (∀ q q' r b, ∑ a, born R (E q a) (H r b) = ∑ a, born R (E q' a) (H r b)) ∧
    (∀ q r, (∑ a, ∑ b, V q r a b * born R (E q a) (H r b)) = 1) ∧
    score V (fun q r a b => born R (E q a) (H r b)) = 1 ∧
    (∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ)^2 - 1) ∧
    0 < 1 / (Fintype.card Q : ℝ)^2 ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p : Ω → Q → A → ℝ) (s : Ω → Q → B → ℝ),
      (∀ z q a, 0 ≤ p z q a) → (∀ z r b, 0 ≤ s z r b) →
      (∀ z q, ∑ a, p z q a = 1) → (∀ z r, ∑ b, s z r b = 1) →
      (∀ q a, Measurable fun z => p z q a) → (∀ r b, Measurable fun z => s z r b) →
      score V (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
        1 - 1 / (Fintype.card Q : ℝ)^2
```

### `PPTGame.HasPerfectGame`

PPTGame.lean, line 467

```lean
def HasPerfectGame (R : Matrix (I × I) (I × I) ℂ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q), GameOn R Q
```

### `PPTGame.tiles_strategy`

PPTGame.lean, line 591

```lean
theorem tiles_strategy :
    ∃ n : ℕ, 0 < n ∧
      (density (tilesPower n)).PosSemidef ∧ (density (tilesPower n)).trace = 1 ∧
      ptA (density (tilesPower n)) = density (tilesPower n) ∧
      ptB (density (tilesPower n)) = density (tilesPower n) ∧
      density (tilesPower n) ∉ closure (convexHull ℝ (productStates (Fin n → Cell → Tiles.D))) ∧
      HasPerfectGame (density (tilesPower n))
```

### `PPTGame.exists_ppt_strategy`

PPTGame.lean, line 604

```lean
theorem exists_ppt_strategy :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (R : Matrix (I × I) (I × I) ℂ),
      R.PosSemidef ∧ R.trace = 1 ∧ ptA R = R ∧ ptB R = R ∧
      (ptA R).PosSemidef ∧ (ptB R).PosSemidef ∧
      R ∉ closure (convexHull ℝ (productStates I)) ∧ HasPerfectGame R
```

## Singlet obstruction

### `PPTGame.Bit`

PPTGame.lean, line 656

```lean
abbrev Bit := Fin 2
```

### `PPTGame.singlet`

PPTGame.lean, line 659

```lean
def singlet : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  let v : Bit × Bit → ℂ := fun p => if p.1 = p.2 then 0 else if p.1 = 0 then 1 else -1
  (1/2 : ℂ) • Matrix.vecMulVec v (star v)
```

### `PPTGame.filtered`

PPTGame.lean, line 686

```lean
def filtered (S : State I T) : Set (Matrix (Bit × Bit) (Bit × Bit) ℂ) :=
  {R | ∃ (m k : ℕ) (A B : Fin k → Matrix Bit (Fin m → I) ℂ),
    R = ∑ l, (A l ⊗ₖ B l) * density (blocks (Fin m) S) * (A l ⊗ₖ B l)ᴴ}
```

### `PPTGame.ppt_singlet_bound`

PPTGame.lean, line 664

```lean
theorem ppt_singlet_bound {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (h : (ptB R).PosSemidef) :
    (singlet * R).trace.re ≤ R.trace.re / 2
```

### `PPTGame.filtered_bound`

PPTGame.lean, line 691

```lean
theorem filtered_bound {S : State I T} (h : Alive S) (pt : PT S)
    {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (hr : R ∈ closure (filtered S)) :
    (singlet * R).trace.re ≤ R.trace.re / 2
```

### `PPTGame.success_fidelity`

PPTGame.lean, line 704

```lean
theorem success_fidelity {S : State I T} (h : Alive S) (pt : PT S)
    {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (hr : R ∈ closure (filtered S))
    (positive : 0 < R.trace.re) : (singlet * R).trace.re / R.trace.re ≤ 1/2
```

### `PPTGame.no_singlet`

PPTGame.lean, line 720

```lean
theorem no_singlet {S : State I T} (h : Alive S) (pt : PT S) :
    singlet ∉ closure (filtered S)
```

### `PPTGame.filter_success`

PPTGame.lean, line 1648

```lean
theorem filter_success {S : State I T} (h : Alive S) (m : ℕ) :
    ∃ A B : Matrix Bit (Fin m → I) ℂ,
      0 < (((A ⊗ₖ B) * density (blocks (Fin m) S) * (A ⊗ₖ B)ᴴ).trace).re ∧
      (A ⊗ₖ B) * density (blocks (Fin m) S) * (A ⊗ₖ B)ᴴ ∈ filtered S
```

### `PPTGame.perfect_bound_entanglement`

PPTGame.lean, line 728

```lean
theorem perfect_bound_entanglement :
    ∃ n : ℕ, 0 < n ∧
      (density (tilesPower n)).PosSemidef ∧ (density (tilesPower n)).trace = 1 ∧
      ptA (density (tilesPower n)) = density (tilesPower n) ∧
      ptB (density (tilesPower n)) = density (tilesPower n) ∧
      density (tilesPower n) ∉ closure (convexHull ℝ (productStates (Fin n → Cell → Tiles.D))) ∧
      HasPerfectGame (density (tilesPower n)) ∧
      singlet ∉ closure (filtered (tilesPower n)) ∧
      ∀ R ∈ closure (filtered (tilesPower n)), 0 < R.trace.re →
        (singlet * R).trace.re / R.trace.re ≤ 1/2
```

## Fixed power and coloring support game

### `PPTGame.Quantitative.Questions`

PPTGame.lean, line 1540

```lean
abbrev Questions := Fin 241 → Quad Tiles.J → Bool
```

### `PPTGame.Quantitative.explicit_bound_entanglement`

PPTGame.lean, line 1567

```lean
theorem explicit_bound_entanglement :
    Fintype.card Questions = 2^150625 ∧
    Fintype.card (Fin 241 → Cell → Tiles.D) = 3^964 ∧
    (density (tilesPower 241)).PosSemidef ∧ (density (tilesPower 241)).trace = 1 ∧
    ptA (density (tilesPower 241)) = density (tilesPower 241) ∧
    ptB (density (tilesPower 241)) = density (tilesPower 241) ∧
    density (tilesPower 241) ∉ closure (convexHull ℝ (productStates (Fin 241 → Cell → Tiles.D))) ∧
    GameOn (density (tilesPower 241)) Questions ∧
    1 / (Fintype.card Questions : ℝ)^2 = 1 / (2 : ℝ)^301250 ∧
    singlet ∉ closure (filtered (tilesPower 241)) ∧
    ∀ R ∈ closure (filtered (tilesPower 241)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1/2
```

## Fixed selection game

### `PPTGame.SelectionGame.Pick`

PPTGame.lean, line 1687

```lean
abbrev Pick (m n : ℕ) := ↥(powersetCard m (univ : Finset (Fin n)))
```

### `PPTGame.SelectionGame.enumPick`

PPTGame.lean, line 1689

```lean
def enumPick (s : Pick m n) : Fin m ↪o Fin n :=
  s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2
```

### `PPTGame.SelectionGame.Node`

PPTGame.lean, line 1692

```lean
abbrev Node (m n : ℕ) (Q : Type) := Pick m n × (Fin m → Q)
```

### `PPTGame.SelectionGame.first`

PPTGame.lean, line 1694

```lean
def first (s : Pick 3 5) (d : D) : J := enumPick s d
```

### `PPTGame.SelectionGame.step`

PPTGame.lean, line 1696

```lean
def step (p : Q → A → L) (q : Node m n Q) (a : Fin m × A) : Fin n × L :=
  (enumPick q.1 a.1, p (q.2 a.1) a.2)
```

### `PPTGame.SelectionGame.Tree`

PPTGame.lean, line 1699

```lean
abbrev Tree := Node 3 5 (Node 3 5 (Node 3 5 (Pick 3 5)))
```

### `PPTGame.SelectionGame.Question`

PPTGame.lean, line 1700

```lean
abbrev Question := Node 121 241 Tree
```

### `PPTGame.SelectionGame.Answer`

PPTGame.lean, line 1701

```lean
abbrev Answer := Fin 121 × Quad D
```

### `PPTGame.SelectionGame.Board`

PPTGame.lean, line 1702

```lean
abbrev Board := Fin 241 × Quad J
```

### `PPTGame.SelectionGame.word`

PPTGame.lean, line 1704

```lean
def word : Tree → Quad D → Quad J := step (step (step first))
```

### `PPTGame.SelectionGame.position`

PPTGame.lean, line 1706

```lean
def position : Question → Answer → Board := step word
```

### `PPTGame.SelectionGame.payoff`

PPTGame.lean, line 1708

```lean
def payoff (q r : Question) (a b : Answer) : ℝ :=
  if position q a = position r b then 0 else 1
```

### `PPTGame.SelectionGame.position_injective`

PPTGame.lean, line 1723

```lean
theorem position_injective (q : Question) : Function.Injective (position q)
```

### `PPTGame.SelectionGame.question_count`

PPTGame.lean, line 1736

```lean
theorem question_count :
    Fintype.card Question = Nat.choose 241 121 * 10^4840
```

### `PPTGame.SelectionGame.answer_count`

PPTGame.lean, line 1746

```lean
theorem answer_count : Fintype.card Answer = 9801
```

### `PPTGame.SelectionGame.board_count`

PPTGame.lean, line 1749

```lean
theorem board_count : Fintype.card Board = 150625
```

### `PPTGame.SelectionGame.collision`

PPTGame.lean, line 1802

```lean
theorem collision (f g : Question → Answer) :
    ∃ q r, position q (f q) = position r (g r)
```

### `PPTGame.SelectionGame.randomized`

PPTGame.lean, line 1822

```lean
theorem randomized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p s : Ω → Question → Answer → ℝ)
    (hp : ∀ z q a, 0 ≤ p z q a) (hs : ∀ z r b, 0 ≤ s z r b)
    (tp : ∀ z q, ∑ a, p z q a = 1) (ts : ∀ z r, ∑ b, s z r b = 1)
    (mp : ∀ q a, Measurable fun z => p z q a) (ms : ∀ r b, Measurable fun z => s z r b) :
    score payoff (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
      1 - 1 / (Fintype.card Question : ℝ)^2
```

### `PPTGame.SelectionGame.strict_gap`

PPTGame.lean, line 1832

```lean
theorem strict_gap :
    0 < 1 / (Fintype.card Question : ℝ)^2 ∧
    1 / (Fintype.card Question : ℝ)^2 = 1 / (((Nat.choose 241 121 : ℕ) : ℝ)*10^4840)^2
```

### `PPTGame.SelectionGame.Block`

PPTGame.lean, line 1885

```lean
abbrev Block := Cell → D
```

### `PPTGame.SelectionGame.Local`

PPTGame.lean, line 1886

```lean
abbrev Local := Fin 241 → Block
```

### `PPTGame.SelectionGame.Scored`

PPTGame.lean, line 1978

```lean
def Scored {Q A L : Type} [Fintype Q] [Fintype A] (p : Q → A → L)
    (V : Q → Q → A → A → ℝ) [Fintype I] [DecidableEq I] (R : Matrix (I × I) (I × I) ℂ) : Prop :=
  ∃ E H : Q → A → Matrix I I ℂ,
    (∀ q a, (E q a).PosSemidef) ∧ (∀ r b, (H r b).PosSemidef) ∧
    (∀ q, ∑ a, E q a = 1) ∧ (∀ r, ∑ b, H r b = 1) ∧
    (∀ q a i j, ∃ w : ℚ, E q a i j = ↑w) ∧
    (∀ r b i j, ∃ w : ℚ, H r b i j = ↑w) ∧
    (∀ q r a b, 0 ≤ born R (E q a) (H r b)) ∧
    (∀ q r a b, ∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born R (E q a) (H r b) = 1) ∧
    (∀ q r r' a, ∑ b, born R (E q a) (H r b) = ∑ b, born R (E q a) (H r' b)) ∧
    (∀ q q' r b, ∑ a, born R (E q a) (H r b) = ∑ a, born R (E q' a) (H r b)) ∧
    (∀ q r a b, p q a = p r b → born R (E q a) (H r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, V q r a b * born R (E q a) (H r b) = 1) ∧
    score V (fun q r a b => born R (E q a) (H r b)) = 1
```

### `PPTGame.SelectionGame.Realizes`

PPTGame.lean, line 1994

```lean
abbrev Realizes [Fintype I] [DecidableEq I] (R : Matrix (I × I) (I × I) ℂ) : Prop :=
  Scored position payoff R
```

### `PPTGame.SelectionGame.measurements`

PPTGame.lean, line 2051

```lean
theorem measurements : Realizes (density (tilesPower 241))
```

### `PPTGame.SelectionGame.selection_bound_entanglement`

PPTGame.lean, line 2067

```lean
theorem selection_bound_entanglement :
    Nonempty Question ∧ Nonempty Answer ∧
    Fintype.card Question = Nat.choose 241 121 * 10^4840 ∧
    Fintype.card Answer = 9801 ∧
    Fintype.card Local = 3^964 ∧
    (density (tilesPower 241)).PosSemidef ∧ (density (tilesPower 241)).trace = 1 ∧
    ptA (density (tilesPower 241)) = density (tilesPower 241) ∧
    ptB (density (tilesPower 241)) = density (tilesPower 241) ∧
    density (tilesPower 241) ∉ closure (convexHull ℝ (productStates Local)) ∧
    Realizes (density (tilesPower 241)) ∧
    singlet ∉ closure (filtered (tilesPower 241)) ∧
    (∀ R ∈ closure (filtered (tilesPower 241)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1/2) ∧
    (∀ f g : Question → Answer,
      ∑ q, ∑ r, payoff q r (f q) (g r) ≤ (Fintype.card Question : ℝ)^2 - 1) ∧
    0 < 1 / (Fintype.card Question : ℝ)^2 ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p s : Ω → Question → Answer → ℝ),
      (∀ z q a, 0 ≤ p z q a) → (∀ z r b, 0 ≤ s z r b) →
      (∀ z q, ∑ a, p z q a = 1) → (∀ z r, ∑ b, s z r b = 1) →
      (∀ q a, Measurable fun z => p z q a) → (∀ r b, Measurable fun z => s z r b) →
      score payoff (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
        1 - 1 / (Fintype.card Question : ℝ)^2
```

### `PPTGame.SelectionGame.unique_loss`

PPTGame.lean, line 2210

```lean
theorem unique_loss (q : Question) :
    ∃ (r : Question) (f g : Question → Answer),
      ∀ x y, position x (f x) = position y (g y) ↔ x = q ∧ y = r
```

### `PPTGame.SelectionGame.exact_classical`

PPTGame.lean, line 2235

```lean
theorem exact_classical (q : Question) :
    ∃ (r : Question) (f g : Question → Answer),
      (∀ x y, payoff x y (f x) (g y) = 0 ↔ x = q ∧ y = r) ∧
      (∑ x, ∑ y, payoff x y (f x) (g y)) = (Fintype.card Question : ℝ)^2 - 1 ∧
      score payoff (fun x y a b => (if a = f x then 1 else 0) * (if b = g y then 1 else 0)) =
        1 - 1 / (Fintype.card Question : ℝ)^2
```

### `PPTGame.SelectionGame.deletion`

PPTGame.lean, line 2265

```lean
theorem deletion (q : Question) :
    ∃ (f g : Question → Answer),
      (∀ x y, x ≠ q → payoff x y (f x) (g y) = 1) ∧
      (∀ x y, y ≠ q → payoff x y (g x) (f y) = 1)
```

## Explicit measurements

### `PPTGame.Direct.slotAt`

PPTGame.lean, line 2298

```lean
def slotAt (U : K → M I) (k : K) : M I →ₗ[ℚ] M (K → I) where
  toFun A := tenM (fun j => if j = k then A else U j)
  map_add' A B := by
    funext r s
    simp only [Pi.add_apply, fiber, add_mul]
  map_smul' w A := by
    funext r s
    simp only [fiber, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
```

### `PPTGame.Direct.front`

PPTGame.lean, line 2317

```lean
def front (X Y : Fin n → M I) (d : ℕ) (k : Fin n) : M I :=
  if k.val < d then X k else Y k
```

### `PPTGame.Direct.telescope`

PPTGame.lean, line 2337

```lean
theorem telescope (X Y : Fin n → M I) :
    (∑ i : Fin n, slotAt (front X Y i.val) i (Y i - X i)) = tenM Y - tenM X
```

### `PPTGame.Direct.tensor_gap`

PPTGame.lean, line 2346

```lean
theorem tensor_gap {X Y : Fin n → M I} {P : Fin n → V I → Prop}
    (hx : ∀ i, Cone (P i) (X i)) (hy : ∀ i, Cone (P i) (Y i))
    (hd : ∀ i, Cone (P i) (Y i - X i)) :
    Cone (fun z => ∃ x, z = ten x ∧ ∀ i, P i (x i)) (tenM Y - tenM X)
```

### `PPTGame.Direct.report`

PPTGame.lean, line 2367

```lean
def report (R : Fin n → M I) (i : Fin n) (A C : M I) : M (Fin n → I) :=
  slotAt R i A + (slotAt (front R (fun _ => BoundGame.diag) i.val) i C - slotAt R i C)
```

### `PPTGame.Direct.report_cone`

PPTGame.lean, line 2370

```lean
theorem report_cone [Fintype I] {P : V I → Prop} {R : Fin n → M I}
    (hr : ∀ i, Positive (R i)) (hc : ∀ i, Positive (BoundGame.diag - R i))
    (i : Fin n) {A C : M I} (ha : Cone P A) (hb : Cone P C) :
    Cone (fun z => ∃ x, z = ten x ∧ P (x i)) (report R i A C)
```

### `PPTGame.Direct.report_sum`

PPTGame.lean, line 2408

```lean
theorem report_sum {L : Type} [Fintype L] [NeZero m]
    (e : Fin m ↪o Fin n) (R : Fin n → M I) (A C : Fin m → L → M I)
    (ho : ∀ k ∉ Set.range e, R k = BoundGame.diag)
    (hc : ∀ i, ∑ a, C i a = BoundGame.diag - R (e i))
    (ha : ∀ i, ∑ a, A i a = (∑ a, C i a) + (1/(m:ℚ)) • R (e i)) :
    ∑ a : Fin m × L, report R (e a.1) (A a.1 a.2) (C a.1 a.2) = BoundGame.diag
```

### `PPTGame.Direct.nodeData`

PPTGame.lean, line 2446

```lean
def nodeData (s b : Bool) (q : Pick 3 5) : Twins D :=
  let T := triple (family s (first q 0)) (family s (first q 1)) (family s (first q 2))
  if b then ⟨T.y,T.x,fun i => (T.w i)⁻¹⟩ else T
```

### `PPTGame.Direct.bit`

PPTGame.lean, line 2477

```lean
def bit (s : Bool) : Cell → Bool := if s then Prod.snd else Prod.fst
```

### `PPTGame.Direct.treeData`

PPTGame.lean, line 2479

```lean
def treeData (s : Bool) (b : Cell → Bool) (q : Tree) : Twins (Quad D) :=
  branch (nodeData s (b (false,false)) q.1) fun i =>
    branch (nodeData s (b (false,true)) (q.2 i).1) fun j =>
      branch (nodeData s (b (true,false)) ((q.2 i).2 j).1) fun k =>
        nodeData s (b (true,true)) (((q.2 i).2 j).2 k)
```

### `PPTGame.Direct.dataAt`

PPTGame.lean, line 2501

```lean
def dataAt (s : Bool) (q : Tree) : Twins Block :=
  relabel (coords D) (treeData s (bit s) q)
```

### `PPTGame.Direct.data_plane`

PPTGame.lean, line 2513

```lean
theorem data_plane (s : Bool) (q : Tree) (r : Quad D) (a b : ℚ) :
    faces (bit s) (family s) (word q r)
      (a • (dataAt s q).x (unpack r) + b • (dataAt s q).y (unpack r))
```

### `PPTGame.Direct.leaf`

PPTGame.lean, line 2522

```lean
def leaf (B : Twins I) (t : ℚ) (r : I) : M I :=
  (B.w r / 4) • ket (B.x r + (t / B.w r) • B.y r)
```

### `PPTGame.Direct.plus`

PPTGame.lean, line 2525

```lean
def plus (B : Twins I) (r : I) : M I := (1/121 : ℚ) • leaf B 1 r
```

### `PPTGame.Direct.minus`

PPTGame.lean, line 2527

```lean
def minus (B : Twins I) (r : I) : M I := (1/120 : ℚ) • leaf B (-1) r
```

### `PPTGame.Direct.residual`

PPTGame.lean, line 2538

```lean
def residual (B : Twins I) : M I :=
  (1/120 : ℚ) • ((121 : ℚ) • BoundGame.diag - polarized B 1)
```

### `PPTGame.Direct.local_sum`

PPTGame.lean, line 2565

```lean
theorem local_sum {B : Twins I} (hd : Dual B) :
    (∑ r, minus B r) = BoundGame.diag - residual B ∧
    (∑ r, plus B r) = (∑ r, minus B r) + (1/121 : ℚ) • residual B
```

### `PPTGame.Direct.remaining`

PPTGame.lean, line 2593

```lean
def remaining (s : Bool) (q : Question) : Fin 241 → M Block :=
  Function.extend (enumPick q.1) (fun i => residual (dataAt s (q.2 i)))
    (fun _ => BoundGame.diag)
```

### `PPTGame.Direct.entries`

PPTGame.lean, line 2615

```lean
def entries (s : Bool) (q : Question) (a : Answer) : M Local :=
  let B := dataAt s (q.2 a.1)
  report (remaining s q) (enumPick q.1 a.1) (plus B (unpack a.2)) (minus B (unpack a.2))
```

### `PPTGame.Direct.entries_sum`

PPTGame.lean, line 2619

```lean
theorem entries_sum (s : Bool) (q : Question) : ∑ a, entries s q a = BoundGame.diag
```

### `PPTGame.Direct.entries_cone`

PPTGame.lean, line 2633

```lean
theorem entries_cone (s : Bool) (q : Question) (a : Answer) :
    Cone (fun z => ∃ x, z = ten x ∧
      faces (bit s) (family s) (position q a).2 (x (position q a).1)) (entries s q a)
```

### `PPTGame.Direct.toComplex`

PPTGame.lean, line 2647

```lean
def toComplex (U : M I) : Matrix I I ℂ := Matrix.of fun i j => (U i j : ℂ)
```

### `PPTGame.Direct.povm`

PPTGame.lean, line 2691

```lean
def povm (s : Bool) (q : Question) (a : Answer) : Matrix Local Local ℂ :=
  toComplex (entries s q a)
```

### `PPTGame.Direct.povm_trace`

PPTGame.lean, line 2701

```lean
theorem povm_trace (q r : Question) (a b : Answer) :
    (∃ z : ℚ, ((povm false q a ⊗ₖ povm true r b) * density (tilesPower 241)).trace = ↑z) ∧
    (position q a = position r b →
      born (density (tilesPower 241)) (povm false q a) (povm true r b) = 0)
```

### `PPTGame.Direct.consequences`

PPTGame.lean, line 2720

```lean
theorem consequences (R : Matrix (I × I) (I × I) ℂ) (hR : R.PosSemidef) (ht : R.trace = 1)
    (p : Q → A → L) (V : Q → Q → A → A → ℝ)
    (rule : ∀ q r a b, V q r a b = if p q a = p r b then 0 else 1)
    (E H : Q → A → Matrix I I ℂ)
    (he : ∀ q a, (E q a).PosSemidef) (hh : ∀ r b, (H r b).PosSemidef)
    (te : ∀ q, ∑ a, E q a = 1) (th : ∀ r, ∑ b, H r b = 1)
    (h : ∀ q r a b, (∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
      (p q a = p r b → born R (E q a) (H r b) = 0)) :
    (∀ q r a b, 0 ≤ born R (E q a) (H r b)) ∧
    (∀ q r a b, ∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born R (E q a) (H r b) = 1) ∧
    (∀ q r r' a, ∑ b, born R (E q a) (H r b) = ∑ b, born R (E q a) (H r' b)) ∧
    (∀ q q' r b, ∑ a, born R (E q a) (H r b) = ∑ a, born R (E q' a) (H r b)) ∧
    (∀ q r a b, p q a = p r b → born R (E q a) (H r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, V q r a b * born R (E q a) (H r b) = 1) ∧
    score V (fun q r a b => born R (E q a) (H r b)) = 1
```

### `PPTGame.Direct.formula_perfect`

PPTGame.lean, line 2760

```lean
theorem formula_perfect :
    (∀ s q a, (povm s q a).PosSemidef) ∧
    (∀ s q, ∑ a, povm s q a = 1) ∧
    (∀ s q a i j, ∃ t : ℚ, povm s q a i j = ↑t) ∧
    (∀ q r a b, 0 ≤ born (density (tilesPower 241)) (povm false q a) (povm true r b)) ∧
    (∀ q r a b, ∃ z : ℚ,
      ((povm false q a ⊗ₖ povm true r b) * density (tilesPower 241)).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born (density (tilesPower 241)) (povm false q a) (povm true r b) = 1) ∧
    (∀ q r r' a,
      ∑ b, born (density (tilesPower 241)) (povm false q a) (povm true r b) =
      ∑ b, born (density (tilesPower 241)) (povm false q a) (povm true r' b)) ∧
    (∀ q q' r b,
      ∑ a, born (density (tilesPower 241)) (povm false q a) (povm true r b) =
      ∑ a, born (density (tilesPower 241)) (povm false q' a) (povm true r b)) ∧
    (∀ q r a b, position q a = position r b →
      born (density (tilesPower 241)) (povm false q a) (povm true r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, payoff q r a b *
      born (density (tilesPower 241)) (povm false q a) (povm true r b) = 1) ∧
    score payoff (fun q r a b =>
      born (density (tilesPower 241)) (povm false q a) (povm true r b)) = 1
```

### `PPTGame.Direct.formula_realizes`

PPTGame.lean, line 2787

```lean
theorem formula_realizes : Realizes (density (tilesPower 241))
```

### `PPTGame.Direct.direct_separation`

PPTGame.lean, line 2795

```lean
theorem direct_separation :
    (density (tilesPower 241)).PosSemidef ∧ (density (tilesPower 241)).trace = 1 ∧
    ptA (density (tilesPower 241)) = density (tilesPower 241) ∧
    ptB (density (tilesPower 241)) = density (tilesPower 241) ∧
    bell payoff (povm false) (povm true) (density (tilesPower 241)) = 1 ∧
    (∀ R ∈ closure (convexHull ℝ (productStates Local)),
      bell payoff (povm false) (povm true) R ≤ 1 - 1 / (Fintype.card Question : ℝ)^2) ∧
    1 - 1 / (Fintype.card Question : ℝ)^2 < 1 ∧
    density (tilesPower 241) ∉ closure (convexHull ℝ (productStates Local)) ∧
    singlet ∉ closure (filtered (tilesPower 241)) ∧
    ∀ R ∈ closure (filtered (tilesPower 241)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1/2
```

### `PPTGame.Direct.unit_interval`

PPTGame.lean, line 2826

```lean
theorem unit_interval {A : Type} [Fintype A] [Fintype I]
    (R : Matrix (I × I) (I × I) ℂ) (E H : A → Matrix I I ℂ)
    (hn : ∀ x y, 0 ≤ born R (E x) (H y)) (ht : ∑ x, ∑ y, born R (E x) (H y) = 1)
    (a b : A) (hz : ∃ t : ℚ, ((E a ⊗ₖ H b) * R).trace = ↑t) :
    ∃ t : ℚ, t ∈ Set.Icc (0 : ℚ) 1 ∧ ((E a ⊗ₖ H b) * R).trace = ↑t
```

### `PPTGame.Direct.formula_probability`

PPTGame.lean, line 2840

```lean
theorem formula_probability (q r : Question) (a b : Answer) :
    ∃ t : ℚ, t ∈ Set.Icc (0 : ℚ) 1 ∧
      ((povm false q a ⊗ₖ povm true r b) * density (tilesPower 241)).trace = ↑t
```
