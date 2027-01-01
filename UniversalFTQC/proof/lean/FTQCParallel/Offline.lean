module

public import FTQCParallel.Online

/-! # Counting exact terminal computations via labelled Clifford+T rounds

A whole logical list may choose its own physical program. The output is
tested only at termination. The list of permutations uses most recent first.
-/
@[expose] public section
noncomputable section
namespace FTQC.Flagship.Converse.Offline

open Real
open scoped Classical

@[ext] structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def flip (b : Bool) (x : ℝ) : ℝ := if b then -x else x

def step (b : Bool) (v : V) : V :=
  ⟨v.z + v.y, flip b (v.z - v.y), flip b (√2 * v.x)⟩

def state : List Bool → V
  | [] => ⟨0,0,1⟩
  | b :: w => step b (state w)

/-- Parity of the rational part in Z[sqrt 2], expressed inside the reals. -/
def Residue (p x : ℝ) : Prop := ∃ a b : ℤ, x = p + 2 * a + √2 * b

theorem disjoint {x y : ℝ} (a : Residue 1 x) (b : Residue 0 y) : x ≠ y := by
  rintro rfl
  obtain ⟨i,j,h⟩ := a
  obtain ⟨k,l,g⟩ := b
  have eq : 1 + 2 * ((i:ℝ)-k) = √2 * ((l:ℝ)-j) := by linear_combination g - h
  have sq : (1 + 2 * ((i:ℝ)-k))^2 = 2 * ((l:ℝ)-j)^2 := by
    rw [eq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have z : (1 + 2 * (i-k))^2 = 2 * (l-j)^2 := by exact_mod_cast sq
  have w : 1 + 2 * (2*(i-k) + 2*(i-k)^2) = 2 * (l-j)^2 := by
    rw [← z]; ring
  omega

theorem invariant (w : List Bool) (a : Bool) :
    Residue 1 (state (a::w)).x ∧ Residue 1 (state (a::w)).y ∧
    Residue 0 (state (a::w)).z := by
  induction w generalizing a with
  | nil =>
    cases a
    · exact ⟨⟨0,0,by simp [state,step]⟩,⟨0,0,by simp [state,step,flip]⟩,
        ⟨0,0,by simp [state,step,flip]⟩⟩
    · exact ⟨⟨0,0,by simp [state,step]⟩,⟨-1,0,by norm_num [state,step,flip]⟩,
        ⟨0,0,by simp [state,step,flip]⟩⟩
  | cons b w ih =>
    obtain ⟨⟨i,j,hx⟩,⟨k,l,hy⟩,⟨m,n,hz⟩⟩ := ih b
    rw [state]
    have sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    constructor
    · refine ⟨m+k,n+l,?_⟩
      dsimp only [step]
      rw [hz,hy]; push_cast; ring
    cases a
    · refine ⟨⟨m-k-1,n-l,?_⟩,⟨j,1+2*i,?_⟩⟩
      · dsimp [step,flip]; rw [hz,hy]; push_cast; ring
      · dsimp [step,flip]; rw [hx]; push_cast; linear_combination (j:ℝ) * sq
    · refine ⟨⟨k-m,l-n,?_⟩,⟨-j,-(1+2*i),?_⟩⟩
      · dsimp [step,flip]; rw [hz,hy]; push_cast; ring
      · dsimp [step,flip]; rw [hx]; push_cast; linear_combination -(j:ℝ) * sq

theorem distinct {w u : List Bool} (len : w.length = u.length) :
    (state w).y ≠ (state u).z := by
  cases w with
  | nil => cases u with
    | nil => simp [state]
    | cons => simp at len
  | cons b w => cases u with
    | nil => simp at len
    | cons c u => exact disjoint (invariant w b).2.1 (invariant u c).2.2

theorem injective_state {w u : List Bool} (len : w.length = u.length)
    (e : state w = state u) : w = u := by
  induction w generalizing u with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a w ih =>
    cases u with
    | nil => simp at len
    | cons b u =>
      have same := Nat.succ.inj len
      have ex := congrArg V.x e
      have ey := congrArg V.y e
      have ez := congrArg V.z e
      rw [state,state] at ex ey ez
      dsimp only [step] at ex ey ez
      have ab : a = b := by
        by_contra ne
        apply distinct same
        cases a <;> cases b
        · contradiction
        · change (state w).z - (state w).y = -((state u).z - (state u).y) at ey
          linear_combination (ex - ey)/2
        · change -((state w).z - (state w).y) = (state u).z - (state u).y at ey
          linear_combination (ex + ey)/2
        · contradiction
      subst b
      have y : (state w).z - (state w).y = (state u).z - (state u).y := by
        cases a
        · exact ey
        · exact neg_injective ey
      have x : √2 * (state w).x = √2 * (state u).x := by
        cases a <;> simpa [flip] using ez
      have ev : state w = state u := by
        have hx := mul_left_cancel₀ (by positivity : (√2:ℝ) ≠ 0) x
        have hy : (state w).y = (state u).y := by linear_combination (ex - y)/2
        have hz : (state w).z = (state u).z := by linear_combination (ex + y)/2
        exact V.ext hx hy hz
      exact congrArg (List.cons a) (ih same ev)

variable {h d : ℕ}

abbrev Letter (h : ℕ) := Equiv.Perm (Fin h)

/-- Probe i sets just the ith control. Data wire j receives that
control at a round exactly when the chosen permutation sends j to i. -/
def probe (w : List (Letter h)) (j i : Fin h) : V :=
  state (w.map fun σ => decide (σ j = i))

theorem recover {w u : List (Letter h)} (len : w.length = u.length)
    (e : probe w = probe u) : w = u := by
  have bits (j i : Fin h) :
      (w.map fun σ => decide (σ j = i)) = (u.map fun σ => decide (σ j = i)) :=
    injective_state (by simp [len]) (congrFun (congrFun e j) i)
  clear e
  induction w generalizing u with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a w ih =>
    cases u with
    | nil => simp at len
    | cons b u =>
      simp only [List.map_cons,List.cons.injEq] at bits
      have ab : a = b := by
        apply Equiv.ext
        intro j
        simpa using (bits j (b j)).1
      exact congrArg₂ List.cons ab (ih (Nat.succ.inj len) (fun j i => (bits j i).2))

def table (xs : Fin d → Letter h) := probe (List.ofFn xs)

theorem distinct_tables : Function.Injective (table (d:=d) (h:=h)) := by
  intro x y e
  have k : List.ofFn x = List.ofFn y := recover (by simp) e
  exact List.ofFn_injective k

/-- An abstract terminal description that determines every one-hot
table needs at least this many distinct records. -/
theorem capacity {R : Type} [Fintype R] (read : R → Fin h → Fin h → V)
    (hit : ∀ xs : Fin d → Letter h, ∃ r, read r = table xs) :
    (Nat.factorial h)^d ≤ Fintype.card R := by
  have inj : Function.Injective (fun x => (hit x).choose) := by
    intro x y e
    exact distinct_tables ((hit x).choose_spec.symm.trans
      ((congrArg read e).trans (hit y).choose_spec))
  simpa only [Letter,Fintype.card_fun,Fintype.card_fin,Fintype.card_perm] using
    Fintype.card_le_of_injective _ inj

open FTQC FTQC.Flagship FTQC.Flagship.Converse Matrix
open scoped Kronecker ComplexConjugate

variable {l n t C : ℕ} {row : Row} {m : Installation l n}

/-- A terminal program is allowed to depend on the entire target. Its
noiseless decoded map is specified on all matrix units by the sum below. -/
def Terminal (m : Installation l n) (row : Row) (t : ℕ) (U : Mat (Bits l)) : Prop :=
  ∃ prog : Program (Fin n) Unit, prog.Every (Layer.physical row m.graph) ∧ prog.depth ≤ t ∧
    let I := prog.execute (quiet n) []
    ∀ ρ, (∑ a : I.priv () × Ends m, act (decoded m (I.K () a.1) a.2) ρ) = act U ρ

theorem branches {Z : Type} [Fintype Z] (F : Z → Mat (Bits l)) (U : Mat (Bits l))
    (hi : Uᴴ * U = 1) (q : ∀ ρ, ∑ z, act (F z) ρ = act U ρ) :
    (∀ z, ∃ b : ℂ, F z = b • U) ∧ ∃ z, F z ≠ 0 := by
  have e (i j : Bits l × Bits l) :
      ∑ z, F z i.1 i.2 * star (F z j.1 j.2) = U i.1 i.2 * star (U j.1 j.2) := by
    have a := congrArg (fun A : Mat (Bits l) => A i.1 j.1) (q (Matrix.single i.2 j.2 1))
    simpa only [Matrix.sum_apply,on_unit] using a
  constructor
  · intro z
    obtain ⟨b,hb⟩ := rank_one (fun z (i : Bits l × Bits l) => F z i.1 i.2)
      (fun i => U i.1 i.2) e z
    exact ⟨b, Matrix.ext (fun x y => hb (x,y))⟩
  · by_contra! bad
    have w := q 1
    have one := mul_eq_one_comm.mp hi
    simp [bad,act_apply,one] at w

/-- The probe hypothesis asks that the output table can be read from any
nonzero scalar representative of the target. No intermediate cut is used. -/
theorem offline (hl : 1 ≤ l) (bd : m.graph.bounded C)
    (U : (Fin d → Letter h) → Mat (Bits l)) (iso : ∀ x, (U x)ᴴ * U x = 1)
    (probeRead : Mat (Bits l) → Fin h → Fin h → V)
    (meaning : ∀ x (c : ℂ), c ≠ 0 → probeRead (c • U x) = table x)
    (all : ∀ x, Terminal m row t (U x)) :
    (Nat.factorial h)^d ≤ 2 ^ (price C * n * t) := by
  let F (k : Code n C t) := decoded m (decode row bd t k ⊗ₖ (1 : Mat Unit))
  let read (k : Code n C t) := if e : ∃ j, F k j ≠ 0 then probeRead (F k e.choose)
    else probeRead 0
  refine le_trans (capacity read ?_) (count C t (hl.trans (width m)))
  intro x
  obtain ⟨prog,hw,len,q⟩ := all x
  let I := prog.execute (quiet n) []
  obtain ⟨only,⟨⟨i,j⟩,nz⟩⟩ := branches
    (fun a : I.priv () × Ends m => decoded m (I.K () a.1) a.2) (U x) (iso x) q
  change decoded m (I.K () i) j ≠ 0 at nz
  have ne : I.K () i ≠ 0 := fun a => nz (by rw [decoded,a,Matrix.zero_mul,Matrix.mul_zero])
  obtain ⟨k,e⟩ := encoded bd prog hw len [] () i ne
  change I.K () i = _ at e
  have alive : ∃ j, F k j ≠ 0 := ⟨j,by unfold F; rwa [← e]⟩
  refine ⟨k,?_⟩
  dsimp only [read]
  rw [dite_eq_left alive]
  obtain ⟨c,w⟩ := only (i,alive.choose)
  change decoded m (I.K () i) _ = _ at w
  rw [e] at w
  change F k alive.choose = c • U x at w
  rw [w]
  exact meaning x c (fun z => alive.choose_spec (by rw [w,z,zero_smul]))

/-! ## Projective single-site equations on the true logical matrix

Every slice along a chosen wire is an eigenvector of the same scaled
Pauli observable. Zero slices pose no exception to propagation. -/

open Online

def Spin (v : V) (s : ℝ) (a b : ℂ) : Prop :=
  (v.z:ℂ) * a + (v.x - Complex.I * v.y) * b = s * a ∧
  (v.x + Complex.I * v.y) * a - v.z * b = s * b

variable {v w : V} {s : ℝ} {a b a' b' : ℂ}

theorem Spin.scale (e : Spin v s a b) (c : ℂ) : Spin v s (c*a) (c*b) := by
  constructor
  · linear_combination c * e.1
  · linear_combination c * e.2

theorem Spin.add (e : Spin v s a b) (g : Spin v s a' b') :
    Spin v s (a+a') (b+b') := by
  constructor
  · linear_combination e.1 + g.1
  · linear_combination e.2 + g.2

def hv (v : V) : V := ⟨v.z,-v.y,v.x⟩
def tv (v : V) : V := ⟨v.x-v.y,v.x+v.y,√2*v.z⟩
def xv (v : V) : V := ⟨v.x,-v.y,-v.z⟩

theorem Spin.hadamard (e : Spin v s a b) :
    Spin (hv v) s (rootHalf * (b+a)) (rootHalf * (a-b)) := by
  apply Spin.scale
  simp only [Spin,hv,Complex.ofReal_neg]
  constructor
  · linear_combination e.1 + e.2
  · linear_combination e.1 - e.2

theorem Spin.swap (e : Spin v s a b) : Spin (xv v) s b a := by
  simp only [Spin,xv,Complex.ofReal_neg]
  constructor
  · linear_combination e.2
  · linear_combination e.1

theorem phase_id :
    (√2:ℝ) * omegaPhase 3 = (1 + Complex.I : ℂ) ∧
    (1 - Complex.I) * omegaPhase 3 = (√2:ℝ) := by
  have k : omegaPhase 3 = (↑(√2:ℝ) / 2) * (1 + Complex.I) := by
    unfold omegaPhase
    rw [show (2 * π : ℝ) / 2^3 = π/4 by ring,Complex.exp_mul_I,
      ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_div_four,Real.sin_pi_div_four]
    push_cast
    ring
  have sq : (↑(√2:ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [k]
  constructor
  · linear_combination (1 + Complex.I) / 2 * sq
  · linear_combination -(↑(√2:ℝ) : ℂ) / 2 * Complex.I_sq

theorem Spin.phase (e : Spin v s a b) :
    Spin (tv v) (√2*s) a (omegaPhase 3 * b) := by
  have u : ((v.x:ℂ)-v.y) - Complex.I * (v.x+v.y) =
      (1-Complex.I) * (v.x-Complex.I*v.y) := by
    linear_combination -(v.y:ℂ) * Complex.I_sq
  have z : ((v.x:ℂ)-v.y) + Complex.I * (v.x+v.y) =
      (1+Complex.I) * (v.x+Complex.I*v.y) := by
    linear_combination -(v.y:ℂ) * Complex.I_sq
  simp only [Spin,tv,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,u,z]
  constructor
  · linear_combination (↑(√2:ℝ):ℂ) * e.1 + ((v.x:ℂ)-Complex.I*v.y)*b * phase_id.2
  · rw [← phase_id.1]
    linear_combination (↑(√2:ℝ):ℂ)*omegaPhase 3 * e.2

theorem Spin.unique (e : Spin v s a b) (g : Spin w s a b) (nz : a ≠ 0 ∨ b ≠ 0) : v = w := by
  let x := v.x - w.x
  let y := v.y - w.y
  let z := v.z - w.z
  have h : (z:ℂ)*a + (x-Complex.I*y)*b = 0 := by
    dsimp [x,y,z]; push_cast; linear_combination e.1 - g.1
  have k : ((x:ℂ)+Complex.I*y)*a - z*b = 0 := by
    dsimp [x,y,z]; push_cast; linear_combination e.2 - g.2
  have q : (x:ℂ)^2 + (y:ℂ)^2 + (z:ℂ)^2 = 0 := by
    rcases nz with na | nb
    · apply (mul_eq_zero.mp (show ((x:ℂ)^2 + (y:ℂ)^2 + (z:ℂ)^2) * a = 0 from ?_)).resolve_right na
      linear_combination (z:ℂ)*h + ((x:ℂ)-Complex.I*y)*k + (y:ℂ)^2*a*Complex.I_sq
    · apply (mul_eq_zero.mp (show ((x:ℂ)^2 + (y:ℂ)^2 + (z:ℂ)^2) * b = 0 from ?_)).resolve_right nb
      linear_combination ((x:ℂ)+Complex.I*y)*h - (z:ℂ)*k + (y:ℂ)^2*b*Complex.I_sq
  have zr : x^2 + y^2 + z^2 = 0 := by exact_mod_cast q
  have xy := (add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg z)).mp zr
  have hxy := (add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)).mp xy.1
  exact V.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hxy.1))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp hxy.2)) (sub_eq_zero.mp (sq_eq_zero_iff.mp xy.2))

variable {x y : Bits l} {U W : Mat (Bits l)} {j k : Fin l}

abbrev toggle (j : Fin l) : Bits l := Pi.single j 1

def Along (x : Bits l) (j : Fin l) (v : V) (s : ℝ) (U : Mat (Bits l)) : Prop :=
  ∀ y : Bits l, y j = 0 → Spin v s (U y x) (U (y + toggle j) x)

theorem Along.scale (q : Along x j v s U) (c : ℂ) : Along x j v s (c • U) :=
  fun y e => (q y e).scale c

theorem Along.start (zero : x j = 0) : Along x j (state []) 1 1 := by
  intro y e
  have ne : y + toggle j ≠ x := by
    intro eq
    have h := congrFun eq j
    simp [toggle,e,zero] at h
  simp [Spin,state,Matrix.one_apply,ne]

theorem Along.unique (f : Along x j v s U) (g : Along x j w s U)
    (nz : ∃ y, U y x ≠ 0) : v = w := by
  obtain ⟨y,h⟩ := nz
  have bit : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases bit (y j) with e | e
  · exact Spin.unique (f y e) (g y e) (.inl h)
  have z : (y + toggle j) j = 0 := by simp [toggle,e,show (1:Bit)+1=0 by decide]
  exact Spin.unique (f _ z) (g _ z) (.inr (by rwa [add_assoc,twiceWord,add_zero]))

theorem had_apply (j : Fin l) (U : Mat (Bits l)) (y x : Bits l) :
    (hadK j * U) y x = rootHalf * (U (y + toggle j) x + sgn (y j) * U y x) := by
  rw [hadK,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
    pauli_apply,pauli_apply]
  simp [toggle,pair_comm (Pi.single j 1),pair_single]

theorem Along.hereH (f : Along x j v s U) : Along x j (hv v) s (hadK j * U) := by
  intro y e
  rw [had_apply,had_apply,add_assoc,twiceWord,add_zero,e,sgn_zero,one_mul]
  have h : sgn ((y+toggle j) j) = -1 := by simp [toggle,sgn,e]
  rw [h,neg_one_mul,← sub_eq_add_neg]
  exact (f y e).hadamard

theorem Along.hereT (f : Along x j v s U) : Along x j (tv v) (√2*s) (rotK 3 j * U) := by
  intro y e
  simp only [rotK,diagonal_mul,e,ite_true,one_mul]
  have h : (y+toggle j) j ≠ 0 := by simp [toggle,e]
  rw [ite_eq_right h]
  exact (f y e).phase

theorem Along.otherH (f : Along x j v s U) (ne : j ≠ k) :
    Along x j v s (hadK k * U) := by
  intro y e
  have z : (y+toggle k) j = 0 := by simp [toggle,e,ne]
  have u := ((f _ z).add ((f y e).scale (sgn (y k)))).scale rootHalf
  rw [had_apply,had_apply,add_right_comm y (toggle j)]
  rw [show (y+toggle j) k = y k by simp [toggle,ne.symm]]
  exact u

theorem Along.otherT (f : Along x j v s U) (ne : j ≠ k) :
    Along x j v s (rotK 3 k * U) := by
  intro y e
  rw [rotK,diagonal_mul,diagonal_mul,show (y+toggle j) k = y k by simp [toggle,ne.symm]]
  exact (f y e).scale _

variable {room : 2*h ≤ l}
/-- A computational-basis input to the control bank stays fixed on the
entire probed column. This does not restrict other input columns. -/
def Kept (room : 2*h ≤ l) (x : Bits l) (U : Mat (Bits l)) : Prop :=
  ∀ (y : Bits l) (i : Fin h), y (Matching.left room i) ≠ x (Matching.left room i) → U y x = 0

theorem Kept.start (room : 2*h ≤ l) (x : Bits l) : Kept room x 1 := by
  intro y i ne
  exact Matrix.one_apply_ne (fun eq => ne (congrFun eq _))

theorem Kept.had (f : Kept room x U) (k : Fin h) :
    Kept room x (hadK (Matching.right room k) * U) := by
  intro y i ne
  rw [had_apply,f _ i (by simpa [toggle,Matching.away] using ne),f y i ne]
  simp

theorem Kept.phase (f : Kept room x U) (k : Fin h) :
    Kept room x (rotK 3 (Matching.right room k) * U) := by
  intro y i ne
  rw [rotK,diagonal_mul,f y i ne,mul_zero]

def cross (room : 2*h ≤ l) (σ : Letter h) (k : Fin h) : Gate (Fin l) :=
  .cx (Matching.left room (σ k)) (Matching.right room k) (Matching.away room _ _)

theorem cross_apply (f : Kept room x U) (σ : Letter h) (k : Fin h) (y : Bits l) :
    ((cross room σ k).op * U) y x =
      U (y + Pi.single (Matching.right room k) (x (Matching.left room (σ k)))) x := by
  let i := Matching.left room (σ k)
  let j := Matching.right room k
  let F := controller j fun y => y i
  have ne : i ≠ j := Matching.away room _ _
  have inv (z : Bits l) : F (F z) = z := by
    simp [F,controller,ne,add_assoc,twiceWord]
  have val : (wire F * U) y x = U (F y) x := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (F y)]
    · simp [wire,inv]
    · intro z _ hz
      have w : y ≠ F z := fun e => hz (by rw [e,inv])
      simp [wire,w]
    simp
  change (wire F * U) y x = U (y + Pi.single j (x i)) x
  rw [val]
  by_cases e : y i = x i
  · simp [F,controller,e]
  have kill (t : Bit) : U (y + Pi.single j t) x = 0 := by
    apply f _ (σ k)
    change (y + Pi.single j t : Bits l) i ≠ x i
    simpa [ne] using e
  change U (y + Pi.single j (y i)) x = _
  rw [kill,kill]

theorem Kept.crossed (f : Kept room x U) (σ : Letter h) (k : Fin h) :
    Kept room x ((cross room σ k).op * U) := by
  intro y i ne
  rw [cross_apply f]
  exact f _ i (by simpa [Matching.away] using ne)

theorem Along.otherX {j' : Fin h} (f : Along x (Matching.right room j') v s U)
    (g : Kept room x U) (σ : Letter h) (k : Fin h) (ne : j' ≠ k) :
    Along x (Matching.right room j') v s ((cross room σ k).op * U) := by
  intro y e
  rw [cross_apply g,cross_apply g,add_right_comm y (toggle _)]
  apply f
  simp [e,(Matching.right_inj room).ne ne]

def mark (room : 2*h ≤ l) (i : Fin h) : Bits l := Pi.single (Matching.left room i) 1

theorem Along.hereX {i j : Fin h} (f : Along (mark room i) (Matching.right room j) v s U)
    (g : Kept room (mark room i) U) (σ : Letter h) :
    Along (mark room i) (Matching.right room j) (if σ j = i then xv v else v) s
      ((cross room σ j).op * U) := by
  intro y e
  rw [cross_apply g,cross_apply g]
  by_cases hi : σ j = i
  · rw [ite_eq_left hi,hi,show mark room i (Matching.left room i) = 1 by simp [mark]]
    unfold toggle
    rw [add_assoc,twiceWord,add_zero]
    exact (f y e).swap
  · rw [ite_eq_right hi,show mark room i (Matching.left room (σ j)) = 0 by
          simp [mark,(Matching.left_inj room).ne hi]]
    simp only [Pi.single_zero,add_zero]
    exact f y e

/-- Parallel gates with one target per label. The two continuations in
the hypothesis distinguish the chosen coordinate from all others. -/
theorem sweep (g : Fin h → Gate (Fin l)) (j : Fin h) (x : Bits l)
    (v w : V) (s r : ℝ) (is : List (Fin h)) (nd : is.Nodup)
    (stable : ∀ {U}, Kept room x U → ∀ k, Kept room x ((g k).op * U))
    (here : ∀ {U}, Kept room x U → Along x (Matching.right room j) v s U →
      Along x (Matching.right room j) w r ((g j).op * U))
    (other : ∀ {U v s}, Kept room x U → Along x (Matching.right room j) v s U →
      ∀ k, j ≠ k → Along x (Matching.right room j) v s ((g k).op * U))
    (f : Kept room x U) (a : Along x (Matching.right room j) v s U) :
    Kept room x (gatesOp (is.map g) * U) ∧
    Along x (Matching.right room j) (if j ∈ is then w else v) (if j ∈ is then r else s)
      (gatesOp (is.map g) * U) := by
  have rest (js : List (Fin h)) (e : j ∉ js) {U} (b : Kept room x U)
      (u : Along x (Matching.right room j) w r U) :
      Kept room x (gatesOp (js.map g) * U) ∧
      Along x (Matching.right room j) w r (gatesOp (js.map g) * U) := by
    induction js generalizing U with
    | nil => simpa only [List.map_nil,gatesOp,Matrix.one_mul] using And.intro b u
    | cons k js ih =>
      rw [List.map_cons,gatesOp,Matrix.mul_assoc]
      simp only [List.mem_cons,not_or] at e
      exact ih e.2 (stable b k) (other b u k e.1)
  induction is generalizing U with
  | nil => simpa [gatesOp] using And.intro f a
  | cons k is ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,gatesOp,Matrix.mul_assoc]
    by_cases e : j = k
    · subst k
      simpa only [List.mem_cons,true_or,ite_true,eq_self] using rest is absent (stable f j) (here f a)
    · simpa [e] using ih nd (stable f k) (other f a k e)

def hgate (room : 2*h ≤ l) (k : Fin h) : Gate (Fin l) := .had (Matching.right room k)
def tgate (room : 2*h ≤ l) (k : Fin h) : Gate (Fin l) := .rot 3 (Matching.right room k)

def hs (room : 2*h ≤ l) : Request l where
  ops := (List.finRange h).map (hgate room)
  disjoint := by
    apply List.pairwise_map.mpr
    refine (List.nodup_finRange h).imp ?_
    intro i j ne
    simp [hgate,Gate.onSites,(Matching.right_inj room).ne ne]

def ts (room : 2*h ≤ l) : Request l where
  ops := (List.finRange h).map (tgate room)
  disjoint := by
    apply List.pairwise_map.mpr
    refine (List.nodup_finRange h).imp ?_
    intro i j ne
    simp [tgate,Gate.onSites,(Matching.right_inj room).ne ne]

def cs (room : 2*h ≤ l) (σ : Letter h) : Request l where
  ops := (List.finRange h).map (cross room σ)
  disjoint := by
    apply List.pairwise_map.mpr
    refine (List.nodup_finRange h).imp ?_
    intro i j ne
    have a := (Matching.left_inj room).ne (σ.injective.ne ne)
    have b := (Matching.right_inj room).ne ne
    simp [cross,Gate.onSites,a.symm,b.symm,Matching.away,(Matching.away room (σ i) j).symm]

theorem hs_ok (room : 2*h ≤ l) : (hs room).layer.logical .cliffordT := by
  intro g hg
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
  trivial

variable {i j' : Fin h}

theorem ts_ok (room : 2*h ≤ l) : (ts room).layer.logical .cliffordT := by
  intro g hg
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
  exact Or.inl rfl

theorem cs_ok (room : 2*h ≤ l) (σ : Letter h) : (cs room σ).layer.logical .cliffordT := by
  intro g hg
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
  trivial

theorem parallelH (f : Kept room x U) (a : Along x (Matching.right room j') v s U) :
    let W := gatesOp (hs room).ops * U
    Kept room x W ∧ Along x (Matching.right room j') (hv v) s W := by
  have e := sweep (hgate room) j' x v (hv v) s s (List.finRange h) (List.nodup_finRange h)
    (fun b k => b.had k) (fun _ p => p.hereH)
    (fun _ p _ ne => p.otherH ((Matching.right_inj room).ne ne)) f a
  simpa [hs] using e

theorem parallelT (f : Kept room x U) (a : Along x (Matching.right room j') v s U) :
    let W := gatesOp (ts room).ops * U
    Kept room x W ∧ Along x (Matching.right room j') (tv v) (√2*s) W := by
  have e := sweep (tgate room) j' x v (tv v) s (√2*s) (List.finRange h) (List.nodup_finRange h)
    (fun b k => b.phase k) (fun _ p => p.hereT)
    (fun _ p _ ne => p.otherT ((Matching.right_inj room).ne ne)) f a
  simpa [ts] using e

theorem parallelX (σ : Letter h) (f : Kept room (mark room i) U)
    (a : Along (mark room i) (Matching.right room j') v s U) :
    let W := gatesOp (cs room σ).ops * U
    Kept room (mark room i) W ∧
      Along (mark room i) (Matching.right room j') (if σ j' = i then xv v else v) s W := by
  have e := sweep (cross room σ) j' (mark room i) v (if σ j' = i then xv v else v) s s
    (List.finRange h) (List.nodup_finRange h) (fun b k => b.crossed σ k)
    (fun b p => p.hereX b σ) (fun b p k ne => p.otherX b σ k ne) f a
  simpa [cs] using e

/-- Lists of letters are in reverse chronological order. The actual
sequence of requests here is in chronological order. -/
def rounds (room : 2*h ≤ l) : List (Letter h) → List (Request l)
  | [] => []
  | σ::w => rounds room w ++ [hs room,ts room,cs room σ]

theorem rounds_ok (room : 2*h ≤ l) (w : List (Letter h)) :
    Good .cliffordT (rounds room w) ∧ (rounds room w).length = 3*w.length := by
  induction w with
  | nil => exact ⟨by simp [Good,rounds],rfl⟩
  | cons σ w ih =>
    constructor
    · intro u e
      rw [rounds,List.mem_append] at e
      rcases e with k | k
      · exact ih.1 u k
      simp at k
      rcases k with rfl | rfl | rfl
      · exact hs_ok _
      · exact ts_ok _
      · exact cs_ok _ _
    · simp [rounds,ih.2,Nat.mul_add]

theorem propagate (room : 2*h ≤ l) (w : List (Letter h)) (j i : Fin h) :
    let U := target (rounds room w)
    Kept room (mark room i) U ∧
      Along (mark room i) (Matching.right room j) (probe w j i) (√2 ^ w.length) U := by
  induction w with
  | nil =>
    simp only [rounds,target,probe,List.map_nil,List.length_nil,pow_zero]
    exact ⟨Kept.start _ _,Along.start (by simp [mark,(Matching.away room i j).symm])⟩
  | cons σ w ih =>
    obtain ⟨f,a⟩ := ih
    obtain ⟨f',a'⟩ := parallelH f a
    obtain ⟨f'',a''⟩ := parallelT f' a'
    have g := parallelX σ f'' a''
    have ev : probe (σ::w) j i =
        (if σ j = i then xv (tv (hv (probe w j i))) else tv (hv (probe w j i))) := by
      by_cases b : σ j = i <;> simp [probe,state,step,flip,b,xv,tv,hv,sub_eq_add_neg]
    simp only [rounds,target_append,target,Matrix.one_mul,Matrix.mul_assoc,ev,List.length_cons,
      pow_succ' (√2:ℝ)]
    exact g

theorem column (us : List (Request l)) (x : Bits l) {c : ℂ} (ne : c ≠ 0) :
    ∃ y, (c • target us) y x ≠ 0 := by
  by_contra! all
  have z (y : Bits l) : target us y x = 0 :=
    (mul_eq_zero.mp (show c * target us y x = 0 from all y)).resolve_left ne
  have iso := mul_eq_one_comm.mp (target_iso us)
  have k := congrArg (fun M : Mat (Bits l) => M x x) iso
  simp [Matrix.mul_apply,z] at k

/-- Read the uniquely determined scaled vector when there is one.
Arbitrary default values on irrelevant matrices cost no information. -/
def readout (room : 2*h ≤ l) (d : ℕ) (U : Mat (Bits l)) (j i : Fin h) : V :=
  if e : ∃ v, Along (mark room i) (Matching.right room j) v (√2 ^ d) U then
    e.choose else state []

theorem readout_eq {d : ℕ} {j i : Fin h}
    (a : Along (mark room i) (Matching.right room j) v (√2 ^ d) U)
    (ne : ∃ y, U y (mark room i) ≠ 0) : readout room d U j i = v := by
  have e : ∃ w, Along (mark room i) (Matching.right room j) w (√2 ^ d) U := ⟨v,a⟩
  rw [readout,dite_eq_left e]
  exact Along.unique e.choose_spec a ne

/-- The concrete gate interpretation discharges the probe hypothesis
for every matrix proportional to the true circuit by a nonzero scalar. -/
theorem realization (room : 2*h ≤ l) (xs : Fin d → Letter h) (c : ℂ) (ne : c ≠ 0) :
    readout room d (c • target (rounds room (List.ofFn xs))) = table xs := by
  funext j i
  have a := (propagate room (List.ofFn xs) j i).2.scale c
  rw [List.length_ofFn] at a
  exact readout_eq a (column _ _ ne)

theorem separated (room : 2*h ≤ l) {xs ys : Fin d → Letter h} {c b : ℂ}
    (ec : c ≠ 0) (eb : b ≠ 0)
    (e : c • target (rounds room (List.ofFn xs)) = b • target (rounds room (List.ofFn ys))) :
    xs = ys := by
  apply distinct_tables
  rw [← realization room xs c ec,← realization room ys b eb,e]

/-- Only the full program at the terminal channel is tested. Neither the
controller nor any internal cut is constrained across logical lists. -/
def Covers (m : Installation l n) (D t : ℕ) :=
  ∀ us : List (Request l), Good .cliffordT us → us.length = D →
    Terminal m .cliffordT t (target us)

theorem packed (hl : 1 ≤ l) (bd : m.graph.bounded C) (room : 2*h ≤ l)
    (all : ∀ xs : Fin d → Letter h,
      Terminal m .cliffordT t (target (rounds room (List.ofFn xs)))) :
    (Nat.factorial h)^d ≤ 2 ^ (price C * n * t) :=
  offline hl bd _ (fun _ => mul_eq_one_comm.mp (target_iso _)) (readout room d)
    (realization room) all

def idle (l : ℕ) : Request l := ⟨[],List.Pairwise.nil⟩

theorem pad {D : ℕ} (all : Covers m D t) {us : List (Request l)}
    (ok : Good .cliffordT us) (le : us.length ≤ D) :
    Terminal m .cliffordT t (target us) := by
  have f (k : ℕ) : Good .cliffordT (List.replicate k (idle l)) ∧
      target (List.replicate k (idle l)) = 1 := by
    induction k with
    | zero => exact ⟨by simp [Good,List.replicate],rfl⟩
    | succ k ih =>
      rw [List.replicate_succ]
      constructor
      · intro u e
        rcases List.mem_cons.mp e with rfl | e
        · exact fun _ hw => by cases hw
        · exact ih.1 u e
      · rw [target,ih.2,Matrix.one_mul]; rfl
  obtain ⟨a,b⟩ := f (D-us.length)
  have g := all (us ++ List.replicate (D-us.length) (idle l))
    (fun u hu => (List.mem_append.mp hu).elim (ok u) (a u)) (by simp; omega)
  rwa [target_append,b,Matrix.one_mul] at g

theorem factorial_power (hl : 1 ≤ l) (bd : m.graph.bounded C) (room : 2*h ≤ l)
    {D : ℕ} (all : Covers m D t) :
    (Nat.factorial h)^(D/3) ≤ 2 ^ (price C * n * t) := by
  apply packed hl bd room
  intro xs
  obtain ⟨ok,len⟩ := rounds_ok room (List.ofFn xs)
  apply pad all ok
  rw [len,List.length_ofFn]
  omega

/-- For a short horizon use one plain matching with idle padding. -/
theorem single (hl : 1 ≤ l) (bd : m.graph.bounded C) (room : 2*h ≤ l)
    {D : ℕ} (pos : 1 ≤ D) (all : Covers m D t) :
    Nat.factorial h ≤ 2 ^ (price C * n * t) := by
  have witness (σ : Letter h) : ∃ k : Code n C t,
      Explains m bd .cliffordT k (Matching.permute room σ (List.finRange h)) := by
    have ok : Good .cliffordT [Matching.ask room σ] := by
      intro u e
      rw [List.mem_singleton.mp e]
      exact Matching.legal _ _ _
    have p := pad all ok pos
    have rep : gatesOp (Matching.ask room σ).ops =
        wire (Matching.permute room σ (List.finRange h)) := Matching.represents _ _ _
    rw [target,target,Matrix.one_mul,rep] at p
    obtain ⟨prog,hw,len,q⟩ := p
    let I := prog.execute (quiet n) []
    obtain ⟨only,⟨⟨i,j⟩,nz⟩⟩ := pure_branch
      (fun a : I.priv () × Ends m => decoded m (I.K () a.1) a.2) _ q
    change decoded m (I.K () i) j ≠ 0 at nz
    have ne : I.K () i ≠ 0 := fun a => nz (by rw [decoded,a,Matrix.zero_mul,Matrix.mul_zero])
    obtain ⟨k,e⟩ := encoded bd prog hw len [] () i ne
    change I.K () i = _ at e
    refine ⟨k,?_⟩
    unfold Explains
    rw [← e]
    exact ⟨fun a => only (i,a),j,nz⟩
  have inj : Function.Injective (fun σ => (witness σ).choose) := by
    intro α β e
    change (witness α).choose = (witness β).choose at e
    have a := (witness α).choose_spec
    rw [e] at a
    exact Matching.separates room (Converse.unique a (witness β).choose_spec)
  simpa only [Letter,Fintype.card_perm,Fintype.card_fin] using
    (Fintype.card_le_of_injective _ inj).trans (count C t (hl.trans (width m)))

theorem terminal_count (hl : 1 ≤ l) (bd : m.graph.bounded C) (room : 2*h ≤ l)
    {D : ℕ} (pos : 1 ≤ D) (all : Covers m D t) :
    (Nat.factorial h)^(max 1 (D/3)) ≤ 2 ^ (price C * n * t) := by
  by_cases e : 1 ≤ D/3
  · rw [max_eq_right e]
    exact factorial_power hl bd room all
  rw [max_eq_left (by omega : D/3 ≤ 1),pow_one]
  exact single hl bd room pos all

/-- The terminal-only converse, uniform over every positive depth with
no promise about intermediate states, already without physical faults. -/
theorem all_depths (hl : 32 ≤ l) (bd : m.graph.bounded C)
    {D : ℕ} (pos : 1 ≤ D) (all : Covers m D t) :
    D * (l * digits l) ≤ 50 * price C * n * t := by
  let r := max 1 (D/3)
  have cap := terminal_count (by omega : 1 ≤ l) bd (by omega : 2*(l/2) ≤ l) pos all
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2 ^ (((Nat.log 2 l - 2) * (l/4)) * r) ≤ 2 ^ (price C * n * t) by
      rw [pow_mul]; exact (Nat.pow_le_pow_left (growth hl) r).trans cap)
  have w : 5 ≤ Nat.log 2 l :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : l ≠ 0)).mpr hl
  calc
    _ ≤ (5*r) * ((5*(l/4)) * (2*(Nat.log 2 l-2))) :=
      Nat.mul_le_mul (by unfold r; omega) (Nat.mul_le_mul (by omega) (by unfold digits; omega))
    _ = 50 * (((Nat.log 2 l-2)*(l/4)) * r) := by ring
    _ ≤ 50 * (price C * n * t) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

/-- A target admits a short, live path in some exact terminal program.
The other paths may have arbitrary length. -/
def Short (m : Installation l n) (t : ℕ) (U : Mat (Bits l)) : Prop :=
  ∃ prog : Program (Fin n) Unit, prog.Every (Layer.physical .cliffordT m.graph) ∧
    (let I := prog.execute (quiet n) []
     ∀ ρ, (∑ a : I.priv () × Ends m, act (decoded m (I.K () a.1) a.2) ρ) = act U ρ) ∧
    ∃ B p, Walk prog (pre m) () B p ∧ B ≠ 0 ∧ p ≤ t

/-- The count also bounds exceptional words with even one fast live
path. The physical program may be redesigned for each entire word. -/
theorem rare_short (hl : 1 ≤ l) (bd : m.graph.bounded C) (room : 2*h ≤ l) (d t : ℕ) :
    (Finset.univ.filter fun xs : Fin d → Letter h =>
      Short m t (target (rounds room (List.ofFn xs)))).card ≤ 2 ^ (price C * n * t) := by
  let S := Finset.univ.filter fun xs : Fin d → Letter h =>
    Short m t (target (rounds room (List.ofFn xs)))
  let F (k : Code n C t) :=
    (decode .cliffordT bd t k ⊗ₖ (1 : Mat Unit)) * pre m
  have encode (xs : S) : ∃ k : Code n C t, F k ≠ 0 ∧
      ∀ j, ∃ c : ℂ, post m j * F k = c • target (rounds room (List.ofFn xs.val)) := by
    obtain ⟨prog,hw,q,B,p,path,nz,cost⟩ := (Finset.mem_filter.mp xs.property).2
    obtain ⟨k,e⟩ := path.encode bd hw cost
    change B = F k at e
    refine ⟨k,e ▸ nz,?_⟩
    obtain ⟨i,op⟩ := path.operator []
    let I := prog.execute (quiet n) []
    have iso := mul_eq_one_comm.mp (target_iso (rounds room (List.ofFn xs.val)))
    have a := (branches (fun ij : I.priv () × Ends m => decoded m (I.K () ij.1) ij.2) _ iso q).1
    intro j
    rw [← e,op]
    exact a (i,j)
  have inj : Function.Injective (fun x => (encode x).choose) := by
    intro x y e
    change (encode x).choose = (encode y).choose at e
    have a := (encode x).choose_spec
    rw [e] at a
    obtain ⟨j,nz⟩ := post_live m a.1
    obtain ⟨c,hc⟩ := a.2 j
    obtain ⟨b,hb⟩ := (encode y).choose_spec.2 j
    exact Subtype.ext (separated room (fun z => nz (by rw [hc,z,zero_smul]))
      (fun z => nz (by rw [hb,z,zero_smul])) (hc.symm.trans hb))
  have cap := (Fintype.card_le_of_injective _ inj).trans (count _ _ (hl.trans (width m)))
  simpa only [Fintype.card_coe] using cap

/-- Constant leaf relabelling does not change the total family of path
operators observed at the unique accepting leaf. -/
theorem finish {Z : Type} (prog : Program (Fin n) Z) (past : Past (Fin n))
    (F : Mat (Bits n × Unit) → Mat (Bits l)) :
    let A := (prog.bind fun _ => .done ()).execute (quiet n) past
    let B := (prog.bind fun _ => .done true).execute (quiet n) past
    (∑ i : A.priv (), F (A.K () i)) = ∑ i : B.priv true, F (B.K true i) := by
  induction prog generalizing past F with
  | done z =>
    have leaf {Y : Type} [Fintype Y] (y : Y) :
        let I := Instrument.pure (Bits n × Unit) y
        (∑ i : I.priv y, F (I.K y i)) = F 1 := by
      dsimp only
      let a : (Instrument.pure (Bits n × Unit) y).priv y := ()
      rw [Finset.sum_eq_single a]
      · simp [Instrument.pure]
      · intro i _ h
        exact (h (@Subsingleton.elim Unit _ i ())).elim
      simp
    exact (leaf ()).trans (leaf true).symm
  | ask u next ih =>
    let J := u.actual (quiet n past u)
    let A := fun w => ((next w).bind fun _ => .done ()).execute (quiet n) (⟨u,w⟩::past)
    let B := fun w => ((next w).bind fun _ => .done true).execute (quiet n) (⟨u,w⟩::past)
    change (∑ a : Σ w, J.priv w × (A w).priv (), F ((A a.1).K () a.2.2 * J.K a.1 a.2.1)) =
      ∑ a : Σ w, J.priv w × (B w).priv true, F ((B a.1).K true a.2.2 * J.K a.1 a.2.1)
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
    exact ih w (⟨u,w⟩::past) (fun K => F (K * (u.actual (quiet n past u)).K w i))

theorem covers_of_simulates {r : ℕ} (sim : m.Simulates .cliffordT C r) (D : ℕ) :
    Covers m D (C * (1+D) * r) := by
  intro us ok len
  have leg : (circuit us).Every (Layer.logical .cliffordT) := by
    clear len
    induction us with
    | nil => trivial
    | cons u us ih =>
      exact ⟨ok u (by simp),fun _ => ih (fun v e => ok v (List.mem_cons_of_mem _ e))⟩
  obtain ⟨legal,bound,_⟩ := sim.2 _ leg
  rw [depth_eq,len] at bound
  refine ⟨_,legal,bound,?_⟩
  dsimp only
  intro ρ
  have out := marginal us m (of_simulates sim us ok).2 ρ
  dsimp only at out
  rw [← comp_eq,Fintype.sum_prod_type]
  rw [← cut_eq,Fintype.sum_prod_type] at out
  exact (finish (play m.strategy m.strategy.start us) []
    (fun K => ∑ j : Ends m, act (decoded m K j) ρ)).trans out

/-- The actual installation supplies the terminal guarantee at every
depth. The lower bound allows even an independent offline redesign of
the physical program for each full logical list on the same hardware. -/
theorem installed :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ l r : ℕ, 1 ≤ l → 1 ≤ r →
      ∃ n, 1 ≤ n ∧ l*r ≤ C*n ∧ n ≤ C*l*r ∧
        ∃ m : Installation l n, m.Simulates .cliffordT C (stages l r) ∧
          Joint.Extra m .cliffordT C ∧
          ∀ D : ℕ, Covers m D (C * (1+D) * stages l r) ∧
            (32 ≤ l → 1 ≤ D → ∀ t, Covers m D t →
              D * (l * digits l) ≤ 50 * price C * n * t) := by
  obtain ⟨C,pos,all⟩ := optimal_parallel
  refine ⟨C,pos,fun l r hl hr => ?_⟩
  obtain ⟨n,hn,low,high,m,sim,joint,_⟩ := all l r hl hr
  exact ⟨n,hn,low,high,m,sim,joint,fun D => ⟨covers_of_simulates sim D,
    fun hl hd _ h => all_depths hl sim.1 hd h⟩⟩

end FTQC.Flagship.Converse.Offline
end
end
