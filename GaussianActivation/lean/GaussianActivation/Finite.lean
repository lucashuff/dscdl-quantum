module

public import GaussianActivation.Foundation

@[expose] public section
noncomputable section
namespace GaussianActivation
open Variance Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker


/- Finite local experiments. All spaces are product bases over ℂ. -/
abbrev Ket (A : Type) [Fintype A] := EuclideanSpace ℂ A
abbrev Mat (A : Type) := Matrix A A ℂ

section
variable {A B : Type} [Fintype A] [Fintype B]

theorem ip_eq (u v : Ket A) :
    ⟪u,v⟫_ℂ = star u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Tensor in a product basis, with the left factor first. -/
def pairKet (u : Ket A) (v : Ket B) : Ket (A × B) :=
  WithLp.toLp 2 (fun i => u i.1 * v i.2)

theorem pair_inner (x u : Ket A) (y v : Ket B) :
    ⟪pairKet x y, pairKet u v⟫_ℂ = ⟪x,u⟫_ℂ * ⟪y,v⟫_ℂ := by
  simp only [ip_eq, dotProduct, pairKet, Pi.star_apply,
    star_mul, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma ip_square {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    ⟪x,x⟫_ℂ = ((‖x‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K x

theorem pair_norm (u : Ket A) (v : Ket B) :
    ‖pairKet u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  apply Complex.ofReal_injective
  rw [mul_pow, Complex.ofReal_mul, ← ip_square, ← ip_square, ← ip_square, pair_inner]

lemma norm_sq_ip (u : Ket A) : ‖u‖^2 = (⟪u,u⟫_ℂ).re := by
  rw [ip_square, Complex.ofReal_re]

lemma pair_unit {u : Ket A} {v : Ket B} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖pairKet u v‖ = 1 := by rw [pair_norm,hu,hv,one_mul]

lemma ip_one {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : H} (hu : ‖u‖ = 1) : ⟪u,u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,hu]; norm_num

lemma ip_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : H} (hu : ⟪u,u⟫_ℂ = 1) : ‖u‖ = 1 := by
  rw [ip_square,Complex.ofReal_eq_one] at hu
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hu)

lemma ip_flip {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u v : H} (h : ⟪u,v⟫_ℂ = 0) : ⟪v,u⟫_ℂ = 0 := by
  rw [← inner_conj_symm,h,map_zero]

lemma kron_sum {X Y Z W I J : Type} [Fintype I] [Fintype J]
    (U : I → Matrix X Y ℂ) (V : J → Matrix Z W ℂ) :
    (∑ i : I × J, (U i.1) ⊗ₖ (V i.2)) = (∑ i, U i) ⊗ₖ (∑ j, V j) := by
  ext ⟨x,z⟩ ⟨y,w⟩
  simp only [Matrix.sum_apply,kronecker_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

end

/-- A finite trace-preserving Kraus family. -/
structure Device where
  A : Type
  B : Type
  I : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [fi : Fintype I]
  [da : DecidableEq A]
  [db : DecidableEq B]
  [di : DecidableEq I]
  [na : Nonempty A]
  K : I → Matrix B A ℂ
  tp : ∑ i, (K i)ᴴ * K i = 1
attribute [instance] Device.fa Device.fb Device.fi Device.da Device.db Device.di Device.na

namespace Device

abbrev In (D : Device) := Ket D.A
abbrev Out (D : Device) := Ket (D.B × D.I)
abbrev Obs (D : Device) := Mat D.B

abbrev prod (D E : Device) : Device where
  A := D.A × E.A
  B := D.B × E.B
  I := D.I × E.I
  K i := D.K i.1 ⊗ₖ E.K i.2
  tp := by
    simp only [conjTranspose_kronecker, ← mul_kronecker_mul]
    rw [kron_sum (fun i => (D.K i)ᴴ * D.K i) (fun j => (E.K j)ᴴ * E.K j),
      D.tp, E.tp, one_kronecker_one]

abbrev power (D : Device) (n : ℕ) : Device where
  A := Fin n → D.A
  B := Fin n → D.B
  I := Fin n → D.I
  K := Tensor.family (Fin n) D.K
  tp := Tensor.trace_preserving D.tp

/-- Apply a receiver matrix on the left of the Stinespring coefficients. -/
def ev (D : Device) (T : D.Obs) (u : D.In) : D.Out :=
  Receiver.ket (T * Coefficients.output D.K u.ofLp)

lemma ev_apply (D : Device) (T : D.Obs) (u : D.In) (b : D.B) (i : D.I) :
    D.ev T u (b,i) = (T *ᵥ (D.K i *ᵥ u.ofLp)) b := rfl

lemma ev_inner (D : Device) (T S : D.Obs) (u v : D.In) :
    ⟪D.ev T u,D.ev S v⟫_ℂ =
      star u.ofLp ⬝ᵥ (Channel.pull D.K (Tᴴ * S) *ᵥ v.ofLp) :=
  Coefficients.left_inner _ _ _ _ _

lemma ev_pull (D : Device) (T : D.Obs) (u v : D.In) :
    ⟪D.ev 1 u,D.ev T v⟫_ℂ =
      star u.ofLp ⬝ᵥ (Channel.pull D.K T *ᵥ v.ofLp) := by
  rw [ev_inner,conjTranspose_one,Matrix.one_mul]

@[simp] lemma ev_id (D : Device) (u v : D.In) :
    ⟪D.ev 1 u, D.ev 1 v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [ev_pull,Channel.pull_one _ D.tp,one_mulVec,ip_eq]

@[simp] lemma ev_unit (D : Device) (u : D.In) :
    ‖D.ev 1 u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_ip,ev_id,← norm_sq_ip]

lemma ev_adjoint (D : Device) (T : D.Obs) (u v : D.In) :
    ⟪D.ev Tᴴ u,D.ev 1 v⟫_ℂ = ⟪D.ev 1 u,D.ev T v⟫_ℂ := by
  rw [ev_inner, conjTranspose_conjTranspose, Matrix.mul_one, ev_pull]

lemma ev_star (D : Device) (T : D.Obs) (u v : D.In) :
    ⟪D.ev 1 u,D.ev Tᴴ v⟫_ℂ = conj ⟪D.ev 1 v,D.ev T u⟫_ℂ := by
  rw [← ev_adjoint,conjTranspose_conjTranspose,inner_conj_symm]

lemma ev_add (D : Device) (T S : D.Obs) (u : D.In) :
    D.ev (T+S) u = D.ev T u + D.ev S u := by
  unfold ev
  rw [Matrix.add_mul]
  rfl

lemma ev_sub (D : Device) (T S : D.Obs) (u : D.In) :
    D.ev (T-S) u = D.ev T u - D.ev S u := by
  unfold ev
  rw [Matrix.sub_mul]
  rfl

lemma ev_smul (D : Device) (c : ℂ) (T : D.Obs) (u : D.In) :
    D.ev (c • T) u = c • D.ev T u := by
  unfold ev
  rw [Matrix.smul_mul]
  rfl

lemma ev_sum (D : Device) {ι : Type} [Fintype ι] (T : ι → D.Obs) (u : D.In) :
    D.ev (∑ i, T i) u = ∑ i, D.ev (T i) u := by
  have h : ∀ s : Finset ι, D.ev (∑ i ∈ s, T i) u = ∑ i ∈ s, D.ev (T i) u := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ev,Receiver.ket]; rfl
    | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,ev_add,ih]
  exact h _

lemma ev_vadd (D : Device) (T : D.Obs) (u v : D.In) :
    D.ev T (u+v) = D.ev T u + D.ev T v := by
  change Receiver.ket (T * Coefficients.output D.K (u.ofLp + v.ofLp)) = _
  rw [Coefficients.output_add,Matrix.mul_add]
  rfl

lemma ev_vsub (D : Device) (T : D.Obs) (u v : D.In) :
    D.ev T (u-v) = D.ev T u - D.ev T v := by
  apply eq_sub_iff_add_eq.mpr
  rw [← ev_vadd,sub_add_cancel]

lemma ev_vsmul (D : Device) (T : D.Obs) (c : ℂ) (u : D.In) :
    D.ev T (c • u) = c • D.ev T u := by
  ext ⟨b,i⟩
  rw [ev_apply, PiLp.smul_apply, ev_apply]
  change (T *ᵥ (D.K i *ᵥ (c • u.ofLp))) b = _
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
  rfl

/-- Reorder the two receivers together, then the two environments. -/
def mix (D E : Device) (x : D.Out) (y : E.Out) : (D.prod E).Out :=
  WithLp.toLp 2 (fun b => x (b.1.1,b.2.1) * y (b.1.2,b.2.2))

def separate (D E : Device) : ((D.prod E).B × (D.prod E).I) ≃
    ((D.B × D.I) × (E.B × E.I)) where
  toFun b := ((b.1.1,b.2.1), (b.1.2,b.2.2))
  invFun b := ((b.1.1,b.2.1), (b.1.2,b.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma mix_inner (D E : Device) (x u : D.Out) (y v : E.Out) :
    ⟪D.mix E x y,D.mix E u v⟫_ℂ = ⟪x,u⟫_ℂ * ⟪y,v⟫_ℂ := by
  rw [← pair_inner, ip_eq, ip_eq]
  exact Fintype.sum_equiv (D.separate E) _ _ (fun i => rfl)

lemma mix_norm (D E : Device) (x : D.Out) (y : E.Out) :
    ‖D.mix E x y‖ = ‖x‖ * ‖y‖ := by
  rw [← pair_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_ip, mix_inner, norm_sq_ip, pair_inner]

lemma mix_add (D E : Device) (x x' : D.Out) (y : E.Out) :
    D.mix E (x+x') y = D.mix E x y + D.mix E x' y := by
  ext i
  simp [mix,add_mul]

lemma mix_sub (D E : Device) (x x' : D.Out) (y : E.Out) :
    D.mix E (x-x') y = D.mix E x y - D.mix E x' y := by
  ext i
  simp [mix,sub_mul]

lemma mix_sub' (D E : Device) (x : D.Out) (y y' : E.Out) :
    D.mix E x (y-y') = D.mix E x y - D.mix E x y' := by
  ext i
  simp [mix,mul_sub]

lemma mix_smul (D E : Device) (c : ℂ) (x : D.Out) (y : E.Out) :
    D.mix E (c • x) y = c • D.mix E x y := by
  ext i
  simp [mix,mul_assoc]

lemma mix_smul' (D E : Device) (c : ℂ) (x : D.Out) (y : E.Out) :
    D.mix E x (c • y) = c • D.mix E x y := by
  ext i
  simp [mix,mul_left_comm]

lemma kron_vec {A B X Y : Type} [Fintype A] [Fintype B]
    (K : Matrix X A ℂ) (L : Matrix Y B ℂ) (u : A → ℂ) (v : B → ℂ) :
    (K ⊗ₖ L) *ᵥ (fun a => u a.1 * v a.2) = fun b => (K *ᵥ u) b.1 * (L *ᵥ v) b.2 := by
  funext ⟨x,y⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma ev_prod (D E : Device) (T : D.Obs) (S : E.Obs) (u : D.In) (v : E.In) :
    (D.prod E).ev (T ⊗ₖ S) (pairKet u v) = D.mix E (D.ev T u) (E.ev S v) := by
  ext ⟨⟨b,c⟩,⟨i,j⟩⟩
  change ((T ⊗ₖ S) *ᵥ ((D.K i ⊗ₖ E.K j) *ᵥ
    (fun a => u a.1 * v a.2))) (b,c) = _
  rw [kron_vec, kron_vec]
  rfl

lemma ev_prod_id (D E : Device) (u : D.In) (v : E.In) :
    (D.prod E).ev 1 (pairKet u v) = D.mix E (D.ev 1 u) (E.ev 1 v) := by
  rw [← ev_prod,one_kronecker_one]

/-- The same finite family in the one-letter product basis of r3a. -/
def first (A : Type) : (Fin 1 → A) ≃ A where
  toFun v := v 0
  invFun a _ := a
  left_inv v := by funext i; rw [Subsingleton.elim i (0 : Fin 1)]
  right_inv _ := rfl

lemma family_one (D : Device) (i : Fin 1 → D.I) :
    Tensor.family (Fin 1) D.K i = (D.K (first D.I i)).submatrix (first D.B) (first D.A) := by
  ext x y
  simp [Tensor.family,Tensor.pack,first]

lemma pull_one_copy (D : Device) (T : D.Obs) :
    Channel.pull (Tensor.family (Fin 1) D.K)
        (T.submatrix (first D.B) (first D.B)) =
      (Channel.pull D.K T).submatrix (first D.A) (first D.A) := by
  simp only [Channel.pull_apply, family_one, conjTranspose_submatrix, submatrix_mul_equiv]
  ext u v
  simp only [Matrix.sum_apply,submatrix_apply]
  exact Fintype.sum_equiv (first D.I) _ _ (fun i => rfl)

lemma deficit_one_copy (D : Device) (T : D.Obs) :
    Channel.deficit (Channel.pull (Tensor.family (Fin 1) D.K))
        (T.submatrix (first D.B) (first D.B)) =
      (Channel.deficit (Channel.pull D.K) T).submatrix (first D.A) (first D.A) := by
  simp only [Channel.deficit, Channel.symmCost, map_smul, map_add, pull_one_copy,
    conjTranspose_submatrix,submatrix_mul_equiv]
  rfl

lemma one_copy (D : Device) (h : ¬Channel.Holds (Channel.pull D.K)) :
    ¬Channel.Holds (Channel.pull (Tensor.family (Fin 1) D.K)) := by
  intro hn
  apply h
  intro T
  have hp := hn (T.submatrix (first D.B) (first D.B))
  rw [deficit_one_copy] at hp
  simpa only [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id]
    using hp.submatrix (first D.A).symm

/-- A two-vector test on the full joint space. Only w has to have unit
    norm. In particular it need not be orthogonal to u. -/
def Strict (D : Device) (u w : D.In) (T : D.Obs) : Prop :=
  ‖w‖ = 1 ∧
  ‖D.ev T u‖^2 + ‖D.ev Tᴴ u‖^2 < 2 * ‖⟪D.ev 1 w,D.ev T u⟫_ℂ‖^2

theorem strict_failure (D : Device) {u w : D.In} {T : D.Obs}
    (h : D.Strict u w T) : ¬Channel.Holds (Channel.pull D.K) := by
  rintro hh
  obtain ⟨hw,ht⟩ := h
  let v : D.In := WithLp.toLp 2 (Channel.pull D.K T *ᵥ u.ofLp)
  have hm : ‖⟪D.ev 1 w,D.ev T u⟫_ℂ‖ ≤ ‖v‖ := by
    rw [ev_pull]
    have hc := norm_inner_le_norm (𝕜 := ℂ) w v
    rw [hw,one_mul,ip_eq] at hc
    exact hc
  have hd := (Complex.nonneg_iff.mp ((hh T).dotProduct_mulVec_nonneg u.ofLp)).1
  have hv : ‖v‖^2 =
      (star u.ofLp ⬝ᵥ (((Channel.pull D.K T)ᴴ * (Channel.pull D.K T)) *ᵥ u.ofLp)).re := by
    rw [norm_sq_ip, ip_eq, ← mulVec_mulVec, dotProduct_mulVec _ (Channel.pull D.K T)ᴴ,
      ← star_mulVec]
  rw [Channel.deficit, sub_mulVec, dotProduct_sub,Complex.sub_re, ← hv, Channel.symmCost,
    map_smul, map_add, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul, show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by norm_num, Complex.re_ofReal_mul,
    Complex.add_re] at hd
  have hf := D.ev_inner T T u u
  have hb := D.ev_inner Tᴴ Tᴴ u u
  rw [conjTranspose_conjTranspose] at hb
  rw [norm_sq_ip, norm_sq_ip (D.ev Tᴴ u), hf,hb] at ht
  linarith only [ht,hd, pow_le_pow_left₀ (norm_nonneg _) hm 2]

/-- This is the operational theorem of the pinned finite package, with
    its single-copy basis conversion and all Kraus hypotheses discharged. -/
theorem strict_capacity (D : Device) {u w : D.In} {T : D.Obs}
    (h : D.Strict u w T) : 0 < Operational.capacity D.K :=
  (Transmission.capacity_iff D.tp).mpr
    ⟨1, Nat.zero_lt_one, D.one_copy (D.strict_failure h)⟩

end Device
end GaussianActivation

namespace GaussianActivation

open Variance Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker

section Center
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma orth_norm (x y : H) (h : ⟪x,y⟫_ℂ = 0) : ‖x‖ ≤ ‖x+y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    pow_two ‖x+y‖, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h,
    ← pow_two,← pow_two]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma perp_ip {v : H} (hv : ‖v‖ = 1) (y : H) :
    ⟪v, y - ⟪v,y⟫_ℂ • v⟫_ℂ = 0 := by
  rw [inner_sub_right,inner_smul_right,ip_one hv,mul_one,sub_self]

lemma perp_bound {v : H} (hv : ‖v‖ = 1) (y : H) :
    ‖y - ⟪v,y⟫_ℂ • v‖ ≤ ‖y‖ := by
  have h := orth_norm (y - ⟪v,y⟫_ℂ • v) (⟪v,y⟫_ℂ • v)
    (by rw [inner_smul_right,ip_flip (perp_ip hv y),mul_zero])
  rwa [sub_add_cancel] at h

lemma normalize_vec {v : H} (hv : v ≠ 0) :
    ‖((‖v‖ : ℂ)⁻¹) • v‖ = 1 := by
  rw [norm_smul,norm_inv, Complex.norm_real,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

end Center

/-- A centered transition between orthogonal inputs on a single finite device. -/
structure Transition (D : Device) where
  u : D.In
  w : D.In
  F : D.Obs
  unit : ‖u‖ = 1
  other : ‖w‖ = 1
  orth : ⟪u,w⟫_ℂ = 0
  center : ⟪D.ev 1 u,D.ev F u⟫_ℂ = 0
  jump : ⟪D.ev 1 u,D.ev F w⟫_ℂ = 1

namespace Transition
variable {D E : Device}

def Good (P : Transition D) (a k : ℝ) : Prop :=
  ‖D.ev P.F P.u‖^2 ≤ Real.exp (-a) ∧ ‖D.ev P.Fᴴ P.u‖^2 ≤ Real.exp k

/-- Division by the actual transition after an input Gram–Schmidt step.
    The denominator is bounded below by the supplied positive amplitude. -/
theorem from_center {u w : D.In} {F : D.Obs}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hc : ⟪D.ev 1 u,D.ev F u⟫_ℂ = 0)
    {b : ℝ} (hb : 0 < b) (ht : b ≤ ‖⟪D.ev 1 u,D.ev F w⟫_ℂ‖) :
    ∃ P : Transition D, b * ‖D.ev P.F P.u‖ ≤ ‖D.ev F u‖ ∧
      b * ‖D.ev P.Fᴴ P.u‖ ≤ ‖D.ev Fᴴ u‖ := by
  let y := w - ⟪u,w⟫_ℂ • u
  have he : ⟪D.ev 1 u,D.ev F y⟫_ℂ = ⟪D.ev 1 u,D.ev F w⟫_ℂ := by
    unfold y
    rw [Device.ev_vsub,Device.ev_vsmul,inner_sub_right,
      inner_smul_right,hc,mul_zero,sub_zero]
  have hy : y ≠ 0 := by
    intro hz
    have hv : D.ev F 0 = 0 := by
      simpa using D.ev_vsmul F 0 u
    rw [← he,hz,hv,inner_zero_right,norm_zero] at ht
    exact hb.not_ge ht
  let v := (‖y‖ : ℂ)⁻¹ • y
  have hr : ⟪u,v⟫_ℂ = 0 := by
    unfold v
    rw [inner_smul_right,show ⟪u,y⟫_ℂ = 0 from perp_ip hu w,mul_zero]
  let c := ⟪D.ev 1 u,D.ev F v⟫_ℂ
  have hk : b ≤ ‖c‖ := by
    have hl : ‖y‖ ≤ 1 := (perp_bound hu w).trans_eq hw
    unfold c v
    rw [Device.ev_vsmul,inner_smul_right,he,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_norm,le_inv_mul_iff₀ (norm_pos_iff.mpr hy)]
    exact (mul_le_of_le_one_left hb.le hl).trans ht
  have hp := hb.trans_le hk
  have hn : c ≠ 0 := norm_pos_iff.mp hp
  refine ⟨⟨u,v,c⁻¹ • F,hu,normalize_vec hy,hr,?_,?_⟩,?_,?_⟩
  · rw [Device.ev_smul,inner_smul_right,hc,mul_zero]
  · rw [Device.ev_smul,inner_smul_right,inv_mul_cancel₀ hn]
  · dsimp only
    rw [Device.ev_smul,norm_smul,norm_inv,← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]; exact hk)
  · dsimp only
    rw [conjTranspose_smul,Device.ev_smul,norm_smul,norm_star,norm_inv,← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]; exact hk)

/-- No reciprocal of the norm of the large vector enters the two costs. -/
theorem amplify {x w : D.In} {T : D.Obs} {f g : ℝ}
    (hw : ‖w‖ = 1) (ht : 3/4 ≤ ‖⟪D.ev 1 w,D.ev T x⟫_ℂ‖)
    (hm : ‖D.ev Tᴴ x‖ ≤ 1/4) (hf : 2*‖D.ev Tᴴ x‖ ≤ f)
    (hg : 2*‖D.ev T x‖ ≤ g) :
    ∃ P : Transition D, ‖D.ev P.F P.u‖ ≤ f ∧ ‖D.ev P.Fᴴ P.u‖ ≤ g := by
  have hx : x ≠ 0 := by
    intro h
    have hv : D.ev T 0 = 0 := by simpa using D.ev_vsmul T 0 w
    rw [h,hv,inner_zero_right,norm_zero] at ht
    norm_num at ht
  let u := (‖x‖ : ℂ)⁻¹ • x
  let z := ⟪D.ev 1 u,D.ev Tᴴ u⟫_ℂ
  let F := Tᴴ - z • (1 : D.Obs)
  have hu : ‖u‖ = 1 := normalize_vec hx
  have hU : ‖D.ev 1 u‖ = 1 := by rw [Device.ev_unit,hu]
  have hw' : ‖D.ev 1 w‖ = 1 := by rw [Device.ev_unit,hw]
  have hs (S : D.Obs) : ‖D.ev S u‖ = ‖x‖⁻¹ * ‖D.ev S x‖ := by
    unfold u
    rw [Device.ev_vsmul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hc : ⟪D.ev 1 u,D.ev F u⟫_ℂ = 0 := by
    unfold F
    rw [Device.ev_sub,Device.ev_smul]
    exact perp_ip hU _
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hz : ‖z‖ ≤ ‖x‖⁻¹ * ‖D.ev Tᴴ x‖ := by
    simpa only [hU, one_mul, hs] using norm_inner_le_norm (𝕜 := ℂ) (D.ev 1 u) (D.ev Tᴴ u)
  have hq : ‖⟪D.ev 1 u,D.ev Tᴴ w⟫_ℂ‖ =
      ‖x‖⁻¹ * ‖⟪D.ev 1 w,D.ev T x⟫_ℂ‖ := by
    rw [Device.ev_star,RCLike.norm_conj]
    unfold u
    rw [Device.ev_vsmul,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_norm]
  have hv : ‖x‖⁻¹ * (1/2) ≤ ‖⟪D.ev 1 u,D.ev F w⟫_ℂ‖ := by
    unfold F
    rw [Device.ev_sub,Device.ev_smul,inner_sub_right,inner_smul_right]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    have hw0 := norm_inner_le_norm (𝕜 := ℂ) (D.ev 1 u) (D.ev 1 w)
    rw [hU,hw',one_mul] at hw0
    rw [hq,norm_mul]
    have hh := (mul_le_of_le_one_right (norm_nonneg z) hw0).trans hz
    have hl : 1/2 ≤ ‖⟪D.ev 1 w,D.ev T x⟫_ℂ‖ - ‖D.ev Tᴴ x‖ := by linarith only [ht,hm]
    exact (mul_le_mul_of_nonneg_left hl (inv_pos.mpr hp).le).trans
      (by rw [mul_sub]; exact sub_le_sub_left hh _)
  obtain ⟨P,h₁,h₂⟩ := from_center hu hw hc (by positivity) hv
  have h₃ : ‖D.ev F u‖ ≤ ‖D.ev Tᴴ u‖ := by
    unfold F
    rw [Device.ev_sub,Device.ev_smul]
    exact perp_bound hU _
  have h₄ : ‖D.ev Fᴴ u‖ ≤ ‖D.ev T u‖ := by
    unfold F z
    rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
      conjTranspose_conjTranspose,Device.ev_sub,Device.ev_smul,Device.ev_star,
      Complex.star_def,starRingEnd_self_apply]
    exact perp_bound hU _
  rw [hs Tᴴ] at h₃
  rw [hs T] at h₄
  have h₅ := h₁.trans h₃
  have h₆ := h₂.trans h₄
  rw [mul_assoc,mul_le_mul_iff_right₀ (inv_pos.mpr hp)] at h₅ h₆
  exact ⟨P,by linarith only [h₅,hf],by linarith only [h₆,hg]⟩

def prod (P : Transition D) (Q : Transition E) : Transition (D.prod E) where
  u := pairKet P.u Q.u
  w := pairKet P.w Q.w
  F := P.F ⊗ₖ Q.F
  unit := pair_unit P.unit Q.unit
  other := pair_unit P.other Q.other
  orth := by rw [pair_inner,P.orth,zero_mul]
  center := by rw [Device.ev_prod_id,Device.ev_prod,Device.mix_inner,P.center,zero_mul]
  jump := by rw [Device.ev_prod_id,Device.ev_prod,Device.mix_inner,P.jump,Q.jump,one_mul]

lemma prod_good (P : Transition D) (Q : Transition E) {a b k l : ℝ}
    (hP : P.Good a k) (hQ : Q.Good b l) : (P.prod Q).Good (a+b) (k+l) := by
  unfold Good
  dsimp only [prod]
  rw [conjTranspose_kronecker,Device.ev_prod,Device.ev_prod,Device.mix_norm,
    Device.mix_norm,mul_pow,mul_pow,neg_add,Real.exp_add,Real.exp_add]
  exact ⟨mul_le_mul hP.1 hQ.1 (sq_nonneg _) (Real.exp_pos _).le,
    mul_le_mul hP.2 hQ.2 (sq_nonneg _) (Real.exp_pos _).le⟩

/-- Two equal groups can be joined recursively. This realizes a uniform
    single excitation on 2^j groups without choosing a bound on j. -/
def halfRoot : ℂ := ((Real.sqrt (1/2) : ℝ) : ℂ)
lemma half_sq : halfRoot * halfRoot = (2:ℂ)⁻¹ := by
  rw [halfRoot, ← Complex.ofReal_mul, ← pow_two,Real.sq_sqrt (by norm_num)]
  norm_num
@[simp] lemma half_real : conj halfRoot = halfRoot := Complex.conj_ofReal _

def plus (D : Device) (x u : D.Out) :=
  halfRoot • (D.mix D x u + D.mix D u x)

lemma plus_unit (D : Device) {x u : D.Out} (hu : ‖u‖ = 1)
    (hx : ⟪u,x⟫_ℂ = 0) : ‖plus D x u‖ = ‖x‖ := by
  have h : ⟪plus D x u, plus D x u⟫_ℂ = ⟪x,x⟫_ℂ := by
    unfold plus
    rw [inner_smul_left,inner_smul_right,half_real,← mul_assoc,half_sq]
    simp only [inner_add_left,inner_add_right,Device.mix_inner,hx,ip_one hu]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_ip,h,← norm_sq_ip]

def dblT (D : Device) (S : D.Obs) : (D.prod D).Obs :=
  halfRoot • (S ⊗ₖ (1:D.Obs) + (1:D.Obs) ⊗ₖ S)
def dblW (D : Device) (u w : D.In) : (D.prod D).In :=
  halfRoot • (pairKet w u + pairKet u w)

lemma dblT_star (D : Device) (S : D.Obs) : (dblT D S)ᴴ = dblT D Sᴴ := by
  simp only [dblT,conjTranspose_smul,conjTranspose_add,conjTranspose_kronecker,
    conjTranspose_one,Complex.star_def,half_real]

lemma dblW_id (D : Device) (u w : D.In) :
    (D.prod D).ev 1 (dblW D u w) = plus D (D.ev 1 w) (D.ev 1 u) := by
  unfold dblW plus
  rw [Device.ev_vsmul,Device.ev_vadd,Device.ev_prod_id,Device.ev_prod_id]

lemma dblT_base (D : Device) (S : D.Obs) (u : D.In) :
    (D.prod D).ev (dblT D S) (pairKet u u) = plus D (D.ev S u) (D.ev 1 u) := by
  rw [dblT,Device.ev_smul,Device.ev_add,Device.ev_prod,Device.ev_prod]
  rfl

def splitExcitation (D : Device) (a b x y : D.Out) :=
  (2:ℂ)⁻¹ • ((D.mix D y a + D.mix D a y) + (D.mix D x b + D.mix D b x))

lemma dblT_excited (D : Device) (S : D.Obs) (u w : D.In) :
    (D.prod D).ev (dblT D S) (dblW D u w) =
      splitExcitation D (D.ev 1 u) (D.ev 1 w) (D.ev S u) (D.ev S w) := by
  unfold dblT dblW splitExcitation
  rw [Device.ev_smul,Device.ev_vsmul,smul_smul,half_sq,Device.ev_vadd]
  rw [Device.ev_add,Device.ev_add,Device.ev_prod,Device.ev_prod,Device.ev_prod,Device.ev_prod]
  congr 1
  abel

lemma excitation_ip (D : Device) {a b x y : D.Out} (ha : ‖a‖ = 1)
    (hb : ⟪a,b⟫_ℂ = 0) :
    ⟪D.mix D a a,splitExcitation D a b x y⟫_ℂ = ⟪a,y⟫_ℂ := by
  simp only [splitExcitation,inner_smul_right,inner_add_right,Device.mix_inner,hb,ip_one ha]
  ring

def double (P : Transition D) : Transition (D.prod D) where
  u := pairKet P.u P.u
  w := dblW D P.u P.w
  F := dblT D P.F
  unit := pair_unit P.unit P.unit
  other := by
    rw [← Device.ev_unit (D.prod D),dblW_id,plus_unit _ (by rw [Device.ev_unit,P.unit])
      (by rw [Device.ev_id,P.orth]),Device.ev_unit,P.other]
  orth := by
    rw [← Device.ev_id (D.prod D),Device.ev_prod_id,dblW_id]
    simp [plus,inner_smul_right,inner_add_right,Device.mix_inner,P.orth]
  center := by
    rw [Device.ev_prod_id,dblT_base]
    simp [plus,inner_smul_right,inner_add_right,Device.mix_inner,P.center]
  jump := by
    rw [Device.ev_prod_id,dblT_excited,excitation_ip _ (by rw [Device.ev_unit,P.unit])
      (by rw [Device.ev_id,P.orth]),P.jump]

lemma rev_center (P : Transition D) :
    ⟪D.ev 1 P.u,D.ev P.Fᴴ P.u⟫_ℂ = 0 := by
  rw [Device.ev_star,P.center,map_zero]

lemma double_forward (P : Transition D) :
    ‖(D.prod D).ev P.double.F P.double.u‖ = ‖D.ev P.F P.u‖ := by
  dsimp only [double]
  rw [dblT_base,plus_unit D (by rw [Device.ev_unit,P.unit]) P.center]

lemma double_reverse (P : Transition D) :
    ‖(D.prod D).ev P.double.Fᴴ P.double.u‖ = ‖D.ev P.Fᴴ P.u‖ := by
  dsimp only [double]
  rw [dblT_star,dblT_base,plus_unit D (by rw [Device.ev_unit,P.unit]) P.rev_center]

lemma double_good (P : Transition D) {a k : ℝ} (h : P.Good a k) : P.double.Good a k := by
  rw [Good,double_forward,double_reverse]
  exact h

/-- Different unordered pairs first separate at a binary split. The two
    ordered terms of one pair need only the triangle inequality. -/
lemma split_bound (D : Device) {a b x y : D.Out} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫_ℂ = 0) (hx : ⟪a,x⟫_ℂ = 0) :
    ‖splitExcitation D a b x y‖^2 ≤
      ‖y‖^2/2 + ‖⟪a,y⟫_ℂ‖^2/2 + ‖x‖^2 := by
  let U := D.mix D y a + D.mix D a y
  let V := D.mix D x b + D.mix D b x
  have hu : ‖U‖^2 = 2*‖y‖^2 + 2*‖⟪a,y⟫_ℂ‖^2 := by
    have he : ⟪y,a⟫_ℂ * ⟪a,y⟫_ℂ = ((‖⟪a,y⟫_ℂ‖^2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm y a,Complex.conj_mul',Complex.ofReal_pow]
    unfold U
    rw [norm_sq_ip,inner_add_left,inner_add_right,inner_add_right]
    rw [Device.mix_inner D D, Device.mix_inner D D, Device.mix_inner D D, Device.mix_inner D D]
    simp only [ip_one ha,one_mul,mul_one,he,
      mul_comm ⟪a,y⟫_ℂ ⟪y,a⟫_ℂ, Complex.add_re,Complex.ofReal_re]
    rw [← norm_sq_ip]
    ring
  have hv : ‖V‖^2 ≤ 4*‖x‖^2 := by
    have h : ‖V‖ ≤ 2*‖x‖ := by
      apply (norm_add_le _ _).trans
      rw [Device.mix_norm,Device.mix_norm,hb,one_mul,mul_one,two_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  have huv : ⟪U,V⟫_ℂ = 0 := by
    simp [U,V,inner_add_left,inner_add_right,Device.mix_inner,hx,hab]
  change ‖(2:ℂ)⁻¹ • (U+V)‖^2 ≤ _
  rw [norm_smul,norm_inv,mul_pow,pow_two ‖U+V‖,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero U V huv,← pow_two,← pow_two]
  norm_num
  linarith

def err (P : Transition D) := ‖D.ev P.F P.w - D.ev 1 P.u‖^2
def rev (P : Transition D) := ‖D.ev P.Fᴴ P.w‖^2

lemma double_err (P : Transition D) :
    P.double.err ≤ P.err / 2 + ‖D.ev P.F P.u‖^2 := by
  let a := D.ev 1 P.u
  let b := D.ev 1 P.w
  let x := D.ev P.F P.u
  let y := D.ev P.F P.w
  have ha : ‖a‖ = 1 := by rw [Device.ev_unit,P.unit]
  have hb : ‖b‖ = 1 := by rw [Device.ev_unit,P.other]
  have hab : ⟪a,b⟫_ℂ = 0 := by rw [Device.ev_id,P.orth]
  have he : splitExcitation D a b x y - D.mix D a a = splitExcitation D a b x (y-a) := by
    unfold splitExcitation
    rw [Device.mix_sub,Device.mix_sub']
    module
  have hz : ⟪a,y-a⟫_ℂ = 0 := by
    rw [inner_sub_right,ip_one ha,show ⟪a,y⟫_ℂ = 1 from P.jump,sub_self]
  dsimp only [err,double]
  rw [dblT_excited,Device.ev_prod_id]
  change ‖splitExcitation D a b x y - D.mix D a a‖^2 ≤ _
  rw [he]
  have h := split_bound D (y := y-a) ha hb hab P.center
  rwa [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at h

lemma double_rev (P : Transition D) :
    P.double.rev ≤ P.rev/2 + ‖D.ev P.F P.u‖^2/2 + ‖D.ev P.Fᴴ P.u‖^2 := by
  have ha : ‖D.ev 1 P.u‖ = 1 := by rw [Device.ev_unit,P.unit]
  have hb : ‖D.ev 1 P.w‖ = 1 := by rw [Device.ev_unit,P.other]
  have hab : ⟪D.ev 1 P.u,D.ev 1 P.w⟫_ℂ = 0 := by rw [Device.ev_id,P.orth]
  have hc : ‖⟪D.ev 1 P.u,D.ev P.Fᴴ P.w⟫_ℂ‖ ≤ ‖D.ev P.F P.u‖ := by
    rw [Device.ev_star,RCLike.norm_conj]
    simpa only [hb,one_mul] using
      norm_inner_le_norm (𝕜 := ℂ) (D.ev 1 P.w) (D.ev P.F P.u)
  dsimp only [rev,double]
  rw [dblT_star,dblT_excited]
  apply (split_bound D ha hb hab P.rev_center).trans
  gcongr

end Transition
end GaussianActivation

namespace GaussianActivation
open Variance Matrix Filter
open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker

/-- Single-use alphabet with a uniform photon allowance for the whole
    letter space, including superpositions. -/
abbrev Alphabet := Device → ℝ → Prop

/-- An ordered finite circuit of parallel letters. A power groups disjoint
    copies, with no intervention by the environment. -/
inductive Circuit (S : Alphabet) : Device → ℕ → ℝ → Prop where
  | one {D c} : S D c → Circuit S D 1 c
  | tensor {D E b d c f} : Circuit S D b c → Circuit S E d f →
      Circuit S (D.prod E) (b+d) (c+f)
  | reps {D b c} (n : ℕ) : Circuit S D b c → Circuit S (D.power n) (n*b) (n*c)

/-- A positive-length block of finite cost, without fixing an energy budget. -/
def Uses (S : Alphabet) (D : Device) := ∃ b c, 0 < b ∧ Circuit S D b c

lemma Uses.letter {S : Alphabet} {D : Device} {c : ℝ} (h : S D c) : Uses S D :=
  ⟨1,c,Nat.zero_lt_one,.one h⟩

lemma Uses.prod {S : Alphabet} {D E : Device} (h : Uses S D) (k : Uses S E) :
    Uses S (D.prod E) := by
  obtain ⟨b,c,hb,hc⟩ := h
  obtain ⟨d,f,hd,hf⟩ := k
  exact ⟨b+d,c+f,Nat.add_pos_left hb _,.tensor hc hf⟩

/-- Either arm may be filled with vacuum and discarded. Both active arms
    fit in one physical use. -/
def parallel (S T : Alphabet) (D : Device) (c : ℝ) : Prop :=
  S D c ∨ T D c ∨ ∃ D₁ D₂ c₁ c₂, D = D₁.prod D₂ ∧ c = c₁+c₂ ∧ S D₁ c₁ ∧ T D₂ c₂

lemma Uses.left {S T : Alphabet} {D : Device} {c : ℝ} (h : S D c) :
    Uses (parallel S T) D := Uses.letter (Or.inl h : parallel S T D c)

lemma Uses.right {S T : Alphabet} {D : Device} {c : ℝ} (h : T D c) :
    Uses (parallel S T) D := Uses.letter (Or.inr (Or.inl h) : parallel S T D c)

def Code (S : Alphabet) (E : ℝ) (n : ℕ) (r ε : ℝ) : Prop :=
  ∃ D b c, Circuit S D b c ∧ b ≤ n ∧ c ≤ n*E ∧ Converse.sends D.K n r ε

def Achieves (S : Alphabet) (E r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Code S E n r ε

def Positive (S : Alphabet) (E : ℝ) : Prop := ∃ r, 0 < r ∧ Achieves S E r

/-- This obstruction even drops the energy constraint. -/
def Unrestricted (S : Alphabet) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ D b c, Circuit S D b c ∧ b ≤ n ∧ Converse.sends D.K n r ε

theorem Positive.unrestricted {S : Alphabet} {E : ℝ} (h : Positive S E) :
    Unrestricted S := by
  obtain ⟨r,hr,hh⟩ := h
  refine ⟨r,hr,fun ε hε => ?_⟩
  filter_upwards [hh ε hε] with n hn
  obtain ⟨D,b,c,hc,hb,_,hs⟩ := hn
  exact ⟨D,b,c,hc,hb,hs⟩

lemma scale_sends {D : Device} {n m : ℕ} {r s ε : ℝ} (h : r*n ≤ s*m)
    (hs : Converse.sends D.K m s ε) : Converse.sends D.K n r ε := by
  obtain ⟨d,a,b,U,V,hU,hV,hd,hr,he⟩ := hs
  exact ⟨d,a,b,U,V,hU,hV,hd,(mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num))).trans hr,he⟩

theorem dilate {S : Alphabet} {D : Device} (hd : Uses S D)
    (hc : 0 < Operational.capacity D.K) {E : ℝ} (he : 0 < E) : Positive S E := by
  obtain ⟨b,c,hb,hd⟩ := hd
  obtain ⟨s,hs,hss⟩ := (Operational.positive_iff D.tp).mp hc
  obtain ⟨B,hB⟩ := exists_nat_gt (max (b:ℝ) (c/E))
  have hbB : b ≤ B := by exact_mod_cast ((le_max_left _ _).trans hB.le)
  have hB' := hb.trans_le hbB
  have hcB : c ≤ (B:ℝ)*E := (div_le_iff₀ he).mp ((le_max_right _ _).trans hB.le)
  let r := s/2/B
  have hr : 0 < r := by unfold r; positivity
  have hroom : r*(B:ℝ) < s := by
    unfold r
    rw [div_mul_cancel₀ _ (by positivity : (B:ℝ) ≠ 0)]
    exact half_lt_self hs
  refine ⟨r,hr,fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hss ε hε)
  filter_upwards [eventually_ge_atTop (m*B),Padding.room hB' hs hroom] with n hn hrn
  let k := n/B
  have hk : k*B ≤ n := Nat.div_mul_le_self _ _
  have hm' : m ≤ k := (Nat.le_div_iff_mul_le hB').mpr hn
  have ht : k*b ≤ n := (Nat.mul_le_mul_left k hbB).trans hk
  have hg : (k:ℝ)*c ≤ n*E := by
    calc
      _ ≤ (k:ℝ)*(B*E) := mul_le_mul_of_nonneg_left hcB (Nat.cast_nonneg _)
      _ ≤ n*E := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) he.le
  exact ⟨D.power k,k*b,k*c,.reps k hd,ht,hg,
    scale_sends (D := D.power k) hrn (hm k hm')⟩

theorem strict_positive {S : Alphabet} {D : Device} {u w : D.In} {T : D.Obs}
    (hd : Uses S D) (h : D.Strict u w T) {E : ℝ} (he : 0 < E) : Positive S E :=
  dilate hd (D.strict_capacity h) he

theorem no_transmission {S : Alphabet}
    (h : ∀ D b c, Circuit S D b c → Channel.Holds (Channel.pull D.K)) : ¬ Unrestricted S := by
  rintro ⟨r,hr,hs⟩
  obtain ⟨n,hn,D,b,c,hc,_,ht⟩ :=
    ((eventually_gt_atTop 0).and (hs (1/8) (by norm_num))).exists
  exact Converse.code_failure D.tp hn hr le_rfl ht (h D b c hc)

def Attains (S : Alphabet) (r : ℝ) : Prop :=
  ∃ (D : Device) (P : Transition D) (k : ℝ), Uses S D ∧ 0 < k ∧ P.Good (k*r) k

theorem lower_ratio {S : Alphabet} (x y : ℝ) (_ : 0 < y) (h : y ≤ x) (ha : Attains S x) :
    Attains S y := by
  obtain ⟨D,P,k,hd,hk,hP⟩ := ha
  exact ⟨D,P,k,hd,hk,hP.1.trans (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left h hk.le))),hP.2⟩

theorem initial_ratio {S : Alphabet} {D : Device} (hd : Uses S D)
    (P : Transition D) (h : ‖D.ev P.F P.u‖^2 < 1) : ∃ r, 0 < r ∧ Attains S r := by
  let x := (‖D.ev P.F P.u‖^2+1)/2
  have hx : 0 < x := by unfold x; positivity
  let a := -Real.log x
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hx (by unfold x; linarith only [h]))
  let k := ‖D.ev P.Fᴴ P.u‖^2 + 1
  have hk : 0 < k := by unfold k; positivity
  refine ⟨a/k,div_pos ha hk,D,P,k,hd,hk,?_,?_⟩
  · rw [mul_div_cancel₀ _ hk.ne',show -a = Real.log x from neg_neg _,Real.exp_log hx]
    unfold x
    linarith only [h]
  · exact le_trans (by unfold k; linarith) (Real.add_one_le_exp k)

/-- The nominal one-excitation comparison may be obtained without an
    exact normalization of the receiver test. -/
theorem seed_transition {S : Alphabet} {D : Device} (hd : Uses S D) {u w : D.In}
    {F : D.Obs} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hc : ⟪D.ev 1 u,D.ev F u⟫_ℂ = 0)
    (ht : ‖D.ev F u‖^2 < ‖⟪D.ev 1 u,D.ev F w⟫_ℂ‖^2) :
    ∃ r, 0 < r ∧ Attains S r := by
  have h := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht
  obtain ⟨P,hP,_⟩ := Transition.from_center hu hw hc ((norm_nonneg _).trans_lt h) le_rfl
  apply initial_ratio hd P
  have hm : ‖D.ev P.F P.u‖ < 1 := by
    exact lt_of_mul_lt_mul_left ((hP.trans_lt h).trans_eq (mul_one _).symm) (norm_nonneg _)
  exact (pow_lt_one₀ (norm_nonneg _) hm (by decide : 2 ≠ 0))

end GaussianActivation

namespace GaussianActivation
open Variance Matrix Filter
open scoped InnerProductSpace Kronecker

variable {S : Alphabet} {D : Device}

lemma copy_transition (P : Transition D) (h : Uses S D) {a k : ℝ} (hg : P.Good a k)
    (n : ℕ) (hn : 0 < n) :
    ∃ (E : Device) (Q : Transition E), Uses S E ∧ Q.Good (n*a) (n*k) := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n; exact ⟨D,P,h,by simpa using hg⟩
    obtain ⟨E,Q,hE,hQ⟩ := ih (Nat.pos_of_ne_zero h0)
    refine ⟨E.prod D,Q.prod P,hE.prod h,?_⟩
    simpa only [Nat.cast_succ,add_mul,one_mul] using Q.prod_good P hQ hg

lemma grow_groups (P : Transition D) (h : Uses S D) {a k : ℝ}
    (hg : P.Good a k) (ha : 0 < a) (hk : 0 < k) (j : ℕ) :
    ∃ (E : Device) (Q : Transition E), Uses S E ∧ Q.Good a k ∧
      Q.err ≤ 2 * Real.exp (-a) + (P.err + P.rev) / 2^j ∧
      Q.rev ≤ 3 * Real.exp k + (P.err + P.rev) / 2^j := by
  induction j with
  | zero =>
    have he : 0 ≤ P.err := sq_nonneg _
    have hr : 0 ≤ P.rev := sq_nonneg _
    refine ⟨D,P,h,hg,?_,?_⟩
    · rw [pow_zero,div_one]
      linarith [Real.exp_pos (-a)]
    · rw [pow_zero,div_one]
      linarith [Real.exp_pos k]
  | succ j ih =>
    obtain ⟨E,Q,hE,hQ,he,hr⟩ := ih
    refine ⟨E.prod E,Q.double,hE.prod hE,Q.double_good hQ,?_,?_⟩
    · rw [pow_succ, ← div_div]
      linarith only [Q.double_err,he,hQ.1]
    · rw [pow_succ, ← div_div]
      have hu : Real.exp (-a) ≤ Real.exp k := Real.exp_le_exp.mpr (by linarith)
      linarith only [Q.double_rev,hr,hQ.1,hQ.2,hu]

/-- A finite grouped transition, including the vector bound in the reverse
    direction after arbitrarily many groups. -/
theorem grouped (P : Transition D) (h : Uses S D) {a k : ℝ}
    (hg : P.Good a k) (ha : 0 < a) (hk : 0 < k) (n : ℕ) (hn : 0 < n) :
    ∃ (E : Device) (Q : Transition E), Uses S E ∧
      ‖E.ev Q.F Q.u‖ ≤ growth n (-a) ∧
      ‖E.ev Q.F Q.w - E.ev 1 Q.u‖ ≤ 2 * growth n (-a) ∧
      ‖E.ev Q.Fᴴ Q.u‖ ≤ growth n k ∧
      ‖E.ev Q.Fᴴ Q.w‖ ≤ 2 * growth n k := by
  obtain ⟨E,Q,hE,hQ⟩ := copy_transition P h hg n hn
  have ha' : 0 < (n:ℝ)*a := by positivity
  have hk' : 0 < (n:ℝ)*k := by positivity
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt
    ((Q.err+Q.rev)/Real.exp (-(n*a))) (by norm_num : (1:ℝ) < 2)
  obtain ⟨F,R,hF,hR,he,hr⟩ := grow_groups Q hE hQ ha' hk' j
  have hd : (Q.err+Q.rev)/2^j ≤ Real.exp (-(n*a)) := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ (Real.exp_pos _)).mp hj).le
  have hl : Real.exp (-(n*a)) ≤ Real.exp (n*k) :=
    Real.exp_le_exp.mpr (by linarith only [ha',hk'])
  refine ⟨F,R,hF,?_,?_,?_,?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (growth_pos _ _).le,growth_sq,mul_neg]
    exact hR.1
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (growth_pos _ _).le),
      mul_pow,growth_sq,mul_neg]
    change R.err ≤ _
    linarith only [hd, he, Real.exp_pos (-(n*a))]
  · rw [← sq_le_sq₀ (norm_nonneg _) (growth_pos _ _).le,growth_sq]
    exact hR.2
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (growth_pos _ _).le),
      mul_pow,growth_sq]
    change R.rev ≤ _
    linarith only [hd,hr,hl]

end GaussianActivation
end
