module

public import GaussianActivation.Frame

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix Filter
open scoped Topology ComplexOrder ComplexConjugate InnerProductSpace MatrixOrder

section Schur
variable {L : Type} [Fintype L]

theorem psd_rank (c : L → ℂ) :
    (Matrix.of fun i j => star (c i) * c j).PosSemidef := by
  convert posSemidef_conjTranspose_mul_self (Matrix.of fun (_ : Unit) (i : L) => c i) using 1
  ext
  simp [Matrix.mul_apply]

theorem psd_weight {M : Mat L} (h : M.PosSemidef) (c : L → ℂ) :
    (Matrix.of fun i j => star (c i) * c j * M i j).PosSemidef := by
  exact (psd_rank c).hadamard h

omit [Fintype L] in
theorem psd_prod {M N : Mat L} (h : M.PosSemidef) (k : N.PosSemidef) :
    (Matrix.of fun i j => M i j * N i j).PosSemidef := h.hadamard k

lemma psd_pow {M : Mat L} (h : M.PosSemidef) (n : ℕ) :
    (Matrix.of fun i j => (M i j)^n).PosSemidef := by
  induction n with
  | zero => simpa using psd_rank (fun _ : L => 1)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.hadamard h

lemma exp_sum (x : ℂ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Complex.exp x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Entrywise exponential by the Schur product theorem. -/
theorem psd_exp {M : Mat L} (h : M.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (M i j)).PosSemidef := by
  let A : ℕ → Mat L := fun n => Matrix.of fun i j => (M i j)^n / n.factorial
  have hp (n : ℕ) : 0 ≤ A n := by
    have hh := (psd_pow h n).smul (show 0 ≤ (n.factorial : ℂ)⁻¹ by positivity)
    convert hh.nonneg using 1
    ext i j
    simp [A,div_eq_mul_inv,mul_comm]
  have he : HasSum A (Matrix.of fun i j => Complex.exp (M i j)) := by
    unfold HasSum
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [Matrix.sum_apply, A, Matrix.of_apply]
    exact exp_sum _
  exact (ge_of_tendsto' he (fun s => Finset.sum_nonneg (fun i _ => hp i))).posSemidef

end Schur

/-- A complex-valued Hermitian kernel, bilinear over the underlying real
space. Its diagonal is real and the imaginary part is alternating. -/
structure Form (V : Type) [AddCommGroup V] [Module ℝ V] where
  val : V → V → ℂ
  herm : ∀ x y, conj (val x y) = val y x
  add : ∀ x y z, val (x+y) z = val x z + val y z
  smul : ∀ (r : ℝ) x y, val (r • x) y = r * val x y

namespace Form
variable {V : Type} [AddCommGroup V] [Module ℝ V]
instance : CoeFun (Form V) (fun _ => V → V → ℂ) := ⟨Form.val⟩

variable (H : Form V)
lemma add_right (x y z : V) : H x (y+z) = H x y + H x z := by
  rw [← H.herm, H.add,map_add,H.herm,H.herm]

lemma smul_right (r : ℝ) (x y : V) : H x (r • y) = r * H x y := by
  rw [← H.herm,H.smul,map_mul,Complex.conj_ofReal,H.herm]

@[simp] lemma zero_left (x : V) : H 0 x = 0 := by
  simpa using H.smul 0 x x
@[simp] lemma zero_right (x : V) : H x 0 = 0 := by rw [← H.herm,H.zero_left,map_zero]
@[simp] lemma neg_left (x y : V) : H (-x) y = - H x y := by
  simpa using H.smul (-1) x y
@[simp] lemma neg_right (x y : V) : H x (-y) = - H x y := by
  rw [← H.herm,H.neg_left,map_neg,H.herm]
lemma sub (x y z : V) : H (x-y) z = H x z - H y z := by
  rw [sub_eq_add_neg,H.add,H.neg_left,← sub_eq_add_neg]
lemma sub_right (x y z : V) : H x (y-z) = H x y - H x z := by
  rw [sub_eq_add_neg,H.add_right,H.neg_right,← sub_eq_add_neg]
lemma re_comm (x y : V) : (H x y).re = (H y x).re := by
  rw [← H.herm x y,Complex.conj_re]
lemma im_swap (x y : V) : (H y x).im = -(H x y).im := by
  rw [← H.herm x y,Complex.conj_im]
@[simp] lemma im_self (x : V) : (H x x).im = 0 := by linarith only [H.im_swap x x]
lemma real_self (x : V) : ((H x x).re : ℂ) = H x x := by
  apply Complex.ext <;> simp

def formLin (x : V) : V →ₗ[ℝ] ℂ where
  toFun y := H x y
  map_add' _ _ := H.add_right ..
  map_smul' r y := by
    rw [H.smul_right,RingHom.id_apply]
    rfl

lemma sum_right {I : Type} (s : Finset I) (x : V) (y : I → V) :
    H x (∑ i ∈ s, y i) = ∑ i ∈ s, H x (y i) := map_sum (H.formLin x) y s

lemma sum_left {I : Type} (s : Finset I) (x : I → V) (y : V) :
    H (∑ i ∈ s, x i) y = ∑ i ∈ s, H (x i) y := by
  rw [← H.herm,H.sum_right,map_sum]
  simp only [H.herm]

/-- Positivity on the complexification, in real and imaginary coordinates. -/
def Positive : Prop := ∀ x y : V, 2*(H x y).im ≤ (H x x).re + (H y y).re

theorem Positive.diag {F : Form V} (h : F.Positive) (x : V) : 0 ≤ (F x x).re := by
  have := h x 0
  simpa using this

lemma quad {L : Type} [Fintype L] (x : L → V) (z : L → ℂ) :
    let p := ∑ i, (z i).re • x i
    let q := ∑ i, (z i).im • x i
    star z ⬝ᵥ ((Matrix.of fun i j => H (x i) (x j)) *ᵥ z) =
      H p p + H q q + Complex.I * (H p q - H q p) := by
  dsimp only
  simp only [H.sum_left,H.sum_right,H.smul,H.smul_right,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum,dotProduct,Matrix.mulVec,of_apply,Pi.star_apply,
    Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem Positive.gram {F : Form V} (h : F.Positive) {L : Type} [Fintype L] (x : L → V) :
    (Matrix.of fun i j => F (x i) (x j)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · exact Matrix.IsHermitian.ext (fun i j => F.herm _ _)
  intro z
  rw [F.quad]
  generalize (∑ i, (z i).re • x i) = p
  generalize (∑ i, (z i).im • x i) = q
  rw [Complex.nonneg_iff]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.I_mul_re,Complex.I_mul_im,F.im_self,F.im_swap p q,F.re_comm p q]
  constructor
  · linarith only [h p q]
  · ring

section Inner
variable (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def vacuum : Form A where
  val x y := ⟪x,y⟫_ℂ
  herm x y := inner_conj_symm _ _
  add x y z := inner_add_left _ _ _
  smul r x y := by
    rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal]

lemma vacuum_positive : (vacuum A).Positive := by
  intro x y
  change 2*(⟪x,y⟫_ℂ).im ≤ (⟪x,x⟫_ℂ).re + (⟪y,y⟫_ℂ).re
  rw [ip_square,ip_square,Complex.ofReal_re,Complex.ofReal_re]
  nlinarith [(Complex.im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x y),
    sq_nonneg (‖x‖ - ‖y‖)]
end Inner
end Form
end GaussianActivation

namespace GaussianActivation
open Matrix
open scoped ComplexOrder InnerProductSpace ComplexConjugate
namespace Form
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Pullback of a real-bilinear form, with no injectivity hypothesis. -/
def pull (F : Form V) (T : W →ₗ[ℝ] V) : Form W where
  val x y := F (T x) (T y)
  herm x y := F.herm ..
  add x y z := by rw [map_add,F.add]
  smul r x y := by rw [map_smul,F.smul]

def plus (F G : Form V) : Form V where
  val x y := F x y + G x y
  herm x y := by rw [map_add,F.herm,G.herm]
  add x y z := by rw [F.add,G.add]; ring
  smul r x y := by rw [F.smul,G.smul,mul_add]

def minus (F G : Form V) : Form V where
  val x y := F x y - G x y
  herm x y := by rw [map_sub,F.herm,G.herm]
  add x y z := by rw [F.add,G.add]; ring
  smul r x y := by rw [F.smul,G.smul,mul_sub]

def flip (F : Form V) : Form V where
  val x y := F y x
  herm _ _ := F.herm ..
  add _ _ _ := F.add_right ..
  smul _ _ _ := F.smul_right ..

def evenPart (F : Form V) : Form V where
  val x y := ((F x y).re : ℂ)
  herm x y := by rw [Complex.conj_ofReal,F.re_comm]
  add x y z := by rw [F.add,Complex.add_re,Complex.ofReal_add]
  smul r x y := by rw [F.smul,Complex.re_ofReal_mul,Complex.ofReal_mul]

def oddPart (F : Form V) := F.minus F.evenPart

lemma pull_apply (F : Form V) (T : W →ₗ[ℝ] V) (x y : W) :
    F.pull T x y = F (T x) (T y) := rfl
lemma plus_apply (F G : Form V) (x y : V) : F.plus G x y = F x y + G x y := rfl
lemma minus_apply (F G : Form V) (x y : V) : F.minus G x y = F x y - G x y := rfl
lemma flip_apply (F : Form V) (x y : V) : F.flip x y = F y x := rfl
lemma even_apply (F : Form V) (x y : V) : F.evenPart x y = ((F x y).re : ℂ) := rfl
lemma odd_apply (F : Form V) (x y : V) :
    F.oddPart x y = ((F x y).im : ℂ)*Complex.I := by
  rw [oddPart,minus_apply,even_apply,sub_eq_iff_eq_add',Complex.re_add_im]

lemma Positive.plus {F G : Form V} (h : F.Positive) (k : G.Positive) : (F.plus G).Positive := by
  intro x y
  simp only [plus_apply,Complex.add_re,Complex.add_im]
  linarith only [h x y,k x y]
lemma Positive.pull {F : Form V} (h : F.Positive) (T : W →ₗ[ℝ] V) :
    (F.pull T).Positive := fun x y => h (T x) (T y)
lemma Positive.flip {F : Form V} (h : F.Positive) : F.flip.Positive := by
  intro x y
  simp only [flip_apply]
  linarith only [h y x]

/-- Logarithm-free Gaussian exponent with the Weyl multiplier retained. -/
def delta (F : Form V) (x y : V) := F x y - F x x/2 - F y y/2

def corr (F : Form V) (x y : V) := Complex.exp (F.delta x y)

variable (F : Form V)
@[simp] lemma delta_self (x : V) : F.delta x x = 0 := by unfold delta; ring
@[simp] lemma corr_self (x : V) : F.corr x x = 1 := by simp [corr]
lemma delta_phase (x y : V) :
    F.delta x y = - F (y-x) (y-x) / 2 + ((F x y).im : ℂ) * Complex.I := by
  rw [delta,F.sub,F.sub_right,F.sub_right,← F.herm x y]
  apply Complex.ext <;> simp
  ring

/-- The change of base point is precisely an alternating phase. -/
lemma delta_shift (s x y : V) :
    F.delta (s+x) (s+y) = F.delta x y + (F s y - F y s)/2 - (F s x - F x s)/2 := by
  simp only [delta,F.add,F.add_right]
  ring

def twist (s x : V) := Complex.exp ((F x s - F s x)/2)

lemma twist_cancel (s x y : V) :
    star (F.twist s x) * F.twist s y * Complex.exp (F.delta (s+x) (s+y)) =
    Complex.exp (F.delta x y) := by
  rw [twist,twist,Complex.star_def,← Complex.exp_conj,map_div₀,map_sub,F.herm,F.herm,
    map_ofNat,← Complex.exp_add,← Complex.exp_add,F.delta_shift]
  congr 1
  ring

lemma Positive.corr_gram {H : Form V} (h : H.Positive) {L : Type} [Fintype L] (x : L → V) :
    (Matrix.of fun i j => H.corr (x i) (x j)).PosSemidef := by
  convert psd_weight (psd_exp (h.gram x)) (fun i => Complex.exp (-H (x i) (x i)/2)) using 1
  ext i j
  simp only [of_apply,corr,delta,Complex.star_def,← Complex.exp_conj,map_div₀,map_neg,
    H.herm,map_ofNat,← Complex.exp_add]
  congr 1
  ring

end Form

section Receiver
variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Coherent-state and number matrix elements in Weyl coordinates. -/
def coh (a b : A) := (Form.vacuum A).corr a b
def photons (a b : A) := ⟪a,b⟫_ℂ * coh a b
@[simp] lemma coh_self (a : A) : coh a a = 1 := Form.corr_self _ _
lemma coh_psd {L : Type} [Fintype L] (x : L → A) :
    (Matrix.of fun i j => coh (x i) (x j)).PosSemidef := (Form.vacuum_positive A).corr_gram x

/-- Receiver kernel on coherent inputs with two Weyl controls. C is the
vacuum output second moment, including the imaginary commutator. -/
def ctrl (M : V →ₗ[ℝ] A) (C : Form V) (a b : A) (x y : V) :=
  Complex.exp ((Form.vacuum A).delta a b + C.delta x y +
    (Form.vacuum A) a (M (y-x)) - (Form.vacuum A) (M (y-x)) b)

variable (M : V →ₗ[ℝ] A) (C : Form V)
@[simp] lemma ctrl_same (a b : A) (x : V) :
    ctrl M C a b x x = coh a b := by simp [ctrl,coh,Form.corr]

lemma ctrl_swap (a b : A) (x y : V) :
    ctrl M C a b y x = ctrl (-M) C.flip a b x y := by
  simp only [ctrl,Form.delta,Form.flip_apply,LinearMap.neg_apply,map_sub]
  rw [show -M y - -M x = M x - M y by abel]
  congr 1
  ring

lemma ctrl_shift (a b : A) (s x y : V) :
    star (C.twist s x) * C.twist s y * ctrl M C a b (s+x) (s+y) =
      ctrl M C a b x y := by
  rw [ctrl,ctrl,add_sub_add_left_eq_sub,Form.twist,Form.twist,Complex.star_def,
    ← Complex.exp_conj,map_div₀,map_sub,C.herm,C.herm,map_ofNat,← Complex.exp_add,
    ← Complex.exp_add,C.delta_shift]
  congr 1
  ring

lemma ctrl_psd (h : (C.minus ((Form.vacuum A).pull M)).Positive)
    {L : Type} [Fintype L] (a : L → A) (x : L → V) :
    (Matrix.of fun i j => ctrl M C (a i) (a j) (x i) (x j)).PosSemidef := by
  let v := Form.vacuum A
  let d (i : L) := Complex.exp (-v (a i) (a i)/2 - C (x i) (x i)/2 - v (M (x i)) (a i))
  have hp := (Form.vacuum_positive A).gram (fun i => a i + M (x i))
  convert psd_weight (psd_exp (hp.add (h.gram x))) d using 1
  ext i j
  simp only [Matrix.of_apply,Matrix.add_apply,ctrl,Form.minus_apply,Form.pull_apply,
    Form.delta,d,v,Complex.star_def,← Complex.exp_conj,map_div₀,map_sub,map_neg,map_ofNat,
    Form.herm,← Complex.exp_add,map_sub,Form.sub,Form.sub_right,Form.add,Form.add_right]
  congr 1
  ring

end Receiver
end GaussianActivation
end
