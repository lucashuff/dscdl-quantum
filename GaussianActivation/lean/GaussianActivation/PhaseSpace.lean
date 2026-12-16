module

public import GaussianActivation.FourierPoint

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

theorem PositiveKernel.features {A : Type} {g : A → A → ℂ} (h : PositiveKernel g) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
      (_ : CompleteSpace F) (v : A → F), ∀ x y, ⟪v x,v y⟫_ℂ = g x y := by
  let : Fact (PositiveKernel g) := ⟨h⟩
  exact ⟨PositiveKernel.Hilbert g,inferInstance,inferInstance,inferInstance,
    PositiveKernel.ray g,PositiveKernel.ray_ip⟩

theorem Normal.bounded {X : System} {L : Type} {f : Family X L} (h : Normal X f)
    (hu : ∀ x y, ‖X.phase x y‖ = 1) (i j : L) : ∃ C, ∀ x, ‖f i j x‖ ≤ C := by
  let k (v w : L × X.V) := X.phase v.2 w.2 * f v.1 w.1 (w.2-v.2)
  have hk : PositiveKernel k := fun a => h.pos (fun i => (a i).1) (fun i => (a i).2)
  obtain ⟨F,_,_,_,v,hv⟩ := PositiveKernel.features hk
  have hn (x : X.V) : ‖v (j,x)‖ = ‖v (j,0)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [ip_square,Complex.ofReal_inj] using
      (show ⟪v (j,x),v (j,x)⟫_ℂ = ⟪v (j,0),v (j,0)⟫_ℂ from by
        simp only [hv,k,sub_self,X.diag])
  refine ⟨‖v (i,0)‖ * ‖v (j,0)‖,fun x => ?_⟩
  simpa only [hv,k,sub_zero,norm_mul,hu,one_mul,hn] using
    norm_inner_le_norm (𝕜 := ℂ) (v (i,0)) (v (j,x))
end GaussianActivation.Boson

namespace GaussianActivation.Boson.Receiver
open MeasureTheory Filter Topology Fixed
open scoped InnerProductSpace ComplexConjugate

abbrev Phase := Point × Point

def osc (r s : ℝ) := Complex.exp ((r : ℂ) + s*Complex.I)
def size (x : Phase) := sq x.1 + sq x.2
def area (x y : Phase) := dotR x.1 y.2 - dotR x.2 y.1
def cocycle (x y : Phase) := osc 0 (area x y)
def move (a b : Point) : Phase := (0,b-a)
def weight (a b : Point) (x : Phase) := osc (-size x/2) (-dotR (a+b) x.1)
def base (x : Phase) := Real.exp (-size x/2)
def normalizer := ((Real.pi:ℂ)^2)⁻¹

lemma osc_mul (r s t u : ℝ) : osc r s * osc t u = osc (r+t) (s+u) := by
  rw [osc,osc,osc,← Complex.exp_add,Complex.ofReal_add,Complex.ofReal_add]
  congr 1
  ring
lemma osc_star (r s : ℝ) : conj (osc r s) = osc r (-s) := by
  simp [osc,← Complex.exp_conj]
@[simp] lemma osc_norm (r s : ℝ) : ‖osc r s‖ = Real.exp r := by
  simp [osc,Complex.norm_exp]
lemma osc_real (r : ℝ) : osc r 0 = (Real.exp r:ℂ) := by simp [osc]
@[simp] lemma weight_norm (a b : Point) (x : Phase) : ‖weight a b x‖ = base x := osc_norm _ _
@[simp] lemma cocycle_norm (x y : Phase) : ‖cocycle x y‖ = 1 := by simp [cocycle]
@[simp] lemma cocycle_zero (x : Phase) : cocycle 0 x = 1 := by
  simp [cocycle,area,dotR,osc]
@[simp] lemma cocycle_self (x : Phase) : cocycle x x = 1 := by
  simp [cocycle,area,dotR_comm x.1,osc]

@[fun_prop] lemma weight_cont (a b : Point) : Continuous (weight a b) := by
  unfold weight osc size sq dotR
  fun_prop
@[fun_prop] lemma base_cont : Continuous base := by
  unfold base size sq
  fun_prop
@[fun_prop] lemma cocycle_cont : Continuous (fun v : Phase × Phase => cocycle v.1 v.2) := by
  unfold cocycle osc area dotR
  fun_prop

lemma base_integrable : Integrable base := by
  let g := Fourier.gaussian (1/2) 0 0
  have hi : Integrable g := Fourier.integrable (by norm_num) _ _
  have he : base = fun v : Phase => ‖g v.1 * g v.2‖ := by
    funext v
    unfold base size g Fourier.gaussian
    rw [← Complex.exp_add,Complex.norm_exp]
    congr 1
    push_cast
    simp
    ring
  rw [he,Measure.volume_eq_prod]
  exact (hi.mul_prod hi).norm

lemma weight_integrable (a b : Point) : Integrable (weight a b) :=
  base_integrable.mono' (weight_cont a b).aestronglyMeasurable
    (.of_forall fun x => (weight_norm a b x).le)

lemma normalizer_conj : conj normalizer = normalizer := by simp [normalizer]
lemma cancel : normalizer * (Real.pi:ℂ)^2 = 1 :=
  inv_mul_cancel₀ (by exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))

def window (v x : Phase) := osc (-size x) (area x v)

lemma window_sep (v x : Phase) :
    window v x =
      Fourier.gaussian 1 Complex.I v.2 x.1 * Fourier.gaussian 1 (-Complex.I) v.1 x.2 := by
  simp only [window,osc,size,area,Fourier.gaussian,← Complex.exp_add,
    dotR_comm x.1 v.2,dotR_comm x.2 v.1]
  congr 1
  push_cast
  ring

lemma window_eval (v : Phase) :
    ∫ x, window v x = (Real.pi:ℂ)^2 * osc (-size v/4) 0 := by
  simp_rw [window_sep]
  rw [Measure.volume_eq_prod,integral_prod_mul,Fourier.integral (by norm_num),
    Fourier.integral (by norm_num),mul_mul_mul_comm,← Complex.exp_add,neg_sq,Complex.I_sq]
  simp only [osc,size,Complex.ofReal_one,div_one,Complex.ofReal_zero,zero_mul,
    add_zero,pow_two]
  congr 2
  push_cast
  ring

end GaussianActivation.Boson.Receiver
end
