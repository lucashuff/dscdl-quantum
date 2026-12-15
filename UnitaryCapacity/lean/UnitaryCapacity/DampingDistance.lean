module

public import UnitaryCapacity.DiamondResult
public import UnitaryCapacity.Amplitude

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact distance of amplitude damping to the identity, including
both endpoints. For the general two-parameter distance see Pereira and
Pirandola (2021), Eqs. 39–40. Here the upper bound uses only a difference
of two channels and the lower bound uses an excited input. -/
namespace UnitaryCapacity.DampingDistance
open Operators Channel Distance Spectral Stationary Exchange
open Choi TraceNorm Diamond DiamondResult Amplitude
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem difference {A E F G : Type} [Fintype A] [DecidableEq A]
    [Fintype E] [Fintype F] [Fintype G] {K : E → Matrix A A ℂ}
    {U : Matrix A A ℂ} {L : F → Matrix A A ℂ} {M : G → Matrix A A ℂ}
    {p : ℝ} (hp : 0 ≤ p) (hL : ∑ i,(L i)ᴴ*L i=1) (hM : ∑ i,(M i)ᴴ*M i=1)
    (he : ∀ X,recv K X - U*X*Uᴴ = (p:ℂ) • (recv L X-recv M X)) :
    diamondAtMost K U p := by
  rw [Primal.distance hp]
  intro R _ _ X W
  have hu : amplify (conjugate U) R X=W*X*Wᴴ := by
    simp [conjugate,amplified,recv,amp,W]
  have hx : amplify (recvL K-conjugate U) R X =
      (p:ℂ) • amplify (recvL L-recvL M) R X := by
    ext i j
    unfold amplify
    rw [Matrix.of_apply,Matrix.smul_apply,Matrix.of_apply,LinearMap.sub_apply,
      LinearMap.sub_apply,action]
    exact congrArg (fun Y : Matrix A A ℂ => Y i.1 j.1)
      (he (Matrix.of fun a b => X (a,i.2) (b,j.2)))
  rw [← hu,← Diamond.linear,hx,Diamond.scale hp]
  exact (mul_le_mul_of_nonneg_left (Diamond.two hL hM R X) hp).trans_eq (by ring)

def flip (_ : Unit) := Z

def pinched (q : ℝ) := Mixture.mix 1 flip q

theorem preserves {q : ℝ} (hl : 0 ≤ q) (hr : q ≤ 1) :
    ∑ i,(pinched q i)ᴴ*pinched q i=1 := by
  apply Mixture.preserves (by simp) _ hl hr
  simp [flip,sign_adj,sign_unit]

theorem formula {q : ℝ} (hl : 0 ≤ q) (hr : q ≤ 1) (X : Sq) :
    recv (pinched q) X=block (X 0 0) (((1-2*q:ℝ):ℂ)*X 0 1)
      (((1-2*q:ℝ):ℂ)*X 1 0) (X 1 1) := by
  have hf : recv flip X=Z*X*Zᴴ := by simp [recv,flip]
  rw [pinched,Mixture.receiver 1 flip hl hr X,hf,sign_action,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [block] <;> ring

theorem parameter {p : ℝ} (hq : p ≤ 1) :
    ∃ q : ℝ,0 ≤ q ∧ q ≤ 1 ∧ p*(1-2*q)=1-Real.sqrt (1-p) := by
  let s := Real.sqrt (1-p)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 < 1+s := by positivity
  have he : s^2=1-p := Real.sq_sqrt (sub_nonneg.mpr hq)
  refine ⟨s/(2*(1+s)),by positivity,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*(1+s))).mpr
    linarith
  change p*(1-2*(s/(2*(1+s))))=1-s
  field_simp
  nlinarith

theorem upper {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) : diamondAtMost (K p) 1 p := by
  obtain ⟨q,h₁,h₂,he⟩ := parameter hq
  have he' : (p:ℂ)*((1-2*q:ℝ):ℂ)=1-(Real.sqrt (1-p):ℂ) := by
    rw [← Complex.ofReal_mul,he,Complex.ofReal_sub,Complex.ofReal_one]
  push_cast at he'
  refine difference hp (tp zero_le_one (le_refl 1)) (preserves h₁ h₂) ?_
  intro X
  rw [receiver hp hq,receiver zero_le_one (le_refl _),formula h₁ h₂,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [block]
  all_goals
    first | ring1 | linear_combination (X 0 1)*he' | linear_combination (X 1 0)*he'

theorem lower {p δ : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hδ : diamondAtMost (K p) 1 δ) : p ≤ δ := by
  have hw : Z.IsHermitian := sign_adj
  have hn : ‖Z‖=1 :=
    CStarRing.norm_of_mem_unitary (show Z ∈ _root_.unitary Sq from
      ⟨by change Zᴴ*Z=1;rw [sign_adj,sign_unit],
       by change Z*Zᴴ=1;rw [sign_adj,sign_unit]⟩)
  have h := hδ.1 Z
  rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,hn,mul_one] at h
  have ht := (expectation_abs (valid zero_le_one (le_refl 1)) (normalized 1)
    ((dual_self (K p) hw).sub hw)).trans h
  have hr := (Complex.re_le_norm _).trans ht
  rw [Matrix.trace_mul_comm,Matrix.sub_mul,trace_sub,← trace_dual,acts hp hq] at hr
  norm_num [Z,block,Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.mul_apply,
    state,diagR] at hr
  linarith

theorem sharp {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    halfDistance (recvL (K p)) 1=p := by
  have hu : (1 : Sq)ᴴ*1=1 := by simp
  have hδ := (bounds (tp hp hq) hu).1
  exact le_antisymm ((exact_test (tp hp hq) hu hp).mpr (upper hp hq))
    (lower hp hq ((exact_test (tp hp hq) hu hδ).mp le_rfl))

end UnitaryCapacity.DampingDistance

