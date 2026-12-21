module

public import GaussianActivationFull.NoiseSplitting

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


theorem trace_class_iff (D : Op H) : FiniteTrace (modulus D) ↔ ∃! ρ : Trace H, operator ρ = D := by
  constructor
  · intro h
    obtain ⟨I,v,hv⟩ := (positive_trace_class _).mp ⟨modulus_positive D,h⟩
    obtain ⟨U,V,hU,hV,hu,hv'⟩ := polar D
    have he : operator (left U (dyad v v)) = D := by rw [operator_left,hv,hu]
    exact ⟨_,he,fun σ hσ => operator_injective (hσ.trans he.symm)⟩
  rintro ⟨ρ,rfl,_⟩
  obtain ⟨σ,hσ,_⟩ := trace_modulus ρ
  rw [← hσ]; exact finite_trace σ

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


open Boson.PositiveKernel

namespace Operation
variable (S : Operation H K)

omit [CompleteSpace K] in
theorem contraction (ρ : Trace H) : ‖S.T ρ‖ ≤ ‖ρ‖ := by
  obtain ⟨I,u,v,h,hu,hv⟩ := balanced ρ
  let a : Bool → Tensor I H := fun i => if i then v else u
  obtain ⟨J,w,hw⟩ := S.cp (fun i j => dyad (a i) (a j)) ⟨I,a,fun _ _ => rfl⟩
  have hb (i) : ‖w i‖^2 ≤ ‖a i‖^2 := by
    have he := S.bound _ (show Positive (dyad (a i) (a i)) from ⟨I,_,rfl⟩)
    simp only [hw,tr_dyad,ip_square,Complex.ofReal_re] at he
    exact he
  have hl : ‖w false‖^2 ≤ ‖ρ‖ := (hb false).trans hu
  have hr : ‖w true‖^2 ≤ ‖ρ‖ := (hb true).trans hv
  rw [h]
  change traceNorm (S.T (dyad (a false) (a true))) ≤ _
  dsimp only at hw
  rw [hw,← h]
  exact (traceNorm_dyad _ _).trans (by nlinarith [sq_nonneg (‖w false‖ - ‖w true‖)])

def bounded : Trace H →L[ℂ] Trace K :=
  S.T.mkContinuous 1 fun ρ => (S.contraction ρ).trans_eq (one_mul _).symm

omit [CompleteSpace K] in
/-- The normal adjoint is uniquely specified by all predual pairings. -/
theorem adjoint_exists (B : Op K) : ∃! A : Op H, ∀ ρ : Trace H, (S.T ρ).val B = ρ.val A := by
  obtain ⟨A,hA⟩ := complex_dual ((atOp B).comp S.bounded)
  refine ⟨A,hA,fun D hd => ?_⟩
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [← pure_eval,← pure_eval,← hd,← hA]
  rfl

def adj : Op K →ₗ[ℂ] Op H where
  toFun B := (S.adjoint_exists B).choose
  map_add' A B := by
    apply Eq.symm
    apply (S.adjoint_exists _).unique _ (S.adjoint_exists _).choose_spec.1
    intro ρ
    rw [map_add,map_add,(S.adjoint_exists A).choose_spec.1 ρ,(S.adjoint_exists B).choose_spec.1 ρ]
  map_smul' c A := by
    apply Eq.symm
    apply (S.adjoint_exists _).unique _ (S.adjoint_exists _).choose_spec.1
    intro ρ
    rw [map_smul,map_smul,(S.adjoint_exists A).choose_spec.1 ρ]
    rfl

omit [CompleteSpace K] in
lemma adj_eval (ρ : Trace H) (B : Op K) : (S.T ρ).val B = ρ.val (S.adj B) :=
  (S.adjoint_exists B).choose_spec.1 ρ

omit [CompleteSpace K] in
theorem determined (R : Operation H K) (he : ∀ u v, S.T (pure u v) = R.T (pure u v)) : S = R := by
  have h (B) : S.adj B = R.adj B := by
    ext v
    apply ext_inner_left ℂ
    intro u
    rw [← pure_eval,← pure_eval,← adj_eval,← adj_eval,he]
  have : S.T = R.T := by
    ext ρ : 1
    exact Subtype.ext (LinearMap.ext fun B => by rw [adj_eval,adj_eval,h])
  cases S
  cases R
  congr

end Operation

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder

variable {I J L H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype L]


open Boson.PositiveKernel

namespace Operation
variable (S : Operation H K)

def kernel (x y : H × K) := (S.T (pure x.1 y.1)).val (rankOne ℂ x.2 y.2)

omit [CompleteSpace H] [CompleteSpace K] in
theorem kernel_positive : PositiveKernel S.kernel := by
  intro L _ x
  obtain ⟨J,w,hw⟩ := S.cp (fun i j => pure (x i).1 (x j).1)
    ⟨Unit,fun i => incl () (x i).1,fun i j => rfl⟩
  let v (i) := amplify J (innerSL ℂ (x i).2) (w i)
  have he (i j : L) : S.kernel (x i) (x j) = ⟪v i,v j⟫_ℂ := by
    unfold kernel
    dsimp only at hw
    rw [hw]
    change ⟪w i,amplify J (rankOne ℂ (x i).2 (x j).2) (w j)⟫_ℂ = _
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro k
    change ⟪w i k,rankOne ℂ (x i).2 (x j).2 (w j k)⟫_ℂ =
      ⟪⟪(x i).2,w i k⟫_ℂ,⟪(x j).2,w j k⟫_ℂ⟫_ℂ
    rw [rankOne_apply,inner_smul_right,RCLike.inner_apply,inner_conj_symm]
  simp_rw [he]
  exact positive_kernel (D := 1) ContinuousLinearMap.isPositive_one v

theorem factor_kernel {α : Type} (g : α → α → ℂ) (hg : PositiveKernel g) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
      (_ : CompleteSpace F) (q : α → F), (∀ a b, ⟪q a,q b⟫_ℂ = g a b) ∧
      ∀ x y : F, (∀ a, ⟪q a,x⟫_ℂ = ⟪q a,y⟫_ℂ) → x = y := by
  let : Fact (PositiveKernel g) := ⟨hg⟩
  exact ⟨Hilbert g,_,_,inferInstance,ray g,fun a b => ray_ip a b,ray_ext⟩

omit [CompleteSpace H] in
theorem vectors : ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : CompleteSpace F) (q : K → H →ₗ[ℂ] F), ∀ (u v : H) (e f : K),
    ⟪q e u,q f v⟫_ℂ = ⟪f,operator (S.T (pure u v)) e⟫_ℂ := by
  obtain ⟨F,_,_,_,r,hr,he⟩ := factor_kernel _ S.kernel_positive
  let q : K → H →ₗ[ℂ] F := fun e => {
    toFun := fun v => r (v,e)
    map_add' := fun v w => by
      apply he
      intro x
      rw [inner_add_right,hr,hr,hr]
      simp only [kernel,pure,map_add,dyad_add]
      rfl
    map_smul' := fun z v => by
      apply he
      intro x
      change _ = ⟪_,z • _⟫_ℂ
      rw [inner_smul_right,hr,hr]
      simp only [kernel,pure,map_smul,dyad_scale]
      rfl }
  refine ⟨F,_,_,inferInstance,q,fun u v e f => ?_⟩
  rw [matrix_element]
  exact hr (u,e) (v,f)

end Operation

end GaussianActivation.Oscillator

end
