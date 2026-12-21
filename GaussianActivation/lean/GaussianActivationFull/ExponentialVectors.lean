module

public import GaussianActivationFull.UniversalCapacity

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Occupations
open Boson.PositiveKernel GaussianActivation.Oscillator.Fock Williamson
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)

def expVec (x : A) := C.fock.symm (coherent x)

lemma fock_exponential (x : A) : C.fock (expVec C x) = coherent x := C.fock.apply_symm_apply _

lemma scaled_exp (x : A) : gaussian x • expVec C x = C.ket (C.test x) := by
  apply C.fock.injective
  rw [C.fock_ket,map_smul,fock_exponential]

lemma homogeneous (v : C.Space) (n : ℕ)
    (h : ∀ (x : A) (c : ℂ), ⟪v,expVec C (c • x)⟫_ℂ = c^n * ⟪v,expVec C x⟫_ℂ)
    (j : ℕ) : C.level j v = if n = j then v else 0 := by
  have hv (l) (hl : l ≠ n) : C.fock v l = 0 := by
    apply ext_power
    intro x
    let g (i : ℕ) := ⟪C.fock v i,power x i⟫_ℂ - if i=n then ⟪v,expVec C x⟫_ℂ else 0
    have hh : g l = 0 := by
      apply coefficients_unique g _ l
      intro t _
      have ha := lp.hasSum_inner (𝕜 := ℂ) (C.fock v) (C.fock (expVec C ((t:ℂ) • x)))
      rw [C.fock.inner_map_map,h] at ha
      have hb := hasSum_ite_eq n ((t:ℂ)^n * ⟪v,expVec C x⟫_ℂ)
      have hc := ha.sub hb
      rw [sub_self] at hc
      convert hc using 1
      funext i
      rw [fock_exponential,coherent_apply,power_scale,inner_smul_right]
      unfold g
      by_cases hi : i = n <;> simp [hi,mul_sub]
    simp only [g,ite_eq_right hl,sub_zero] at hh
    rw [inner_zero_right]
    exact ip_flip hh
  apply C.fock.injective
  apply lp.ext
  funext k
  rw [C.level_eval]
  by_cases he : n = j
  · subst j
    rw [ite_eq_left rfl]
    split
    · rfl
    exact (hv _ (by assumption)).symm
  rw [ite_eq_right he,map_zero]
  split
  · subst k; exact hv _ (Ne.symm he)
  rfl

end Occupations

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Occupations
open Boson.PositiveKernel GaussianActivation.Oscillator.Fock Williamson
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)

lemma passive (f : A ≃ B) (h : ∀ x y, ⟪f x,f y⟫_ℂ = ⟪x,y⟫_ℂ) :
    ∃ V : C.Space ≃ₗᵢ[ℂ] D.Space,
      ∀ x : A, V (expVec C x) = expVec D (f x) := by
  have hn (x) : gaussian (f x) = gaussian x := by
    rw [Chart.gaussian_ip,Chart.gaussian_ip]
    change Complex.exp (-⟪f x,f x⟫_ℂ / 2) = _
    rw [h]; rfl
  have hp (x y) : ⟪D.ket (D.test (f x)),D.ket (D.test (f y))⟫_ℂ =
      ⟪C.ket (C.test x),C.ket (C.test y)⟫_ℂ := by
    rw [← scaled_exp,← scaled_exp,← scaled_exp,← scaled_exp,
      inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,hn,hn]
    simp only [expVec,LinearIsometryEquiv.inner_map_map,coherent_inner,h]
  obtain ⟨T,ht⟩ := PositiveKernel.isometry (g := C.gram)
    (fun a : Unit × X.V => D.ket (D.test (f (C.test.symm a.2)))) (by
      intro a b
      rw [hp,C.test.apply_symm_apply,C.test.apply_symm_apply]
      exact ray_ip _ _)
  have hu (x) : T (C.ket (C.test x)) = D.ket (D.test (f x)) := by
    simpa only [Chart.ket,C.test.symm_apply_apply] using ht ((),C.test x)
  have hs : Function.Surjective T := by
    intro y
    apply D.by_kets (p := fun z => z ∈ LinearMap.range T.toLinearMap)
      T.isometry.isClosedEmbedding.isClosed_range (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c) _ y
    intro x
    obtain ⟨u,rfl⟩ := D.test.surjective x
    obtain ⟨v,rfl⟩ := f.surjective u
    exact ⟨_,hu v⟩
  refine ⟨LinearIsometryEquiv.ofSurjective T hs,fun x => ?_⟩
  have he := hu x
  rw [← scaled_exp,← scaled_exp,map_smul,hn] at he
  exact smul_right_injective _ (Complex.exp_ne_zero _) he

lemma change_basis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : HilbertBasis I ℂ H) (e : I ≃ J) :
    ∃ b : HilbertBasis J ℂ H, ∀ j, b j = a (e.symm j) := by
  have ho : Orthonormal ℂ (fun j => a (e.symm j)) :=
    a.orthonormal.comp _ e.symm.injective
  have hs : (Submodule.span ℂ (Set.range fun j => a (e.symm j)))ᗮ = ⊥ := by
    rw [show Set.range (fun j => a (e.symm j)) = Set.range a from
      e.symm.surjective.range_comp _]
    refine eq_bot_iff.mpr fun x hx => ?_
    change x = 0
    apply Operation.basis_eq a
    intro i
    rw [inner_zero_right]
    exact (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot ho hs,by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; intro j; rfl⟩

end Occupations

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Occupations
open Boson.PositiveKernel GaussianActivation.Oscillator.Fock Williamson
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)

lemma tensor_exponential (a : HilbertBasis I ℂ C.Space)
    (u : C.Space) (v : D.Space) (x : WithLp 2 (A × B)) :
    ⟪C.vector D a u v,expVec (C.prod D) x⟫_ℂ =
      ⟪u,expVec C x.ofLp.1⟫_ℂ * ⟪v,expVec D x.ofLp.2⟫_ℂ := by
  have hx : gaussian x = gaussian x.ofLp.1 * gaussian x.ofLp.2 := by
    rw [Chart.gaussian_ip,Chart.gaussian_ip,Chart.gaussian_ip,← Complex.exp_add]
    change Complex.exp (-⟪x,x⟫_ℂ / 2) =
      Complex.exp (-⟪x.ofLp.1,x.ofLp.1⟫_ℂ / 2 + -⟪x.ofLp.2,x.ofLp.2⟫_ℂ / 2)
    rw [WithLp.prod_inner_apply,neg_add,add_div]
  apply mul_left_cancel₀ (show gaussian x ≠ 0 from Complex.exp_ne_zero _)
  rw [← inner_smul_right,scaled_exp,hx,mul_mul_mul_comm,← inner_smul_right,← inner_smul_right,
    scaled_exp,scaled_exp,← C.vector_inner D a]
  change ⟪_,(C.prod D).ket (C.test x.ofLp.1,D.test x.ofLp.2)⟫_ℂ = _
  rw [Chart.vector,Chart.vector,← C.tensor_ket,(C.tensor D a).symm_apply_apply]

def mono (z : ℂ) (k : ℕ) := z^k / (Real.sqrt k.factorial:ℂ)

lemma one_coeff (C : Chart X ℂ) (k : ℕ) (z : ℂ) :
    ⟪Thermal.numbers C k,expVec C z⟫_ℂ = mono z k := by
  rw [Thermal.number_eq,Thermal.occupation,expVec,LinearIsometryEquiv.inner_map_map,
    lp.inner_single_left,coherent_apply]
  have hx : power z k = z^k • power (1:ℂ) k := by
    simpa only [smul_eq_mul,mul_one] using power_scale (1:ℂ) z k
  have hy : power z k = mono z k • Thermal.ray k := by
    rw [hx,Thermal.ray,mono,div_eq_mul_inv,mul_smul,
      inv_smul_smul₀ (by positivity : (Real.sqrt k.factorial:ℂ) ≠ 0)]
  rw [hy,inner_smul_right,Thermal.ray_one,mul_one]

end Occupations

end GaussianActivation.Oscillator

end
