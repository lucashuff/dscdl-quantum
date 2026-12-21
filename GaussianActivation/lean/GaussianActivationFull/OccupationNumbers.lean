module

public import GaussianActivationFull.ExponentialVectors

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

theorem empty :
    ∃ b : HilbertBasis (Fin 0 → ℕ) ℂ (quadChart 0).Space, ∀ k x,
      ⟪b k,expVec (quadChart 0) x⟫_ℂ = 1 := by
  classical
  let D := quadChart 0
  let f := fun _ : Fin 0 → ℕ => D.ket 0
  have ho : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [ite_eq_left (Subsingleton.elim _ _)]
    exact D.ket_self 0
  have hs : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    change x = 0
    apply D.ext_kets
    intro i
    have hi : i = 0 := Subsingleton.elim (α := Quad 0) i 0
    rw [hi,inner_zero_right]
    exact (Submodule.mem_orthogonal _ x).mp hx _
      (Submodule.subset_span (Set.mem_range_self (fun _ => 0)))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho hs,fun k x => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot,Subsingleton.elim x 0]
  have he := scaled_exp D 0
  rw [gaussian_zero,one_smul,map_zero] at he
  change ⟪D.ket 0,expVec D 0⟫_ℂ = 1
  rw [he,D.ket_self]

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

theorem quad (n : ℕ) :
    ∃ b : HilbertBasis (Fin n → ℕ) ℂ (quadChart n).Space, ∀ k (x : Quad n),
      ⟪b k,expVec (quadChart n) x⟫_ℂ = ∏ i, mono (x i) (k i) := by
  induction n with
  | zero =>
    obtain ⟨b,h⟩ := empty
    exact ⟨b,fun k x => by rw [h,Fintype.prod_empty]⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    have hp (x y : Quad (n+1)) :
        ⟪splitModes n x,splitModes n y⟫_ℂ = ⟪x,y⟫_ℂ := by
      rw [WithLp.prod_inner_apply,PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]
      rfl
    obtain ⟨U,hU⟩ := passive (quadChart (n+1)) (oneChart.prod (quadChart n))
      (splitModes n).toEquiv hp
    let a := Thermal.numbers oneChart
    let F := oneChart.jointBasis (quadChart n) a b
    obtain ⟨c,hc⟩ := change_basis F (Fin.consEquiv (fun _ => ℕ))
    refine ⟨transport c U.symm,fun k x => ?_⟩
    rw [transport_apply,← U.inner_map_map,U.apply_symm_apply,hU,hc,Fin.consEquiv_symm_apply,
      Fin.prod_univ_succ]
    unfold F
    rw [Chart.jointBasis_apply,tensor_exponential,one_coeff,hb]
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

/-- Occupation-number basis with its coherent-vector normalization. -/
theorem basis (e : OrthonormalBasis (Fin n) ℂ A) :
    ∃ b : HilbertBasis (Fin n → ℕ) ℂ C.Space, ∀ k x,
      ⟪b k,expVec C x⟫_ℂ = ∏ i, mono (e.repr x i) (k i) := by
  obtain ⟨b,hb⟩ := quad n
  obtain ⟨U,hU⟩ := passive C (quadChart n) e.repr.toEquiv e.repr.inner_map_map
  refine ⟨transport b U.symm,fun k x => ?_⟩
  rw [transport_apply,← U.inner_map_map,U.apply_symm_apply,hU,hb]
  rfl

theorem occupation_basis (e : OrthonormalBasis (Fin n) ℂ A) :
    ∃ b : HilbertBasis (Fin n → ℕ) ℂ C.Space,
      (∀ k x, ⟪b k,C.ket (C.test x)⟫_ℂ = gaussian x * ∏ i, mono (e.repr x i) (k i)) ∧
      ∀ k j, C.level j (b k) = if ∑ i, k i = j then b k else 0 := by
  obtain ⟨b,hb⟩ := basis C e
  refine ⟨b,fun k x => ?_,fun k => homogeneous C (b k) (∑ i, k i) ?_⟩
  · rw [← scaled_exp,inner_smul_right,hb]
  intro x c
  rw [hb,hb,map_smul]
  simp only [PiLp.smul_apply,smul_eq_mul,mono,mul_pow,mul_div_assoc,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

end Occupations

end GaussianActivation.Oscillator

end
