module

public import GaussianActivationFull.StrongCapacity

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Occupations
open Williamson
variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (C : Chart X A) (e : OrthonormalBasis (Fin n) ℂ A)

lemma unit_basis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : HilbertBasis I ℂ H) (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ b : HilbertBasis I ℂ H, ∀ i, b i = z i • a i := by
  have ho : Orthonormal ℂ (fun i => z i • a i) := by
    exact ⟨fun i => by rw [norm_smul,hz,a.orthonormal.norm_eq_one,one_mul],
      fun i j hij => by dsimp only; rw [inner_smul_left,inner_smul_right,a.orthonormal.inner_eq_zero hij,
        mul_zero,mul_zero]⟩
  have hs : (Submodule.span ℂ (Set.range fun i => z i • a i))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    change x = 0
    apply Operation.basis_eq a
    intro i
    have hn : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have h := (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
    rw [inner_smul_left] at h
    rw [inner_zero_right]
    exact (mul_eq_zero.mp h).resolve_left (by simpa)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot ho hs,by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; intro j; rfl⟩

/-- Rephase each number vector to make position real and momentum
imaginary in the occupation basis. -/
theorem position_basis :
    ∃ b : HilbertBasis (Fin n → ℕ) ℂ C.Space,
      (∀ k x, ⟪b k,C.ket (C.test x)⟫_ℂ =
        gaussian x * ∏ i, mono (Complex.I * e.repr x i) (k i)) ∧
      ∀ k j, C.level j (b k) = if ∑ i, k i = j then b k else 0 := by
  obtain ⟨a,ha,hu⟩ := occupation_basis C e
  obtain ⟨b,hb⟩ := unit_basis a (fun k => (-Complex.I)^(∑ i, k i)) (by simp)
  refine ⟨b,fun k x => ?_,fun k j => ?_⟩
  · rw [hb,inner_smul_left,ha]
    simp only [mono,mul_pow,mul_div_assoc,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      map_pow,map_neg,Complex.conj_I,neg_neg]
    ring
  rw [hb,map_smul,hu]
  split <;> simp
end Occupations

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Occupations
open Williamson
variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (C : Chart X A) (e : OrthonormalBasis (Fin n) ℂ A)

def reflectMomentum (x : A) : A := e.repr.symm (WithLp.toLp 2 fun i => conj (e.repr x i))

lemma reflect_coord (x : A) (i : Fin n) :
    e.repr (reflectMomentum e x) i = conj (e.repr x i) := by
  rw [reflectMomentum,e.repr.apply_symm_apply]

lemma reflect_add (x y : A) :
    reflectMomentum e (x+y) = reflectMomentum e x + reflectMomentum e y := by
  apply e.repr.injective
  ext i
  simp only [reflect_coord,map_add,PiLp.add_apply]

lemma reflect_neg (x : A) : reflectMomentum e (-x) = - reflectMomentum e x := by
  apply e.repr.injective
  ext i
  simp only [reflect_coord,map_neg,PiLp.neg_apply]

lemma reflect_twice (x : A) : reflectMomentum e (reflectMomentum e x) = x := by
  apply e.repr.injective
  ext i
  simp only [reflect_coord,starRingEnd_self_apply]

lemma reflect_inner (x y : A) :
    ⟪reflectMomentum e x,reflectMomentum e y⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [← e.repr.inner_map_map,← e.repr.inner_map_map y x,PiLp.inner_apply,PiLp.inner_apply]
  simp [reflect_coord,RCLike.inner_apply,mul_comm]

lemma reflect_real (i : Fin n) (t : ℝ) :
    reflectMomentum e (t • e i) = t • e i := by
  apply e.repr.injective
  ext j
  rw [reflect_coord]
  rw [← Complex.coe_smul,map_smul]
  simp only [PiLp.smul_apply,OrthonormalBasis.repr_self,PiLp.single_apply,
    smul_eq_mul,map_mul,Complex.conj_ofReal]
  split <;> simp

lemma reflect_imaginary (i : Fin n) (t : ℝ) :
    reflectMomentum e (t • Complex.I • e i) = -(t • Complex.I • e i) := by
  apply e.repr.injective
  ext j
  rw [reflect_coord]
  rw [← Complex.coe_smul,map_smul]
  simp only [map_smul,PiLp.smul_apply,OrthonormalBasis.repr_self,PiLp.single_apply,
    smul_eq_mul,map_neg,PiLp.neg_apply,map_mul,Complex.conj_ofReal,Complex.conj_I]
  split <;> simp

end Occupations

end GaussianActivation.Oscillator

end
