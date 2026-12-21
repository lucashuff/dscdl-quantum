module

public import GaussianActivationFull.PositionBasis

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

lemma conjugate_ket (b : HilbertBasis (Fin n → ℕ) ℂ C.Space)
    (hb : ∀ k x, ⟪b k,C.ket (C.test x)⟫_ℂ =
        gaussian x * ∏ i, mono (Complex.I * e.repr x i) (k i)) (x : A) :
    mirror b (C.ket (C.test x)) = C.ket (C.test (-reflectMomentum e x)) := by
  apply b.repr.injective
  apply Tensor.ext
  intro k
  rw [mirror_repr,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hb,hb]
  have hn : gaussian (-reflectMomentum e x) = conj (gaussian x) := by
    rw [Chart.gaussian_ip,Chart.gaussian_ip]
    change Complex.exp (-⟪-reflectMomentum e x,-reflectMomentum e x⟫_ℂ / 2) =
      conj (Complex.exp (-⟪x,x⟫_ℂ / 2))
    rw [← Complex.exp_conj,inner_neg_left,inner_neg_right,neg_neg,reflect_inner,ip_square]
    simp [show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
  simp [hn,mono,reflect_coord]

lemma adjoint_weyl (x : X.V) (v : C.Space) :
    (C.weyl.W x).toContinuousLinearMap.adjoint v = C.weyl.W (-x) v := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,weyl_adjoint C.weyl C.law]
  simp

lemma conjugate_phase (x y : A) :
    conj (X.phase (C.test (-reflectMomentum e y)) (-C.test x)) =
      X.phase (C.test y) (C.test (reflectMomentum e x)) := by
  rw [← map_neg,C.ccr,C.ccr,phase,phase,inner_neg_left,inner_neg_right,neg_neg,
    ← Complex.exp_conj]
  have hh : ⟪reflectMomentum e y,x⟫_ℂ = ⟪reflectMomentum e x,y⟫_ℂ := by
    simpa only [reflect_twice] using reflect_inner e y (reflectMomentum e x)
  rw [hh,← inner_conj_symm (𝕜 := ℂ) (reflectMomentum e x) y,Complex.conj_im]
  simp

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

lemma transpose_action (b : HilbertBasis (Fin n → ℕ) ℂ C.Space)
    (hb : ∀ k x, ⟪b k,C.ket (C.test x)⟫_ℂ =
        gaussian x * ∏ i, mono (Complex.I * e.repr x i) (k i)) (x : A) :
    flip b (C.weyl.W (C.test x)).toContinuousLinearMap =
      (C.weyl.W (C.test (reflectMomentum e x))).toContinuousLinearMap := by
  let U := flip b (C.weyl.W (C.test x)).toContinuousLinearMap
  let V := (C.weyl.W (C.test (reflectMomentum e x))).toContinuousLinearMap
  apply ContinuousLinearMap.ext
  refine C.by_kets (p := fun u => U u = V u) (isClosed_eq U.continuous V.continuous)
    (by simp) (by intro a c ha hc; rw [map_add,map_add,ha,hc])
    (by intro z a ha; rw [map_smul,map_smul,ha]) ?_
  intro y
  obtain ⟨y,rfl⟩ := C.test.surjective y
  change mirror b ((C.weyl.W (C.test x)).toContinuousLinearMap.adjoint
    (mirror b (C.ket (C.test y)))) =
    C.weyl.W (C.test (reflectMomentum e x)) (C.ket (C.test y))
  rw [adjoint_weyl,conjugate_ket C e b hb,C.weyl_ket,mirror_scale,conjugate_phase,
    ← map_neg,← map_add,conjugate_ket C e b hb,reflect_add,reflect_neg,reflect_neg,reflect_twice,
    neg_add,neg_neg,neg_neg,map_add,C.weyl_ket]

theorem transpose_characteristic :
    ∃ b : HilbertBasis (Fin n → ℕ) ℂ C.Space,
      (∀ k j, C.level j (b k) = if ∑ i, k i = j then b k else 0) ∧
      ∀ ρ x, C.symbol (trans b ρ) (C.test x) = C.symbol ρ (C.test (reflectMomentum e x)) := by
  obtain ⟨b,hb,ht⟩ := position_basis C e
  refine ⟨b,ht,fun ρ x => ?_⟩
  exact (trans_eval _ _ _).trans (congrArg ρ.val (transpose_action C e b hb x))

end Occupations

end GaussianActivation.Oscillator

end
