module

public import UnitaryCapacity.Generation

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Transport a finite bound on all preparations back through an
output rotation and an arbitrary change of Kraus representation. -/
namespace UnitaryCapacity.BellRotation
open Channel Exchange Coding Distance
open scoped ComplexOrder

variable {A B M E F G : Type} [Fintype A] [Fintype B] [Fintype M]
    [Fintype E] [Fintype F] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq M]

omit [DecidableEq A] in
theorem receiver {K : E → Matrix B A ℂ} {L : F → Matrix B A ℂ}
    {U : Matrix B B ℂ} (hu' : U*Uᴴ=1) (he : recv (rotate U K)=recv L)
    (D : G → Matrix M B ℂ) (X : Matrix (A × M) (A × M) ℂ) :
    recv (amp D M) (recv (amp K M) X)=
      recv (amp (fun j => D j*U) M) (recv (amp L M) X) := by
  rw [← amplified_eq he M]
  simp only [recv,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  have h : amp (fun j => D j*U) M j * amp (rotate U K) M e=amp D M j*amp K M e := by
    simp only [amp,rotate,← Matrix.mul_kronecker_mul,Matrix.mul_one]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U,hu',Matrix.one_mul]
  have expand (R : Matrix (M × M) (B × M) ℂ) (S : Matrix (B × M) (A × M) ℂ) :
      R*(S*X*Sᴴ)*Rᴴ=R*S*X*(R*S)ᴴ := by
    simp only [Matrix.mul_assoc,conjTranspose_mul]
  rw [expand,expand,h]

theorem transfer [Nonempty M] {K : E → Matrix B A ℂ} {L : F → Matrix B A ℂ}
    {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (he : recv (rotate U K)=recv L) {q : ℝ}
    (hh : ∀ D : G → Matrix M B ℂ,(∑ j,(D j)ᴴ*D j=1) →
      ∀ T : Matrix A M ℂ,(T*Tᴴ).trace=1 →
        (∑ e,∑ j,Complex.normSq (D j*L e*T).trace) ≤ (Fintype.card M:ℝ)*q)
    (D : G → Matrix M B ℂ) (hd : ∑ j,(D j)ᴴ*D j=1)
    {X : Matrix (A × M) (A × M) ℂ} (hx : X.PosSemidef) (htr : X.trace=1) :
    (bell M*recv (amp D M) (recv (amp K M) X)).trace.re ≤ q := by
  rw [receiver hu' he]
  exact Generation.from_branch (hh _ (Coding.decode_rotation hu hd)) hx htr

end UnitaryCapacity.BellRotation
