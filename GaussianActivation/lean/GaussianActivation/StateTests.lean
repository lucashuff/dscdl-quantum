module

public import GaussianActivation.StateNecessity

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

variable {I J : Type} [Fintype I] [Fintype J] (e : I → A) (u : J → B)
    {f : A × B → ℂ}

/-- Supply exactly the prescribed CCR to a real covariance. Its
quadratic form, hence the entire displaced characteristic, is unchanged. -/
def withCCR (V : Form (A × B)) (t : Bool) : Form (A × B) :=
  V.evenPart.plus
    (((Form.vacuum A).pull (LinearMap.fst ℝ A B)).oddPart.plus
      (((if t then (Form.vacuum B).flip else Form.vacuum B).pull
        (LinearMap.snd ℝ A B)).oddPart))

lemma withCCR_diag (V : Form (A × B)) (t : Bool) (x : A × B) :
    withCCR V t x x = V x x := by
  simp [withCCR,Form.plus_apply,Form.even_apply,Form.odd_apply,V.real_self]

lemma withCCR_im (V : Form (A × B)) (t : Bool) (a c : A) (b e : B) :
    (withCCR V t (a,b) (c,e)).im =
      (⟪a,c⟫_ℂ).im + (if t then (⟪e,b⟫_ℂ).im else (⟪b,e⟫_ℂ).im) := by
  cases t <;> simp [withCCR,Form.plus_apply,Form.even_apply,Form.odd_apply,
    Form.pull_apply,Form.flip_apply] <;> rfl

/-- A Gaussian characteristic that passes both normalized matrix tests.
The transpose is on the receiver only. -/
def GaussianPPT (f : A × B → ℂ) : Prop :=
  (∃ V d, f = characteristic V d) ∧
  State ((modes e).prod (modes u)) f ∧
  State ((modes e).prod (modes u).opp) (fun x => f (x.1,-x.2))

theorem physical_test (V : Form (A × B)) (d : (A × B) →ₗ[ℝ] ℝ)
    (h : PositiveState ((modes e).prod (modes u)) (characteristic (V := A × B) V d)) :
    (withCCR V false).Positive := by
  refine uncertainty (withCCR V false) d h (fun x => x) ?_ ?_
  · intro x y
    change characteristic V d (y-x) = _
    rw [characteristic,characteristic,withCCR_diag]
  rintro ⟨a,b⟩ ⟨c,z⟩
  change Complex.exp (skew (Form.vacuum A) a c) * Complex.exp (skew (Form.vacuum B) b z) = _
  rw [← Complex.exp_add,skew_im,skew_im,skew_im,withCCR_im]
  simp only [Bool.false_eq_true,ite_false,Complex.ofReal_add,add_mul]
  rfl

theorem transpose_test (V : Form (A × B)) (d : (A × B) →ₗ[ℝ] ℝ)
    (h : PositiveState ((modes e).prod (modes u).opp)
      (fun x => characteristic V d (x.1,-x.2))) :
    (withCCR V true).Positive := by
  refine uncertainty (withCCR V true) d h (fun x => (x.1,-x.2)) ?_ ?_
  · rintro ⟨a,b⟩ ⟨c,z⟩
    change characteristic V d (c-a,-(-z - -b)) = characteristic _ d (c-a,z-b)
    rw [neg_sub_neg,neg_sub,characteristic,characteristic,withCCR_diag]
  rintro ⟨a,b⟩ ⟨c,z⟩
  change Complex.exp (skew (Form.vacuum A) a c) * Complex.exp (skew (Form.vacuum B) (-z) (-b)) = _
  rw [← Complex.exp_add,skew_im,skew_im,skew_im,withCCR_im]
  simp only [Form.neg_left,Form.neg_right,neg_neg,ite_true,Complex.ofReal_add,add_mul]
  rfl

theorem GaussianPPT.covariance (h : GaussianPPT e u f) :
    ∃ S : PPTState A B, S.pair = f := by
  obtain ⟨⟨V,d,rfl⟩,hp,ht⟩ := h
  have ha := physical_test e u V d hp.1
  have hb := transpose_test e u V d ht.1
  let S : PPTState A B := {
    H := withCCR V false
    d := d
    canonical a b c z := withCCR_im V false a c b z
    physical := ha
    ppt a b c z := by
      have hg := hb (a,b) (c,z)
      rw [withCCR_im,ite_eq_left rfl,← inner_conj_symm (𝕜 := ℂ) z b,Complex.conj_im,
        withCCR_diag,withCCR_diag] at hg
      rw [withCCR_diag,withCCR_diag,sub_eq_add_neg]
      exact hg }
  refine ⟨S,?_⟩
  funext x
  change characteristic (withCCR V false) d x = _
  rw [characteristic,characteristic,withCCR_diag]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

theorem gaussianPPT_iff : GaussianPPT e u f ↔ ∃ S : PPTState A B, S.pair = f := by
  refine ⟨GaussianPPT.covariance e u,?_⟩
  rintro ⟨S,rfl⟩
  obtain ⟨W,_,h⟩ := S.extension e u
  exact ⟨⟨S.H,S.d,rfl⟩,h.marginal,h.transposed⟩

theorem GaussianPPT.swap (h : GaussianPPT e u f) :
    GaussianPPT u e (fun x => f (x.2,x.1)) := by
  obtain ⟨S,rfl⟩ := h.covariance e u
  exact (gaussianPPT_iff u e).mpr ⟨S.swap,rfl⟩

end GaussianActivation.OneWay
end
