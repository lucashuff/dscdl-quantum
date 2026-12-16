module

public import GaussianActivation.StateForms

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PPTState

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (S : PPTState A B)

def receiver := S.H.pull (LinearMap.inr ℝ A B)
lemma receiver_apply (x y : B) : S.receiver x y = S.H (0,x) (0,y) := rfl
lemma receiver_im (x y : B) : (S.receiver x y).im = (⟪x,y⟫_ℂ).im := by
  rw [receiver_apply,S.canonical,inner_zero_left,Complex.zero_im,zero_add]

/-- Decompose the joint form into a common Gram part and a residual
on the receiver. The residual for the reversed CCR has the same Gram part. -/
def Shortens (U : A →ₗ[ℝ] E) (M : B →ₗ[ℝ] E) : Prop :=
  (∀ a x c y, S.H (a,x) (c,y) =
    ⟪U a + M x,U c + M y⟫_ℂ + S.receiver x y - ⟪M x,M y⟫_ℂ) ∧
  ∀ x y, ∃ a c, U a + M x + Complex.I • (U c + M y) = 0

theorem shortens [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] :
    ∃ (U : A →ₗ[ℝ] Ket (Fin (Module.finrank ℝ (A × B)))) (M : B →ₗ[ℝ] _),
      S.Shortens U M := by
  obtain ⟨T,hT⟩ := finite_gram S.H S.physical
  let U := T.comp (LinearMap.inl ℝ A B)
  let V := T.comp (LinearMap.inr ℝ A B)
  have hs (a : A) (x : B) : T (a,x) = U a + V x := by
    change T (a,x) = T (a,0) + T (0,x)
    rw [← map_add]
    simp
  obtain ⟨M,hM,hc⟩ := projected U V
  have hN (a : A) (y : B) : ⟪U a,M y⟫_ℂ = ⟪U a,V y⟫_ℂ := by
    rw [← inner_conj_symm,hM,inner_conj_symm]
  refine ⟨U,M,?_,hc⟩
  intro a x c y
  have hr (b e : B) : S.receiver b e = ⟪V b,V e⟫_ℂ := (hT (0,b) (0,e)).symm
  rw [← hT,hs,hs,hr]
  simp only [inner_add_left,inner_add_right,hM,hN]
  ring

/-- An auxiliary channel used solely for the joint uncertainty test. -/
def auxiliary (M : B →ₗ[ℝ] E) : Gaussian E B where
  M := M
  Y := (S.receiver.minus ((Form.vacuum E).pull M)).evenPart
  realY _ _ := Complex.ofReal_im _
  d := 0

lemma auxiliary_Y (M : B →ₗ[ℝ] E) (x y : B) :
    ((S.auxiliary M).Y x y).re = (S.receiver x y).re - (⟪M x,M y⟫_ℂ).re := rfl

lemma auxiliary_C (M : B →ₗ[ℝ] E) : (S.auxiliary M).C = S.receiver := by
  have h (x y : B) : (S.auxiliary M).C x y = S.receiver x y := by
    apply Complex.ext
    · rw [Gaussian.C_re,S.auxiliary_Y,Gaussian.V_apply]
      exact sub_add_cancel _ _
    rw [Gaussian.C_im,S.receiver_im]
  have he {P Q : Form B} (e : ∀ x y, P x y = Q x y) : P = Q := by
    cases P
    cases Q
    congr 1
    exact funext fun x => funext (e x)
  exact he h

lemma cancelled {p q : E} (h : p + Complex.I • q = 0) :
    (⟪p,p⟫_ℂ).re + (⟪q,q⟫_ℂ).re = 2 * (⟪p,q⟫_ℂ).im := by
  have hp := eq_neg_of_add_eq_zero_left h
  rw [hp,inner_neg_left,inner_neg_right,neg_neg,inner_smul_left,inner_smul_right,
    inner_neg_left,inner_smul_left,Complex.conj_I]
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- The same minimizing coordinates work with either sign. -/
theorem auxiliary_tests {U : A →ₗ[ℝ] E} {M : B →ₗ[ℝ] E} (h : S.Shortens U M) :
    (S.auxiliary M).CP ∧ (S.auxiliary M).PPT := by
  rw [Gaussian.cp_iff,Gaussian.ppt_iff]
  constructor <;> intro x y <;> rw [auxiliary_Y,auxiliary_Y] <;>
    change 2 * (_ - (⟪M x,M y⟫_ℂ).im) ≤ _ <;>
    obtain ⟨a,c,hc⟩ := h.2 x y
  all_goals
    have hz := cancelled hc
    have h1 := S.physical (a,x) (c,y)
    have h2 := S.ppt a x c y
    have hi := S.canonical a x c y
    rw [h.1,Complex.sub_im,Complex.add_im,S.receiver_im] at hi
    rw [S.canonical] at h1
    simp only [h.1,Complex.sub_re,Complex.add_re] at h1 h2
    linarith only [hz,hi,h1,h2]

end PPTState

end GaussianActivation.OneWay
end
