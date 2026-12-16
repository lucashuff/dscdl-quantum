module

public import GaussianActivation.StateShorting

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

def fold : (A × B × B) →ₗ[ℝ] A × B :=
  (LinearMap.fst ℝ A (B × B)).prod
    (((LinearMap.id : B →ₗ[ℝ] B).coprod LinearMap.id).comp (LinearMap.snd ℝ A (B × B)))

/-- Keep the sender and replace the receiver principal block by a
joint block with opposite CCR on the last factor. -/
def joint (W : Cross B) : Form (A × B × B) :=
  (S.H.pull fold).plus
    (((S.receiver.block S.receiver.flip W).minus
      (S.receiver.pull (LinearMap.id.coprod LinearMap.id))).pull (LinearMap.snd ℝ A (B × B)))

lemma joint_entry (W : Cross B) (a c : A) (x u y v : B) :
    S.joint W (a,x,u) (c,y,v) =
      S.H (a,x+u) (c,y+v) + (S.receiver.block S.receiver.flip W (x,u) (y,v) -
        S.receiver (x+u) (y+v)) := rfl

theorem joint_positive_of_coupled {U : A →ₗ[ℝ] E} {M : B →ₗ[ℝ] E}
    (h : S.Shortens U M) {W : Cross B} (hw : Coupled M S.receiver W true) :
    (S.joint W).Positive := by
  let K := (S.receiver.block S.receiver.flip W).minus ((Form.vacuum E).pull (jointGain M))
  have hk : K.Positive := hw
  have he (a c : A) (x u y v : B) :
      S.joint W (a,x,u) (c,y,v) =
        (Form.vacuum E) (U a + M (x+u)) (U c + M (y+v)) + K (x,u) (y,v) := by
    rw [joint_entry,h.1]
    simp only [K,Form.minus_apply,Form.pull_apply,jointGain_apply,map_add]
    change _ = ⟪_,_⟫_ℂ + (_ - ⟪_,_⟫_ℂ)
    ring
  rintro ⟨a,x,u⟩ ⟨c,y,v⟩
  rw [he,he,he,Complex.add_im,Complex.add_re,Complex.add_re]
  linarith only [(Form.vacuum_positive E) (U a + M (x+u)) (U c + M (y+v)),hk (x,u) (y,v)]

/-- A real joint cross block exists even if the sender Gram matrix
is singular. No change of the original covariance is required. -/
theorem joint_positive [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] :
    ∃ W, (S.joint W).Positive := by
  obtain ⟨U,M,h⟩ := S.shortens
  obtain ⟨hp,ht⟩ := S.auxiliary_tests h
  obtain ⟨W,hw⟩ := (S.auxiliary M).transpose_coupling hp ht
  rw [S.auxiliary_C] at hw
  exact ⟨W,S.joint_positive_of_coupled h hw⟩

lemma joint_im (W : Cross B) (a c : A) (x u y v : B) :
    (S.joint W (a,x,u) (c,y,v)).im =
      (⟪a,c⟫_ℂ).im + (⟪x,y⟫_ℂ).im + (⟪v,u⟫_ℂ).im := by
  simp only [joint_entry,Form.block_apply,Form.flip_apply,Complex.add_im,Complex.sub_im,
    Complex.ofReal_im,S.canonical,S.receiver_im]
  ring

lemma joint_left (W : Cross B) (a c : A) (x y : B) :
    S.joint W (a,x,0) (c,y,0) = S.H (a,x) (c,y) := by
  simp [joint_entry,Form.block_apply,Form.flip_apply]

lemma joint_right (W : Cross B) (a : A) (x : B) :
    S.joint W (a,0,x) (a,0,x) = S.H (a,x) (a,x) := by
  simp [joint_entry,Form.block_apply,Form.flip_apply]

end PPTState

end GaussianActivation.OneWay
end
