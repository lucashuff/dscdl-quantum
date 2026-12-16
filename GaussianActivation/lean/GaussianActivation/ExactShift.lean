module

public import GaussianActivation.FourActions

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength.Setup
open Fixed Matrix Face
open scoped InnerProductSpace ComplexConjugate

variable {L J : Type} [Fintype L] [Fintype J] {κ w : ℝ} {hk : 0 < κ} {hw : 0 < w}
  {r : L → Point} {p : J → Point} (S : Setup hk hw r p) [Nonempty S.A.Idx]

def series (n : ℕ) (Λ : ℝ) (g : Point) (f : ℕ → L) (i : ℕ) :=
  (weight n Λ g ((z κ w)⁻¹ • act (D κ w) g) i:ℂ) • S.ket (f i)

@[simp] lemma series_zero (n : ℕ) (Λ : ℝ) (g : Point) (f : ℕ → L) :
    S.series n Λ g f 0 = S.ket (f 0) := by simp [series]

lemma series_norm (n : ℕ) (Λ : ℝ) (g : Point) (f : ℕ → L)
    (a : ℝ) (i : ℕ) (j k : J) (y : Point)
    (hf : r (f i) = scale (z κ w) n • positionAt g i)
    (hp : p k = scale (z κ w) n • y) :
    ‖S.trial.ev (S.test n a j k) (S.series n Λ g f i)‖ =
      factor i * growth n (rateAt Λ g ((z κ w)⁻¹ • act (D κ w) g) i +
        (a - sq (y-positionAt g i))) := by
  rw [series,Device.ev_vsmul,norm_rc,abs_of_pos (weight_pos _ _ _ _ _),
    S.test_norm _ _ _ _ _ _ _ hf hp,weight,mul_assoc,← growth_add]

/-- Finite bounded dyads with common coherent labels. The shift identity
uses equality of environment vectors, including their scalar phases. -/
def observe (n K : ℕ) (Λ : ℝ) (g x Y : Point) (f : ℕ → L) (a b c : J)
    (hf : ∀ i ≤ K, r (f i) = scale (z κ w) n • positionAt g i)
    (ha : p a = scale (z κ w) n • x)
    (hb : p b = scale (z κ w) n • Y)
    (hc : p c = scale (z κ w) n • (x+g-(z κ w)⁻¹ • act (D κ w) g)) :
    Dyad S.trial n K (S.series n Λ g f)
      (raw Λ g ((z κ w)⁻¹ • act (D κ w) g) x Y) := by
  let j := (z κ w)⁻¹ • act (D κ w) g
  refine ⟨S.test n (sq Y) a b,S.test n (sq Y + (sq (x-j)-sq x) - Λ) c b,?_,?_⟩
  · intro i hi
    have he : S.image (f (i+1),c) = S.image (f i,a) := by
      apply S.image_eq
      dsimp only [envList]
      rw [hf (i+1) hi,hc,hf i hi.le,ha,env_scale,env_scale,slide (z_range hk hw).1]
    rw [series,series,Device.ev_vsmul,Device.ev_vsmul,test_star,test_star,
      S.test_ev _ _ _ _ _ _ _ (hf _ hi) hc,S.test_ev _ _ _ _ _ _ _ (hf _ hi.le) ha,he,
      smul_smul,smul_smul,smul_smul]
    rw [mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,weight_step]
  · intro i hi t
    cases t <;> rw [select]
    · exact S.series_norm n Λ g f _ _ _ _ _ (hf i hi) hb
    · exact S.series_norm n Λ g f _ _ _ _ _ (hf i hi) hb
    · rw [test_star]
      exact S.series_norm n Λ g f _ _ _ _ _ (hf i hi) ha
    · rw [test_star]
      exact S.series_norm n Λ g f _ _ _ _ _ (hf i hi) hc

end GaussianActivation.Strength.Setup
end
