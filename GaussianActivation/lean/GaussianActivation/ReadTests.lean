module

public import GaussianActivation.Realization

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength.Setup
open Fixed Matrix
open scoped InnerProductSpace ComplexConjugate
variable {L J : Type} [Fintype L] [Fintype J] {κ w : ℝ} {hk : 0 < κ} {hw : 0 < w}
  {r : L → Point} {p : J → Point} (S : Setup hk hw r p) [Nonempty S.A.Idx]

abbrev ket (i : L) : S.trial.In := S.A.vec i
lemma ket_unit (i : L) : ‖S.ket i‖ = 1 := S.A.unit _ (by simp [input])
lemma probe_unit (j : J) : ‖S.probe j‖ = 1 := ip_norm (by rw [S.probe_ip,coherent_self]; norm_num)
lemma image_unit (ij : L × J) : ‖S.image ij‖ = 1 :=
  ip_norm (by rw [S.image_ip,coherent_self]; norm_num)

lemma image_eq (i j : L × J) (he : envList κ w r p i = envList κ w r p j) :
    S.image i = S.image j := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [S.image_ip,he,sub_self]

/-- Unweighted real dyad with its exact finite coefficient. -/
def test (n : ℕ) (a : ℝ) (j k : J) : S.trial.Obs :=
  (((growth n a / q0 (z κ w)) : ℝ) : ℂ) • dyad (S.probe j) (S.probe k)

lemma test_star (n : ℕ) (a : ℝ) (j k : J) : (S.test n a j k)ᴴ = S.test n a k j := by
  rw [test,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,dyad_star]; rfl

lemma test_ev (n : ℕ) (a : ℝ) (i : L) (j k : J) (b y : Point)
    (hi : r i = scale (z κ w) n • b) (hk' : p k = scale (z κ w) n • y) :
    S.trial.ev (S.test n a j k) (S.ket i) =
      (growth n (a - sq (y-b)) : ℂ) • pairKet (S.probe j) (S.image (i,k)) := by
  obtain ⟨hz,hu⟩ := z_range hk hw
  rw [test,Device.ev_smul,Device.dyad_ev,ket,S.action,pair_right_scale,smul_smul,hi,hk',
    ← Complex.ofReal_mul,scalar_action hz hu]

lemma test_norm (n : ℕ) (a : ℝ) (i : L) (j k : J) (b y : Point)
    (hi : r i = scale (z κ w) n • b) (hk' : p k = scale (z κ w) n • y) :
    ‖S.trial.ev (S.test n a j k) (S.ket i)‖ = growth n (a - sq (y-b)) := by
  rw [S.test_ev n a i j k b y hi hk',norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (growth_pos _ _),pair_unit (S.probe_unit _) (S.image_unit _),mul_one]

lemma leading_ip (b i : L) (j k : J) :
    ⟪S.trial.ev 1 (S.ket b),pairKet (S.probe j) (S.image (i,k))⟫_ℂ =
      ((amp (z κ w) (r b) (p j) *
        coherent (envList κ w r p (b,j)) (envList κ w r p (i,k)) : ℝ) : ℂ) := by
  rw [← inner_conj_symm,Device.contract_ip,ket,S.action,inner_smul_right,S.image_ip,
    map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.ofReal_mul,coherent_comm]

end GaussianActivation.Strength.Setup
end
