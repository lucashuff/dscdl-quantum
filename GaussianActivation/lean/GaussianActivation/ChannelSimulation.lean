module

public import GaussianActivation.PrivateUniversal

@[expose] public section
noncomputable section
namespace GaussianActivation.Private
open Fixed Matrix Variance Variance.Channel
open scoped MatrixOrder ComplexOrder

section Comparison
variable {I J L B : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype B]

/-- Align two purifications on their common span, completing the
orthogonal complement by a separate, physically unused Kraus block. -/
theorem align [DecidableEq I] {R : Matrix I L ℂ} {S : Matrix J L ℂ}
    (h : Sᴴ * S = Rᴴ * R) :
    ∃ (U : Matrix J I ℂ) (P : Mat I), Uᴴ * U + Pᴴ * P = 1 ∧ U * R = S ∧ P * R = 0 := by
  obtain ⟨F⟩ := Frame.exists_of_positive (posSemidef_conjTranspose_mul_self R)
  let X := R * F.Y
  let Y := S * F.Y
  have hx : Xᴴ * X = 1 ∧ X * F.X = R := lift_gram F.full F.gram.symm
  have hy : Yᴴ * Y = 1 ∧ Y * F.X = S := lift_gram F.full (h.trans F.gram.symm)
  have hr : Xᴴ * R = F.X := by
    exact (congrArg (Xᴴ * ·) hx.2.symm).trans (by rw [← Matrix.mul_assoc,hx.1,Matrix.one_mul])
  refine ⟨Y * Xᴴ,residual X 1,?_,?_,?_⟩
  · have he := residual_identity hx.1 (1 : Mat I)
    rw [Matrix.mul_one,conjTranspose_one,Matrix.one_mul,conjTranspose_conjTranspose] at he
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Yᴴ,hy.1,Matrix.one_mul,he]
  · rw [Matrix.mul_assoc,hr,hy.2]
  · rw [Fixed.residual,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hr,hx.2,sub_self]

/-- Rows of a joint purification with the first receiver moved to the
input label. -/
def rearrange {A : Type} (Z : Matrix J (A × B × B) ℂ) : Matrix (J × B) (A × B) ℂ :=
  Matrix.of fun u v => Z u.1 (v.1,v.2,u.2)

def simulator [DecidableEq B] (b₀ : B) (U : Matrix (J × B) I ℂ)
    (P : Mat I) : J ⊕ I → Matrix B I ℂ
  | .inl j => Matrix.of (fun b i => U (j,b) i)
  | .inr k => Matrix.of (fun b i => if b = b₀ then P k i else 0)

theorem simulator_tp [DecidableEq B] [DecidableEq I] (b₀ : B)
    {U : Matrix (J × B) I ℂ} {P : Mat I} (h : Uᴴ * U + Pᴴ * P = 1) :
    ∑ k, (simulator b₀ U P k)ᴴ * simulator b₀ U P k = 1 := by
  ext i j
  rw [← h]
  simp only [Matrix.sum_apply,Fintype.sum_sum_type,Matrix.add_apply,Matrix.mul_apply,
    conjTranspose_apply,simulator,Matrix.of_apply,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

omit [Fintype L] [Fintype B] in
theorem simulator_gram [DecidableEq B] (b₀ : B) (R : Matrix I L ℂ) (U : Matrix (J × B) I ℂ)
    {P : Mat I} (h : P * R = 0) (a d : L) (b e : B) :
    ∑ k, star ((simulator b₀ U P k * R) b a) * (simulator b₀ U P k * R) e d =
      ∑ j, star ((U * R) (j,b) a) * (U * R) (j,e) d := by
  have hz (k : I) (u : B) (l : L) : (simulator b₀ U P (.inr k) * R) u l = 0 := by
    by_cases hu : u = b₀
    · subst u
      simpa only [Matrix.mul_apply,simulator,of_apply,ite_true,Matrix.zero_apply] using
        congrArg (fun m : Matrix I L ℂ => m k l) h
    · simp [simulator,Matrix.mul_apply,hu]
  simp only [Fintype.sum_sum_type,hz,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

end Comparison

theorem receiver_nonempty (D : Device) : Nonempty D.B := by
  by_contra! he
  obtain ⟨a⟩ := D.na
  have h := choi_tp D.K a a
  rw [D.tp,Matrix.one_apply_eq] at h
  simp at h

end GaussianActivation.Private

namespace GaussianActivation.Private
open Matrix Variance Variance.Channel
open scoped MatrixOrder ComplexOrder

/-- A single CPTP map on the actual complement, for every input and all
receiver observables at once. The transpose appears precisely for t=true. -/
theorem channel_simulation {D : Device} {t : Bool} (h : D.Extend t) :
    ∃ (T : (D.A × D.B × D.B) ⊕ D.I → Matrix D.B D.I ℂ),
      (∑ j, (T j)ᴴ * T j = 1) ∧
      ∀ M, pull (complement D) (pull T M) = pull D.K (if t then Mᵀ else M) := by
  obtain ⟨J,hJ,hl,hr⟩ := h
  obtain ⟨Z,hZ⟩ := factor hJ
  let S := rearrange Z
  let R := stack D.K
  have he : Sᴴ * S = Rᴴ * R := by
    ext ⟨a,b⟩ ⟨d,e⟩
    change (Sᴴ * S) (a,b) (d,e) = choi D.K (a,b) (d,e)
    rw [← hl,hZ]
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  obtain ⟨U,P,hp,hu,h0⟩ := align he
  obtain ⟨b₀⟩ := receiver_nonempty D
  let T := simulator b₀ U P
  refine ⟨T,simulator_tp _ hp,?_⟩
  have hstep (a d : D.A) (i j : D.B) :
      choi (fun k : D.B × ((D.A × D.B × D.B) ⊕ D.I) => T k.2 * complement D k.1)
        (a,i) (d,j) = partner (choi D.K) t a d i j := by
    rw [← hr,hZ]
    unfold choi
    rw [of_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ k, star ((T k * R) i (a,b)) * (T k * R) j (d,b)) = _
    rw [simulator_gram b₀ R U h0,hu]
    rfl
  intro M
  change ((pull (complement D)).comp (pull T)) M = _
  rw [serial]
  ext a d
  rw [pull_choi,pull_choi]
  simp only [hstep]
  cases t
  · rfl
  · rw [Finset.sum_comm]
    rfl
end GaussianActivation.Private

namespace GaussianActivation
open Matrix Private Variance.Channel

theorem Circuit.compatible {S : Alphabet} {D : Device} {b : ℕ} {c : ℝ} {t : Bool}
    (h : Circuit S D b c) (he : ∀ D c, S D c → D.Extend t) : D.Extend t := by
  induction h with
  | one ha => exact he _ _ ha
  | tensor _ _ ih ik => exact ih.prod ik
  | reps _ _ ih => exact ih.power _

set_option maxHeartbeats 600000 in
theorem Gaussian.complement_simulates_transpose {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (h : N.CP) (hp : N.PPT)
    {D : Device} {b : ℕ} {c : ℝ} (hd : Circuit N.withHelper D b c) :
    ∃ T : (D.A × D.B × D.B) ⊕ D.I → Matrix D.B D.I ℂ,
      (∑ j, (T j)ᴴ * T j = 1) ∧
      ∀ M, pull (complement D) (pull T M) = pull D.K Mᵀ :=
  by
    have he : D.Extend true :=
      hd.compatible (parallel_extension (N.transpose_extension h hp) Fixed.all_extend)
    obtain ⟨T,hT,hM⟩ := channel_simulation he
    exact ⟨T,hT,fun M => hM M⟩

end GaussianActivation
end
