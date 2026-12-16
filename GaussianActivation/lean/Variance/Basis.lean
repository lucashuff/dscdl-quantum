module

public import Variance.RandomCode
public import Variance.States
public import Variance.Typical

@[expose] public section

noncomputable section
namespace Variance.Basis
open Matrix Entropy RandomCode States
open scoped ComplexOrder

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    {K : I → Matrix B A ℂ} {Q : Op I} {ρ : Op A}

def rotate (Q : Op I) (K : I → Matrix B A ℂ) (j : I) : Matrix B A ℂ :=
  ∑ i, Q j i • K i

omit [Fintype A] [Fintype B] in
lemma orthogonal [DecidableEq I] (hQ : Qᴴ * Q = 1) (T : I → I → Op A) :
    ∑ j, ∑ i, ∑ k, (star (Q j i) * Q j k) • T i k = ∑ i, T i i := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have hi (k : I) : ∑ j, star (Q j i)*Q j k = if i = k then 1 else 0 := by
    change (Qᴴ * Q) i k = _
    rw [hQ,Matrix.one_apply]
  simp only [← Finset.sum_smul,hi,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

omit [Fintype A] in
lemma rotate_pull [DecidableEq I] (hQ : Qᴴ * Q = 1) (K : I → Matrix B A ℂ) :
    Channel.pull (rotate Q K) = Channel.pull K := by
  ext T : 1
  simp only [Channel.pull_apply,rotate,conjTranspose_sum,conjTranspose_smul,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  refine Eq.trans ?_ (orthogonal hQ (fun i k => (K i)ᴴ * T * K k))
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    congrArg (fun z : ℂ => z • ((K i)ᴴ * T * K k)) (mul_comm _ _)

omit [Fintype B] in
lemma rotate_push [DecidableEq I] (hQ : Qᴴ * Q = 1) (K : I → Matrix B A ℂ) (ρ : Op A) :
    Local.push (rotate Q K) ρ = Local.push K ρ := by
  simp only [Local.push,rotate,conjTranspose_sum,conjTranspose_smul,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  exact orthogonal hQ (fun i k => K k * ρ * (K i)ᴴ)

omit [Fintype B] [Fintype A] in
lemma rotate_env (Q : Op I) (K : I → Matrix B A ℂ) (b : B) :
    environment (rotate Q K) b = Q * environment K b := by
  ext i j
  simp only [environment,of_apply,rotate,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply]

lemma environment_state (Q : Op I) (K : I → Matrix B A ℂ) (ρ : Op A) :
    Local.push (environment (rotate Q K)) ρ =
      Q * Local.push (environment K) ρ * Qᴴ := by
  simp only [Local.push,rotate_env,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_assoc]

omit [Fintype B] in
lemma receiver_matrix (K : I → Matrix B A ℂ) (F : Op A) :
    let T := flat (fun i => K i * F)
    T * Tᴴ = Local.push K (F * Fᴴ) := by
  dsimp only
  rw [state_identity]
  simp only [Local.push,conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype I] in
lemma complementary_matrix (K : I → Matrix B A ℂ) (F : Op A) :
    reduced (fun i => K i * F) = (Local.push (environment K) (F * Fᴴ))ᵀ := by
  ext e f
  rw [reduced,of_apply,trace_mul_comm,conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc (K f) F Fᴴ]
  simp only [trace,Matrix.diag_apply,Local.push,Matrix.transpose_apply,Matrix.sum_apply,
    Matrix.mul_apply,conjTranspose_apply,environment,of_apply]

lemma square_factor [DecidableEq A] (h : ρ.PosSemidef) :
    ∃ F : Op A, F * Fᴴ = ρ ∧ Fᴴ * F = Entropy.diag h.1.eigenvalues := by
  let s := fun i => Real.sqrt (h.1.eigenvalues i)
  have he : Entropy.diag s * Entropy.diag s = Entropy.diag h.1.eigenvalues := by
    simp only [s,Entropy.diag,diagonal_mul_diagonal,← Complex.ofReal_mul,
      Real.mul_self_sqrt (h.eigenvalues_nonneg _)]
  refine ⟨U h.1 * Entropy.diag s,?_,?_⟩
  · rw [conjTranspose_mul,diag_star,← Matrix.mul_assoc,Matrix.mul_assoc _ (Entropy.diag s) (Entropy.diag s),he]
    exact spectral_id h.1
  · rw [conjTranspose_mul,diag_star,Matrix.mul_assoc,cancel_left,he]

lemma unit_sum [DecidableEq A] (h : ρ.PosSemidef) (hρ : tr ρ = 1) :
    ∑ i, h.1.eigenvalues i = 1 := (tr_eig h.1).symm.trans hρ

variable [DecidableEq A] [DecidableEq B] [DecidableEq I]

/-- A weighted input eigenbasis, receiver eigenbasis, and an equivalent
Kraus list diagonalizing the environment state. -/
theorem spectral_data (hK : ∑ i, (K i)ᴴ * K i = 1) (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) :
    ∃ (H : I → Matrix B A ℂ) (F : Op A) (V : Op B) (a : A → ℝ) (b : B → ℝ) (c : I → ℝ),
      Channel.pull H = Channel.pull K ∧ (∑ i, (H i)ᴴ * H i = 1) ∧
      (∑ x, a x = 1) ∧ Fᴴ * F = Entropy.diag a ∧
      (∀ y, 0 ≤ b y) ∧ (∑ y, b y = 1) ∧ Vᴴ * V = 1 ∧
      (let T := flat (fun i => H i * F)
       T * Tᴴ = V * Entropy.diag b * Vᴴ) ∧
      (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ reduced (fun i => H i * F) = Entropy.diag c ∧
      information K ρ hp = Typical.entropy b - Typical.entropy c := by
  let hB := push_psd K hp
  let hC := push_psd (environment K) hp
  let Q := (U hC.1)ᴴ
  have hQ : Qᴴ * Q = 1 := by rw [show Q = (U hC.1)ᴴ by rfl,
    conjTranspose_conjTranspose,unit_right]
  have hu := rotate_pull hQ K
  obtain ⟨F,hF,hF'⟩ := square_factor hp
  have ht : tr ρ = 1 := by rw [tr,hρ,Complex.one_re]
  refine ⟨rotate Q K,F,U hB.1,hp.1.eigenvalues,hB.1.eigenvalues,hC.1.eigenvalues,
    hu,?_,unit_sum hp ht,hF',hB.eigenvalues_nonneg,?_,unit_left hB.1,?_,
    hC.eigenvalues_nonneg,?_,?_,rfl⟩
  · have hh := Channel.pull_one K hK
    rw [← hu,Channel.pull_apply] at hh
    simpa only [Matrix.mul_one] using hh
  · exact unit_sum hB ((Local.preserves hK ρ).trans ht)
  · dsimp only
    rw [receiver_matrix,hF,rotate_push hQ]
    exact (spectral_id hB.1).symm
  · exact unit_sum hC ((Local.preserves (env_preserves hK) ρ).trans ht)
  · rw [complementary_matrix,hF,environment_state]
    dsimp only [Q]
    rw [conjTranspose_conjTranspose,eig_rotate hC.1,Entropy.diag,
      Matrix.diagonal_transpose]

end Variance.Basis
end
