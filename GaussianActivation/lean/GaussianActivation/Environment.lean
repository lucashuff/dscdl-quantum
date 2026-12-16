module

public import GaussianActivation.PrivateZero

@[expose] public section
noncomputable section
namespace GaussianActivation.Private
open Matrix Fixed Variance Variance.Channel
open scoped ComplexOrder MatrixOrder

/-- Finite Radon–Nikodym lemma for a subchannel, including nonminimal
Kraus lists. It is a direct consequence of two Gram isometries. -/
theorem dominated {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
    (R : Matrix I L ℂ) {P : Mat L} (hp : P.PosSemidef) (hq : (Rᴴ*R-P).PosSemidef) :
    ∃ M : Mat I, Effect M ∧ Rᴴ * M * R = P := by
  obtain ⟨S,hs⟩ := factor hp
  obtain ⟨T,ht⟩ := factor hq
  obtain ⟨F⟩ := Frame.exists_of_positive (posSemidef_conjTranspose_mul_self R)
  have hu := lift_gram F.full F.gram.symm
  let U := R * F.Y
  have hu₁ : Uᴴ * U = 1 := hu.1
  have hu₂ : Uᴴ * R = F.X := by
    calc
      _ = Uᴴ * (U * F.X) := congrArg (Uᴴ * ·) hu.2.symm
      _ = F.X := by rw [← Matrix.mul_assoc,hu₁,Matrix.one_mul]
  let C : Matrix (L ⊕ L) L ℂ := Matrix.of (Sum.elim S T)
  have hc : Cᴴ * C = F.Xᴴ * F.X := by
    rw [F.gram]
    have hr : Cᴴ * C = Sᴴ * S + Tᴴ * T := by
      ext i j
      simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply]
      rfl
    rw [hr,← hs,← ht,add_sub_cancel]
  have hC := (lift_gram F.full hc).2
  have hS : S * F.Y * F.X = S := by
    exact congrArg (fun m : Matrix (L ⊕ L) L ℂ => m.submatrix Sum.inl id) hC
  let B := F.Y * Uᴴ
  have hB : S * B * R = S := by
    unfold B
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hu₂,← Matrix.mul_assoc,hS]
  have hI : Bᴴ * (Rᴴ*R) * B = U * Uᴴ := by
    rw [← Matrix.mul_assoc Bᴴ Rᴴ R,← conjTranspose_mul R B,Matrix.mul_assoc (R*B)ᴴ R B]
    have hr : R * B = U * Uᴴ := (Matrix.mul_assoc ..).symm
    rw [hr,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ,hu₁,Matrix.one_mul]
  have hres : (1-U*Uᴴ).PosSemidef := by
    have h := residual_identity hu₁ (1 : Mat I)
    rw [Matrix.mul_one,conjTranspose_conjTranspose,conjTranspose_one,Matrix.one_mul] at h
    rw [eq_sub_of_add_eq' h |>.symm]
    exact posSemidef_conjTranspose_mul_self _
  refine ⟨Bᴴ * P * B,⟨hp.conjTranspose_mul_mul_same B,?_⟩,?_⟩
  · have h := hres.add (hq.conjTranspose_mul_mul_same B)
    rw [Matrix.mul_sub,Matrix.sub_mul,hI,sub_add_sub_cancel] at h
    exact h
  · rw [hs]
    calc
      _ = (S*B*R)ᴴ * (S*B*R) := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hB]

section Choi
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def stack (K : I → Matrix B A ℂ) : Matrix I (A × B) ℂ :=
  Matrix.of fun i j => K i j.2 j.1

omit [Fintype A] [Fintype B] in
lemma stack_gram (K : I → Matrix B A ℂ) : (stack K)ᴴ * stack K = choi K := rfl

def ofMap [DecidableEq B] (Φ : Heis A B) : Mat (A × B) :=
  Matrix.of fun i j => Φ (single i.2 j.2 1) i.1 j.1

omit [Fintype A] in
lemma map_choi [DecidableEq B] (K : I → Matrix B A ℂ) : ofMap (pull K) = choi K := by
  ext ⟨a,b⟩ ⟨d,e⟩
  simp only [ofMap,Matrix.of_apply,pull_choi]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single e]
    · rw [Matrix.single_apply_same,one_mul]
    · intro u _ hu
      simp [single,Ne.symm hu]
    · simp
  · intro u _ hu
    simp [single,Ne.symm hu]
  · simp

theorem Kraus.choi_pos [DecidableEq B] {Φ : Heis A B} (h : Kraus Φ) :
    (ofMap Φ).PosSemidef := by
  obtain ⟨I,_,K,rfl⟩ := h
  rw [map_choi,← stack_gram]
  exact posSemidef_conjTranspose_mul_self _

def forget (M : Mat (A × B)) : Mat A := Matrix.of fun i j => ∑ b, M (i,b) (j,b)

omit [Fintype A] in
lemma forget_choi [DecidableEq B] (K : I → Matrix B A ℂ) :
    forget (choi K) = pull K 1 := by
  ext i j
  rw [forget,Matrix.of_apply,choi_tp,pull_apply]
  simp only [Matrix.mul_one]

omit [Fintype A] in
lemma pull_eq {J : Type} [Fintype J] (K : I → Matrix B A ℂ)
    (U : J → Matrix B A ℂ) (Φ : Heis A B) [DecidableEq B] (h : Kraus Φ)
    (he : choi K = choi U + ofMap Φ) : pull K - pull U = Φ := by
  obtain ⟨L,_,V,rfl⟩ := h
  rw [map_choi] at he
  apply LinearMap.ext
  intro T
  ext a b
  simp only [LinearMap.sub_apply,Matrix.sub_apply,pull_choi,he,Matrix.add_apply,mul_add,
    Finset.sum_add_distrib,add_sub_cancel_left]

end Choi
end GaussianActivation.Private

namespace GaussianActivation.Private
open Matrix Variance Variance.Channel
open scoped ComplexOrder MatrixOrder

def complement (D : Device) (b : D.B) : Matrix D.I D.A ℂ :=
  Matrix.of fun i a => D.K i b a

lemma complement_action (D : Device) (M : Mat D.I) :
    pull (complement D) M = forget ((stack D.K)ᴴ * M * stack D.K) := by
  ext i j
  rw [pull_apply,Matrix.sum_apply]
  rfl

/-- Every binary CP split arises by an actual effect on the original
environment and conversely. Full Kraus rank is not needed. -/
theorem side_iff (D : Device) (T : Mat D.A) :
    Side (pull D.K) T ↔ ∃ M, Effect M ∧ pull (complement D) M = T := by
  constructor
  · rintro ⟨Ψ,⟨h1,h2⟩,rfl⟩
    have he : ofMap (pull D.K - Ψ) = (stack D.K)ᴴ * stack D.K - ofMap Ψ := by
      rw [stack_gram,← map_choi]
      rfl
    obtain ⟨M,hm,hM⟩ := dominated (stack D.K) h1.choi_pos (he ▸ h2.choi_pos)
    refine ⟨M,hm,?_⟩
    obtain ⟨I,_,K,rfl⟩ := h1
    rw [complement_action,hM,map_choi,forget_choi]
  rintro ⟨M,hm,rfl⟩
  let R := stack D.K
  obtain ⟨U,hU⟩ := realize (hm.1.conjTranspose_mul_mul_same R)
  obtain ⟨V,hV⟩ := realize (hm.2.conjTranspose_mul_mul_same R)
  refine ⟨pull U,⟨.pullback _,?_⟩,?_⟩
  · have he : choi D.K = choi U + ofMap (pull V) := by
      rw [map_choi,hU,hV,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,add_sub_cancel,stack_gram]
    rw [pull_eq _ _ _ (.pullback V) he]
    exact .pullback _
  · rw [complement_action,← forget_choi,hU]

theorem simulate_on_environment {D : Device} {t : Bool} (h : D.Extend t)
    {T : D.Obs} (ht : Effect T) :
    ∃ M, Effect M ∧ pull (complement D) M = pull D.K T :=
  (side_iff D _).mp (simulate h ht)

end GaussianActivation.Private
end
