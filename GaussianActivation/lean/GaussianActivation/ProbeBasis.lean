module

public import GaussianActivation.JointFlags

@[expose] public section
noncomputable section
namespace GaussianActivation.WaveSpace
open Matrix MeasureTheory Schmidt Fixed
open scoped InnerProductSpace ComplexConjugate

variable {J F G : Type} [Fintype J]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def combine (r : J → ℂ) (x : J → F) := ∑ j, r j • x j

omit [CompleteSpace F] in
lemma combine_ip (r s : J → ℂ) (x y : J → F) :
    ⟪combine r x,combine s y⟫_ℂ =
      ∑ i, ∑ j, conj (r i) * (s j * ⟪x i,y j⟫_ℂ) := by
  rw [combine,combine,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,mul_left_comm]

lemma pair_combine (r : J → ℂ) (x : J → Scalar) (v : F) :
    pair (combine r x) v = combine r (fun j => pair (x j) v) := by
  apply select_ext
  intro a
  simp only [combine,select_pair,inner_sum,inner_smul_right,map_sum,map_smul,
    Finset.sum_smul,mul_smul]

lemma select_combine (r : J → ℂ) (x : J → Scalar) (v : Vec F) :
    select (combine r x) v = combine (fun j => conj (r j)) (fun j => select (x j) v) := by
  apply ext_inner_left ℂ
  intro a
  rw [select_ip,pair_combine]
  simp only [combine,sum_inner,inner_sum,inner_smul_left,inner_smul_right,select_ip]

omit [CompleteSpace F] in
lemma combine_gram (r s : J → ℂ) (x y : J → F) (X Y : J → G)
    (h : ∀ i j, ⟪x i,y j⟫_ℂ = ⟪X i,Y j⟫_ℂ) :
    ⟪combine r x,combine s y⟫_ℂ = ⟪combine r X,combine s Y⟫_ℂ := by
  simp only [combine_ip,h]

omit [CompleteSpace F] in
lemma combine_swap (r s : J → ℂ) (x y : J → F) (X Y : J → G)
    (h : ∀ i j, ⟪x j,y i⟫_ℂ = ⟪X i,Y j⟫_ℂ) :
    ⟪combine (fun j => conj (s j)) x,combine (fun j => conj (r j)) y⟫_ℂ =
      ⟪combine r X,combine s Y⟫_ℂ := by
  rw [combine_ip,combine_ip,Finset.sum_comm]
  simp only [Complex.conj_conj,h,mul_left_comm]

variable {p : J → Point} (U : Frame (probes p))
def basisReal (u : U.Idx) := combine (fun j => U.Y j u) (fun j => realKet (p j))
def basisConj (u : U.Idx) := combine (fun j => conj (U.Y j u)) (fun j => realKet (p j))

lemma basisReal_on : ON (basisReal U) := by
  intro i j
  rw [basisReal,basisReal,combine_ip,← U.norm_Y,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,conjTranspose_apply,probes,of_apply,realKet_gram,
    Complex.star_def,Finset.mul_sum,mul_comm]

lemma basisConj_on : ON (basisConj U) := by
  intro i j
  have h := congrArg conj (basisReal_on U i j)
  simpa only [basisConj,basisReal,combine_ip,realKet_gram,map_sum,map_mul,
    Complex.conj_ofReal,Matrix.one_apply,apply_ite,map_one,map_zero] using h

lemma select_basis (x y : J → G) (v w : Vec F) (i j : U.Idx)
    (h : ∀ k l, ⟪x k,y l⟫_ℂ =
      ⟪select (realKet (p k)) v,select (realKet (p l)) w⟫_ℂ) :
    ⟪combine (fun k => conj (U.Y k i)) x, combine (fun k => conj (U.Y k j)) y⟫_ℂ =
      ⟪select (basisReal U i) v,select (basisReal U j) w⟫_ℂ := by
  unfold basisReal
  rw [select_combine,select_combine]
  exact combine_gram _ _ _ _ _ _ h

lemma select_transpose (x y : J → G) (v w : Vec F) (i j : U.Idx)
    (h : ∀ k l, ⟪x l,y k⟫_ℂ =
      ⟪select (realKet (p k)) v,select (realKet (p l)) w⟫_ℂ) :
    ⟪combine (fun k => conj (U.Y k j)) x, combine (fun k => conj (U.Y k i)) y⟫_ℂ =
      ⟪select (basisConj U i) v,select (basisConj U j) w⟫_ℂ := by
  unfold basisConj
  rw [select_combine,select_combine]
  simp only [Complex.conj_conj]
  exact combine_swap _ _ _ _ _ _ h

end GaussianActivation.WaveSpace
end
