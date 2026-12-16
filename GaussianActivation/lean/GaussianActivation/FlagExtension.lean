module

public import GaussianActivation.ProbeBasis

@[expose] public section
noncomputable section
namespace GaussianActivation.Flag
open Matrix WaveSpace
open scoped InnerProductSpace ComplexConjugate

variable {A B I E X L J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype E] [Fintype X]
  [Fintype L] [Fintype J] [DecidableEq A]

omit [Fintype L] in
lemma trace_choi {K : I → Matrix B A ℂ} (h : ∑ i, (K i)ᴴ * K i = 1)
    (Z : Matrix A L ℂ) (a d : L) :
    ∑ i, choi (fun j => K j * Z) (a,i) (d,i) = (Zᴴ * Z) a d := by
  rw [choi_tp]
  simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_sum]
  simp only [← Matrix.mul_assoc,← Matrix.sum_mul,h,Matrix.mul_one]

lemma extend_choi {G : Mat L} (U : Frame G)
    (K' : I → Matrix B U.Idx ℂ)
    (h : Compatible (choi (fun j => K' j * U.X)) true) : Compatible (choi K') true := by
  have he := h.prep U.Y
  rw [← prep_choi] at he
  simpa only [Matrix.mul_assoc,U.full,Matrix.mul_one] using he

variable {G : Mat L} {P : Mat J} (F : Frame G) (U : Frame P)
  (D : Flag F.Idx U.Idx E X) [Nonempty F.Idx] [DecidableEq E] [DecidableEq X]

def retained (a : L) (i : U.Idx) : Ket D.device.I :=
  WithLp.toLp 2 (fun j => (D.K j * F.X) (some i) a)

lemma retained_ip (a d : L) (i j : U.Idx) :
    choi (fun k => D.K k * F.X) (a,some i) (d,some j) =
      ⟪retained F U D a i,retained F U D d j⟫_ℂ := by
  rw [ip_eq]
  rfl

omit [Nonempty F.Idx] [DecidableEq E] [DecidableEq X] in
lemma separated (a d : L) (i : U.Idx) :
    choi (fun k => D.K k * F.X) (a,some i) (d,none) = 0 ∧
    choi (fun k => D.K k * F.X) (a,none) (d,some i) = 0 := by
  simp [choi,Fintype.sum_sum_type,K,Matrix.mul_apply]

lemma combination (a : L) (k : J) (e : D.device.I) :
    D.device.contract (F.vec a) (keep (U.vec k)) e =
      ∑ i, conj (U.X i k) * (retained F U D a i) e := by
  change (∑ b : Option U.Idx, star (keep (U.vec k) b) * (D.K e *ᵥ (F.vec a).ofLp) b) = _
  rw [Fintype.sum_option]
  simp only [keep,star_zero,zero_mul,zero_add,Complex.star_def]
  rfl

lemma retained_eq (a : L) (i : U.Idx) :
    retained F U D a i = combine (fun k => conj (U.Y k i))
      (fun k => D.device.contract (F.vec a) (keep (U.vec k))) := by
  ext e
  simp only [combine,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    combination,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hv (j : U.Idx) : ∑ k, conj (U.Y k i) * conj (U.X j k) = (1 : Mat U.Idx) j i := by
    have ht := congrArg (fun Z : Mat U.Idx => conj (Z j i)) U.full
    simpa only [Matrix.mul_apply,map_sum,map_mul,Matrix.one_apply,apply_ite,
      map_one,map_zero,mul_comm] using ht
  simp only [← mul_assoc,← Finset.sum_mul,hv,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end GaussianActivation.Flag

namespace GaussianActivation.Fixed.Setup
open Matrix Schmidt WaveSpace
open scoped InnerProductSpace ComplexConjugate

variable {L J : Type} [Fintype L] [Fintype J] {w : ℝ}
  {hw : 0 < w} {r : L → Point} {p : J → Point} (S : Setup hw r p) [Nonempty S.A.Idx]

def dilation (hw : 0 < w) (r : L → Point) (a : L) :=
  state (ratio_range hw).1 (ratio_range hw).2 (large hw) (r a)
def reflection (hw : 0 < w) (r : L → Point) (a : L) :=
  state (ratio_range hw).1 (ratio_range hw).2
    (show 1 < sq (dual (shiftD w)) by rw [dual_sq]; exact large hw) (r a)

omit [Fintype L] in
lemma exchange_label (hw : 0 < w) (r : L → Point) (a : L) (x : Scalar) :
    (select x : Vec Scalar →L[ℂ] Scalar).compLp (dilation hw r a) =
      select x (reflection hw r a) :=
  reverse_select (ratio_range hw).1 (ratio_range hw).2 (large hw)
    (show 1 < sq (dual (shiftD w)) by rw [dual_sq]; exact large hw) (r a) x

lemma physical_ip (a d : L) (i j : J) :
    ⟪S.trial.contract (S.A.vec a) (S.probe i),
      S.trial.contract (S.A.vec d) (S.probe j)⟫_ℂ =
      ((amp (ratio w) (r a) (p i) * amp (ratio w) (r d) (p j) *
        coherent (env (ratio w) (shiftD w) (r a) (p i))
          (env (ratio w) (shiftD w) (r d) (p j)) : ℝ) : ℂ) := by
  rw [S.action,S.action,inner_smul_left,inner_smul_right,S.image_ip]
  simp only [Complex.conj_ofReal,envList,Complex.ofReal_mul,mul_assoc]

lemma direct_probe (a d : L) (i j : J) :
    ⟪S.trial.contract (S.A.vec a) (S.probe i),
      S.trial.contract (S.A.vec d) (S.probe j)⟫_ℂ =
    ⟪select (realKet (p i)) (dilation hw r a),select (realKet (p j)) (dilation hw r d)⟫_ℂ := by
  exact (S.physical_ip a d i j).trans (projected (ratio_range hw).1
    (ratio_range hw).2 (large hw) (r a) (r d) (p i) (p j)).symm

lemma reflected_probe (a d : L) (i j : J) :
    ⟪S.trial.contract (S.A.vec a) (S.probe j),
      S.trial.contract (S.A.vec d) (S.probe i)⟫_ℂ =
    ⟪select (realKet (p i)) (reflection hw r a),
      select (realKet (p j)) (reflection hw r d)⟫_ℂ := by
  have hd : 1 < sq (dual (shiftD w)) := by rw [dual_sq]; exact large hw
  refine (S.physical_ip a d j i).trans (Eq.trans ?_ (projected (ratio_range hw).1
    (ratio_range hw).2 hd (r a) (r d) (p i) (p j)).symm)
  exact congrArg Complex.ofReal (transpose_kernel (ratio w) (shiftD w) _ _ _ _ (az (ratio_range hw).1))

set_option maxHeartbeats 950000 in
lemma direct_basis (a d : L) (i j : S.B.Idx) :
    choi (fun k => S.cut.K k * S.A.X) (a,some i) (d,some j) =
    ⟪select (basisReal S.B i) (dilation hw r a),
      select (basisReal S.B j) (dilation hw r d)⟫_ℂ := by
  rw [Flag.retained_ip S.A S.B S.cut,Flag.retained_eq,Flag.retained_eq]
  exact select_basis S.B _ _ _ _ i j (S.direct_probe a d)

set_option maxHeartbeats 950000 in
lemma reflected_basis (a d : L) (i j : S.B.Idx) :
    choi (fun k => S.cut.K k * S.A.X) (a,some j) (d,some i) =
    ⟪(select (basisConj S.B i) : Vec Scalar →L[ℂ] Scalar).compLp (dilation hw r a),
      (select (basisConj S.B j) : Vec Scalar →L[ℂ] Scalar).compLp (dilation hw r d)⟫_ℂ := by
  rw [Flag.retained_ip S.A S.B S.cut,Flag.retained_eq,Flag.retained_eq,
    exchange_label,exchange_label]
  exact select_transpose S.B _ _ _ _ i j (S.reflected_probe a d)

/-- The finite physical compression itself has a compatible transposed
copy. This treats its entire failure sector and arbitrary input coherences. -/
theorem extend : S.trial.Extend true := by
  apply Flag.extend_choi S.A S.cut.K
  apply WaveSpace.compatible _ _ (dilation hw r) (basisReal_on S.B) (basisConj_on S.B)
  · intro a d
    rw [Flag.trace_choi S.cut.tp_K,S.A.gram]
    exact (Schmidt.state_gram hw (large hw) (ratio_range hw).1 (ratio_range hw).2 _ _).symm
  · exact Flag.separated S.A S.B S.cut
  · exact S.direct_basis
  · exact S.reflected_basis

end GaussianActivation.Fixed.Setup
end
