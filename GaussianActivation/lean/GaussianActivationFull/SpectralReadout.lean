module

public import GaussianActivationFull.EntropyTails

@[expose] public section
noncomputable section

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (b : HilbertBasis J ℂ K) (s : Finset J)
def test : Option s → Option s → Op K
  | some i, some j => rankOne ℂ (b i) (b j)
  | none, none => rest b s
  | _, _ => 0

omit [CompleteSpace K] in
lemma test_tp : ∑ i : Option s, test b s i i = 1 := by
  rw [Fintype.sum_option]
  change rest b s + ∑ i : s, rankOne ℂ (b i) (b i) = 1
  rw [Finset.sum_coe_sort s (fun i => rankOne ℂ (b i) (b i))]
  exact sub_add_cancel _ _

omit [CompleteSpace K] in
lemma test_good (u v : Tensor I K) (i j : s) :
    (Oscillator.dyad u v).val (test b s (some i) (some j)) =
      ⟪rotate b I u i,rotate b I v j⟫_ℂ := by
  change ⟪u,amplify I (rankOne ℂ (b i) (b j)) v⟫_ℂ = _
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  rw [rotate_apply,rotate_apply,RCLike.inner_apply,apply_amp,rankOne_apply,inner_smul_right,
    inner_conj_symm]

omit [CompleteSpace K] in
lemma test_bad (u v : Tensor I K) :
    (Oscillator.dyad u v).val (test b s none none) =
      ⟪amplify I (rest b s) u,amplify I (rest b s) v⟫_ℂ := by
  change ⟪u,amplify I (rest b s) v⟫_ℂ = _
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [apply_amp,apply_amp,rest_inner]

omit [CompleteSpace K] in
lemma test_cp {L : Type} [Fintype L] (ρ : L → L → Trace K) (h : PositiveBlock ρ) :
    (Matrix.of fun i j : L × Option s => (ρ i.1 j.1).val (test b s i.2 j.2)).PosSemidef := by
  obtain ⟨I,v,hv⟩ := h
  let a (i : L × Option s) : Tensor I ℂ :=
    i.2.elim 0 (fun j => rotate b I (v i.1) j)
  let d (i : L × Option s) : Tensor I K :=
    i.2.elim (amplify I (rest b s) (v i.1)) (fun _ => 0)
  have h1 : (1 : Op (Tensor I ℂ)).IsPositive := ContinuousLinearMap.isPositive_one
  have h2 : (1 : Op (Tensor I K)).IsPositive := ContinuousLinearMap.isPositive_one
  convert (positive_kernel h1 a).add (positive_kernel h2 d) using 1
  ext ⟨i,x⟩ ⟨j,y⟩
  cases x <;> cases y <;> simp [hv,a,d,test_good,test_bad] <;> simp [test]

def scan : Oscillator.Readout K (Option s) where
  D := {
    toFun ρ := Matrix.of fun i j => ρ.val (test b s j i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  tp ρ := by
    change ∑ i, ρ.val (test b s i i) = _
    rw [← map_sum,test_tp]
    rfl
  cp ρ h := (test_cp b s ρ h).transpose

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (b : HilbertBasis J ℂ K) (s : Finset J)
omit [CompleteSpace K] in
lemma scan_positive {ρ : Trace K} (h : Oscillator.Positive ρ) :
    ((scan b s).D ρ).PosSemidef := by
  obtain ⟨I,u,rfl⟩ := h
  exact (((test_cp b s (fun _ _ : Unit => Oscillator.dyad u u)
    ⟨I,fun _ => u,fun _ _ => rfl⟩).transpose).submatrix (fun i => ((),i)))

def tail (ρ : Trace K) := (ρ.val (rest b s)).re

omit [CompleteSpace K] in
lemma tail_pos {ρ : Trace K} (h : State ρ) :
    0 ≤ tail b s ρ ∧ tail b s ρ ≤ 1 ∧ ρ.val (rest b s) = (tail b s ρ : ℂ) := by
  have hn (i : Option s) : 0 ≤ (scan b s).D ρ i i := (scan_positive b s h.1).diag_nonneg
  have he := (scan b s).tp ρ
  rw [h.2] at he
  have ha := Finset.single_le_sum (f := fun i => (scan b s).D ρ i i)
    (fun i _ => hn i) (Finset.mem_univ none)
  have ht := Complex.nonneg_iff.mp (hn none)
  exact ⟨ht.1,(Complex.le_def.mp (ha.trans_eq he)).1,Complex.ext rfl ht.2.symm⟩

def measured (ρ : Trace K) (q : J → ℝ) : Option s → ℝ
  | none => tail b s ρ
  | some i => q i

lemma scan_diag {ρ : Trace K} {q : J → ℝ} (h : State ρ) (hd : Diagonal ρ b q)
    [DecidableEq (Option s)] :
    (scan b s).D ρ = Variance.Entropy.diag (measured b s ρ q) := by
  ext i j
  change ρ.val (test b s j i) = Matrix.diagonal _ i j
  cases i <;> cases j
  · rw [Matrix.diagonal_apply_eq]
    exact (tail_pos b s h).2.2
  · simp [test]
  · simp [test]
  rename_i i j
  rw [test,← matrix_element,hd j,inner_smul_right]
  by_cases he : i = j
  · subst i
    rw [ip_one (b.orthonormal.norm_eq_one _),mul_one,Matrix.diagonal_apply_eq]
    rfl
  · rw [b.orthonormal.inner_eq_zero (show i.val ≠ j.val from fun hv => he (Subtype.ext hv)),mul_zero,
      Matrix.diagonal_apply_ne _ (by simpa using he)]

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (b : HilbertBasis J ℂ K) (s : Finset J)
lemma measured_mass {ρ : Trace K} {q : J → ℝ} (h : State ρ) (hd : Diagonal ρ b q)
    : ∑ i, measured b s ρ q i = 1 := by
  classical
  have ht := (scan b s).tp ρ
  rw [h.2,scan_diag b s h hd] at ht
  simp only [Variance.Entropy.diag,Matrix.diagonal_apply_eq,← Complex.ofReal_sum] at ht
  exact_mod_cast ht

omit [CompleteSpace K] in
lemma measured_bound {ρ : Trace K} {q : J → ℝ} (h : State ρ) :
    ∑ i ∈ s, negMulLog (q i) ≤ ∑ i, negMulLog (measured b s ρ q i) := by
  rw [Fintype.sum_option]
  change _ ≤ negMulLog (tail b s ρ) + ∑ i : s, negMulLog (q i)
  rw [Finset.sum_coe_sort s (fun i => negMulLog (q i))]
  exact le_add_of_nonneg_left (negMulLog_nonneg (tail_pos b s h).1 (tail_pos b s h).2.1)

end GaussianActivation.Truncation

end
