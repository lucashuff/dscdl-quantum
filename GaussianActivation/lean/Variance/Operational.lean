module

public import Variance.Polar
public import Variance.States
public import Variance.Tensor

@[expose] public section

noncomputable section
namespace Variance.Operational
open Matrix Entropy States Tensor Converse
open scoped ComplexOrder

variable {D A B E I J : Type*} [Fintype D] [Fintype A] [Fintype B] [Fintype E]
    [Fintype I] [Fintype J] [DecidableEq D] [DecidableEq A] [DecidableEq B]
    {K : I → Matrix B A ℂ} {n : ℕ} {r ε : ℝ}

lemma identity_dominates {ρ : Op A} (h : ρ.PosSemidef) (ht : tr ρ = 1) :
    (1-ρ).PosSemidef := by
  have he : 1-ρ = spectral h.1 (fun t => 1-t) := by
    rw [← spectral_one h.1]
    conv_lhs => rhs; rw [← spectral_id h.1]
    exact spectral_sub h.1 _ id
  rw [he]
  refine spectral_pos _ _ (fun i => sub_nonneg.mpr ?_)
  rw [← ht,tr_eig h.1]
  exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)

omit [Fintype D] in
lemma basis_pure (i : D) : pure (Pi.single i (1:ℂ)) = Matrix.single i i 1 := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [Converse.pure,Matrix.vecMulVec_apply,Matrix.single_apply,hj,hk] <;> grind

lemma single_bound (U : E → Matrix A D ℂ) (hU : ∑ i, (U i)ᴴ * U i = 1)
    {T : Op A} (hT : T.PosSemidef) (i : D) :
    (Channel.pull U T i i).re ≤ tr T := by
  let X := Matrix.single i i (1:ℂ)
  have hX : X.PosSemidef := by
    rw [show X = _ from (basis_pure i).symm]
    exact posSemidef_vecMulVec_self_star _
  have hx : tr (Local.push U X) = 1 := by rw [Local.preserves hU]; simp [tr,X]
  have he := Polar.product_nonneg (identity_dominates (push_psd U hX) hx) hT
  rw [Matrix.sub_mul,Matrix.one_mul,tr_sub,sub_nonneg,← Local.trace_dual] at he
  simpa only [tr,X,trace_single_mul,smul_eq_mul,one_mul] using he

/-- Counting orthogonal input letters through any trace-preserving
encoder and decoder gives a bound independent of their Kraus ranks. -/
theorem dimension_bound (hK : ∑ i, (K i)ᴴ * K i = 1)
    (U : E → Matrix A D ℂ) (V : J → Matrix D B ℂ)
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ i, (V i)ᴴ * V i = 1)
    (he : ∀ x : D → ℂ, star x ⬝ᵥ x = 1 →
      1-ε ≤ (star x ⬝ᵥ (Channel.pull U
        (Channel.pull K (Channel.pull V (pure x))) *ᵥ x)).re) :
    (Fintype.card D:ℝ)*(1-ε) ≤ Fintype.card A := by
  let T := fun i => Channel.pull K (Channel.pull V (Matrix.single i i (1:ℂ)))
  have hs : ∑ i, T i = 1 := by
    simp only [T,← map_sum,Matrix.sum_single_one,Channel.pull_one _ hV,Channel.pull_one _ hK]
  have hi (i : D) : 1-ε ≤ tr (T i) := by
    have hX : (Matrix.single i i (1:ℂ)).PosSemidef := by
      rw [← basis_pure]
      exact posSemidef_vecMulVec_self_star _
    apply le_trans _ (single_bound U hU
      (Channel.pull_positive K (Channel.pull_positive V hX)) i)
    have h := he (Pi.single i 1) (by simp)
    simpa only [basis_pure,Pi.star_single,star_one,single_dotProduct,
      Matrix.mulVec_single_one,Matrix.col_apply,one_mul] using h
  calc
    _ = ∑ _ : D, (1-ε) := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ ∑ i, tr (T i) := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp only [tr,← Complex.re_sum,← Matrix.trace_sum,hs]; simp

open Real Filter

lemma block_bound [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1)
    (h : sends (family (Fin n) K) n r (1/2)) :
    r*n*log 2 ≤ log 2 + n*log (Fintype.card A) := by
  obtain ⟨D,E,F,U,V,hU,hV,hD,hr,he⟩ := h
  have hd := dimension_bound (trace_preserving hK) U V hU hV he
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hd
  have ha : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hL : (D:ℝ) ≤ 2 * (Fintype.card A:ℝ)^n := by linarith only [hd]
  have hl := Real.log_le_log hp hL
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  exact hr.trans hl

lemma rate_bound [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1)
    (h : achievable (fun n => family (Fin n) K) r) :
    r ≤ log (Fintype.card A) / log 2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ hl]
  by_contra! ht
  obtain ⟨N,hN⟩ := exists_nat_gt (log 2/(r*log 2-log (Fintype.card A)))
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop N).and (h (1/2) (by norm_num))).exists
  have hh := (div_lt_iff₀ (sub_pos.mpr ht)).mp
    (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  linarith only [hh,block_bound hK hg]

/-- Supremal unassisted rate in qubits per use, with the eventual
minimum pure-state overlap convention of Converse.achievable. -/
def capacity (K : I → Matrix B A ℂ) : ℝ :=
  sSup {s : ℝ | s = 0 ∨ achievable (fun n => family (Fin n) K) s}

omit [DecidableEq A] in
lemma contains_zero (K : I → Matrix B A ℂ) :
    Set.Nonempty {s : ℝ | s = 0 ∨ achievable (fun n => family (Fin n) K) s} :=
  ⟨0,Or.inl rfl⟩

lemma upper [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1) :
    log (Fintype.card A) / log 2 ∈
      upperBounds {s : ℝ | s = 0 ∨ achievable (fun n => family (Fin n) K) s} := by
  rintro s (rfl|hs)
  · exact div_nonneg (log_nonneg (by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card A)))
      (log_nonneg (by norm_num))
  · exact rate_bound hK hs

lemma capacity_bounds [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1) :
    0 ≤ capacity K ∧ capacity K ≤ log (Fintype.card A) / log 2 :=
  ⟨le_csSup ⟨_,upper hK⟩ (Or.inl rfl),csSup_le (contains_zero K) (upper hK)⟩

lemma le_capacity [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1)
    (h : achievable (fun n => family (Fin n) K) r) :
    r ≤ capacity K := le_csSup ⟨_,upper hK⟩ (Or.inr h)

lemma positive_iff [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1) :
    0 < capacity K ↔ ∃ s : ℝ, 0 < s ∧ achievable (fun n => family (Fin n) K) s := by
  constructor
  · intro hp
    by_contra! hn
    apply hp.not_ge
    refine csSup_le (contains_zero K) ?_
    rintro s (rfl|hs)
    · exact le_rfl
    · exact le_of_not_gt (fun hh => hn s hh hs)
  · rintro ⟨s,hs,h⟩
    exact hs.trans_le (le_capacity hK h)

end Variance.Operational
end
