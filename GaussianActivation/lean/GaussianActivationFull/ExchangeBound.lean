module

public import GaussianActivationFull.SpectralGate

@[expose] public section
noncomputable section

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {E : Type} [Fintype E] [DecidableEq E]
    {a : HilbertBasis I ℂ H} {b : HilbertBasis J ℂ K}
    {p : I → ℝ} {q : J → ℝ} {ρ : Trace H}
    {u : Finset I} {s : Finset J}
    {L : Oscillator.Channel H K} {P : E → Matrix (Option s) u ℂ}

open scoped Matrix
variable {R T : Type} (V : H →ₗᵢ[ℂ] Tensor R K) {c : HilbertBasis T ℂ (Tensor R ℂ)} {e : T → ℝ}

omit [DecidableEq E] in
lemma weighted_gram (h : Records L a b P) (hl : (marginal V).T = L.T)
    (hρ : State ρ) (ha : Diagonal ρ a p) (i j : u × s) :
    let U := Oscillator.column a p (ha.nonneg hρ.1) (ha.probability hρ).summable
    let W := exchangeColumns b V U
    let X := accepted P (fun i : u => p i)
    (Xᴴ * X) i j = ⟪W (i.1,i.2),W (j.1,j.2)⟫_ℂ := by
  rcases i with ⟨i,y⟩
  rcases j with ⟨j,w⟩
  dsimp only
  rw [accepted_entry,h,exchange_gram,← hl]
  let Z := rankOne ℂ (b y) (b w)
  change _ * (((marginal V).T (Oscillator.pure (a i) (a j))).val Z) =
    ((marginal V).T (Oscillator.pure ((√(p i):ℂ) • a i) ((√(p j):ℂ) • a j))).val Z
  rw [marginal_eval,marginal_eval,pure_eval,pure_eval,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,mul_assoc]

lemma section_bound (W : Tensor (I × J) H) (d : HilbertBasis T ℂ H)
    (hd : Diagonal (Oscillator.dyad W W) d e) (u : Finset I) (s : Finset J) (k : T) :
    Variance.Entropy.tr (outer fun i : u × s => ⟪W (i.1,i.2),d k⟫_ℂ) ≤ e k := by
  have ht := dyad_elements W W (d k) (d k)
  rw [hd k,inner_smul_right,ip_one (d.orthonormal.norm_eq_one k),mul_one] at ht
  have hn : HasSum (fun i => ‖⟪W i,d k⟫_ℂ‖^2) (e k) := by
    have he := Complex.hasSum_re ht
    simp only [← inner_conj_symm (𝕜 := ℂ) (d k),Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he
    exact he
  rw [tr_outer,Fintype.sum_prod_type]
  have hs := (hn.summable.sum_le_tsum (u ×ˢ s) (fun i _ => sq_nonneg _)).trans_eq hn.tsum_eq
  rw [Finset.sum_product] at hs
  rw [Finset.sum_coe_sort u (fun i => ∑ j : s, ‖⟪W (i,j),d k⟫_ℂ‖^2)]
  refine le_trans (le_of_eq ?_) hs
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_coe_sort s (fun j => ‖⟪W (i,j),d k⟫_ℂ‖^2)

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {E : Type} [Fintype E] [DecidableEq E]
    {a : HilbertBasis I ℂ H} {b : HilbertBasis J ℂ K}
    {p : I → ℝ} {q : J → ℝ} {ρ : Trace H}
    {u : Finset I} {s : Finset J}
    {L : Oscillator.Channel H K} {P : E → Matrix (Option s) u ℂ}

def fail (L : Oscillator.Channel H K) (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ K)
    (p : I → ℝ) (s : Finset J) (i : I) :=
  p i * tail b s (L.T (Oscillator.pure (a i) (a i)))

omit [CompleteSpace K] [CompleteSpace H] in
lemma state_at (L : Oscillator.Channel H K) (a : HilbertBasis I ℂ H) (i : I) :
    State (L.T (Oscillator.pure (a i) (a i))) :=
  ⟨L.positive ⟨Unit,incl () (a i),rfl⟩,(L.tp _).trans
    ((pure_tr _ _).trans (ip_one (a.orthonormal.norm_eq_one _)))⟩

omit [CompleteSpace H] in
lemma fail_small (L : Oscillator.Channel H K) (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ K)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) (ht : Summable p)
    (hs : Summable (fun i => negMulLog (p i))) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ s in atTop, ∀ u : Finset I,
      ∑ i ∈ u, (negMulLog (fail L a b p s i) + fail L a b p s i) < ε := by
  apply uniform_tail hu ht hs _ _ _ h
  · exact fun s i => mul_nonneg (hp i) (tail_pos b s (state_at L a i)).1
  · exact fun s i => mul_le_of_le_one_right (hp i) (tail_pos b s (state_at L a i)).2.1
  intro i
  simpa only [fail,tail,mul_zero] using (tail_sum b (L.T (Oscillator.pure (a i) (a i)))).const_mul (p i)

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {E : Type} [Fintype E] [DecidableEq E]
    {a : HilbertBasis I ℂ H} {b : HilbertBasis J ℂ K}
    {p : I → ℝ} {q : J → ℝ} {ρ : Trace H}
    {u : Finset I} {s : Finset J}
    {L : Oscillator.Channel H K} {P : E → Matrix (Option s) u ℂ}

open scoped Matrix
variable {R T : Type} (V : H →ₗᵢ[ℂ] Tensor R K) {c : HilbertBasis T ℂ (Tensor R ℂ)} {e : T → ℝ}

set_option maxHeartbeats 600000 in
theorem exchange_estimate [DecidableEq I] [DecidableEq J]
    (h : Records L a b P) (ht : ∑ i, (P i)ᴴ * P i = 1)
    (hρ : State ρ) (ha : Diagonal ρ a p) (hl : (marginal V).T = L.T)
    (hd : (Variance.Entropy.diag (fun i : u => p i)).PosSemidef)
    (he : State ((complement b V).T ρ))
    (hc : Diagonal ((complement b V).T ρ) c e)
    {t : ℝ} (hs : HasSum (fun k => negMulLog (e k)) t)
    (hm : ∑ i ∈ u, p i ≤ 1) :
    Variance.Entropy.entropy (Variance.States.push_psd (Variance.States.environment P) hd).1 ≤
      t + (1 - ∑ i ∈ u, p i) + ∑ i ∈ u, (negMulLog (fail L a b p s i) + fail L a b p s i) := by
  let U := Oscillator.column a p (ha.nonneg hρ.1) (ha.probability hρ).summable
  let W := exchangeColumns b V U
  let v (k : T) (i : u × s) := ⟪W (i.1,i.2),c k⟫_ℂ
  have hw : Diagonal (Oscillator.dyad W W) c e := by
    rw [columns hρ ha,complement_columns] at hc
    exact hc
  rw [← Finset.sum_coe_sort u p,
    ← Finset.sum_coe_sort u (fun i => negMulLog (fail L a b p s i) + fail L a b p s i)]
  refine environment_upper ht (fun i => ha.nonneg hρ.1 i) hd ?_
    (f := fun i => fail L a b p s i) ?_ (hc.le_one he) hs (hc.probability he)
    (v := v) ?_ (section_bound W c hw u s)
  · rwa [Finset.sum_coe_sort]
  · intro i
    rw [h,fail,Complex.ofReal_mul,← (tail_pos b s (state_at L a i)).2.2]
    rfl
  intro i j
  rw [weighted_gram V h hl hρ ha]
  change HasSum (fun k => ⟪W (i.1,i.2),c k⟫_ℂ * conj ⟪W (j.1,j.2),c k⟫_ℂ)
    ⟪W (i.1,i.2),W (j.1,j.2)⟫_ℂ
  simp only [inner_conj_symm]
  exact c.hasSum_inner_mul_inner _ _

end GaussianActivation.Truncation

end
