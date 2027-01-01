module
public import FTQCParallel.Outputs.Menu
public import FTQCParallel.Outputs.Decoded
public import FTQCParallel.Entropy.Targets

/-! At the target scale K, cut the actual path time at the largest
affordable integer. The exceptional targets depend on the installation,
but not on its program, coin probabilities or chosen success event. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Flagship Flagship.Converse FTQCParallel.Entropy Finset
open scoped Classical BigOperators

variable {W R B : Type} [Fintype W] [Fintype R] [Fintype B] {K c k p : ℕ} {ε : ℝ}

theorem share_mono (u : B → W → R → ℂ) {l m : B → Prop} (h : ∀ i, l i → m i) :
    share u l ≤ share u m := by
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr
      ⟨mem_univ _, h i (mem_filter.mp hi).2⟩)
      (fun _ _ _ => weight_nonneg _)) (sum_nonneg fun _ _ => weight_nonneg _)

theorem over_cut {b t : ℕ} (pay : K ≤ c*k) (hb : 0 < b) (h : k/b < t) :
    K < (c+1)*(b*t) := by
  have q := (Nat.div_lt_iff_lt_mul hb).mp h
  rw [Nat.mul_comm] at q
  exact (pay.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans_lt
    (Nat.mul_lt_mul_of_pos_left q (Nat.succ_pos _))

variable [DecidableEq W]

def Accurate (u : B → W → R → ℂ) (v : W → ℂ) (ε : ℝ) : Prop :=
  0 < ∑ i, weight (u i) ∧ halfTrace ((mix_hermitian u).sub (pure_hermitian v)) ≤ ε

theorem accurate_close {u : B → W → R → ℂ} {v : W → ℂ} (one : energy v = 1)
    (h : Accurate u v ε) : Close (mix u) (pure v) ε :=
  (conditional_metric u h.1 v one ε).mpr h.2

def PhysicalLaw (E : Ensemble W) (K c : ℕ) (ε : ℝ) : Prop :=
  ∀ (n C : ℕ) (G : Hardware (Fin n)), G.bounded C → 1 ≤ n → ∀ (row : Row)
    (R : Type) [Fintype R] (out : Mat (Bits n × Unit) → W → R → ℂ), out 0 = 0 →
    ∃ S : Finset E.T, S.card * 2^E.k ≤ Fintype.card E.T ∧
    ∀ t ∉ S, ∀ (Z : Type) [Fintype Z] (π : Program (Fin n) Z),
      π.Every (Layer.physical row G) → ∀ z : Z,
      let I := π.execute (quiet n) []
      let u := fun i : I.priv z => out (I.K z i)
      Accurate u (graph E.e (E.F t)) ε →
      0 < (1-ε)/(1+ε) ∧ (1-ε)/(1+ε) ≤
        share u (fun i => K < (c+1)*(price C*n*ticks π [] z i))

def MenuLaw (E : Ensemble W) (K c : ℕ) (ε : ℝ) : Prop :=
  ∀ (n C radius r : ℕ) (G : Hardware (Fin n)), G.bounded C → 1 ≤ n →
    ∀ (A R : Type) [Fintype A] [Fintype R] (run : List (Tick G A radius r) → W → R → ℂ),
    ∃ S : Finset E.T, S.card * 2^E.k ≤ Fintype.card E.T ∧
    ∀ t ∉ S, ∀ (B : Type) [Fintype B] (hist : B → List (Tick G A radius r)) (coinAmp : B → ℂ),
      let u := fun i => coin (coinAmp i) (run (hist i))
      Accurate u (graph E.e (E.F t)) ε →
      0 < (1-ε)/(1+ε) ∧ (1-ε)/(1+ε) ≤
        share u (fun i => K < (c+1)*((symbols C radius r A+1)*n*(hist i).length))

theorem site_layers (E : Ensemble W) (b : Budget E.F p E.k) (pay : K ≤ c*E.k)
    (nn : 0 ≤ ε) (a : Capacity.tol p ≤ 1-ε) : PhysicalLaw E K c ε ∧ MenuLaw E K c ε := by
  constructor
  · intro n C G bd hn row R _ out zero
    have cap : price C * n * (E.k/(price C*n)) ≤ E.k := Nat.mul_div_le _ _
    obtain ⟨s,card,ok⟩ := physical_records (ε:=ε) bd hn row E.e b cap out zero
    refine ⟨s,card,?_⟩
    intro t ht Z _ π hw z I u h
    have q := ok t ht Z π hw z a nn h.1 (accurate_close (graph_unit _ _) h)
    exact ⟨q.1,q.2.trans (share_mono u fun _ hi =>
      over_cut pay (Nat.mul_pos (by unfold price; omega) hn) hi)⟩
  · intro n C radius r G bd hn A R _ _ run
    let v := (symbols C radius r A + 1) * n
    have cap : v * (E.k/v) ≤ E.k := Nat.mul_div_le _ _
    obtain ⟨s,card,ok⟩ := bounded_menu (ε:=ε) E.e b bd hn run cap
    refine ⟨s,card,?_⟩
    intro t ht B _ hist z u h
    have q := ok t ht B hist z a nn h.1 (accurate_close (graph_unit _ _) h)
    exact ⟨q.1,q.2.trans (share_mono u fun _ hi =>
      over_cut pay (Nat.mul_pos (Nat.succ_pos _) hn) hi)⟩

end FTQC.Outputs
end
