module
public import FTQCParallel.Instruments.Physical
public import FTQCParallel.Entropy.Targets

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open scoped Classical BigOperators
open Finset FTQC.Outputs FTQCParallel.Entropy

variable {n q r L A p k d S C j : ℕ} {W X Y H R I J V : Type}
  [Fintype W] [Fintype X] [Fintype Y] [Fintype R] [Fintype I] [Fintype J]
  [Fintype V] {ε : ℝ}

/-- The table version only requires Strong. -/
theorem table_law [Nonempty I] [Nonempty X] {E : J → X → Y}
    (e : (I × X) × Y ↪ W) (hp : Capacity.Strong (I:=I) E p k)
    (eta : Capacity.tol p ≤ 1-ε) (rate : min (d*L*Nat.log 2 L) S ≤ C*k)
    (hl : 1 ≤ L) (ceiling : 2^L ≤ S) :
    Typical L d S C k ε (fun t => graph e (Capacity.read E t)) := by
  intro n q r A hn H R _ _ v D
  exact ⟨_, tables hp hn v (projected e D) r, fun _ h => outside eta rate hl ceiling h⟩

theorem lookup_states (e : Capacity.Bits n × Capacity.Bits (Capacity.factor p) ↪ W)
    (eta : Capacity.tol p ≤ 1-ε) (hl : 1 ≤ L) (rate : stateRate L d ≤ C * 2^n) :
    Typical L d (2^L) C (2^n) ε
      (fun t : Capacity.Bits n → Capacity.Bits (Capacity.factor p) => graph e t) :=
  typical e (lutBudget n p) eta rate hl le_rfl

theorem permutation_rounds [Nonempty V] (e : W ≃ Capacity.Bits (n+1) × V)
    (v : Fin j → Fin (n+1)) (hv : Function.Injective v) (many : Capacity.factor p ≤ j)
    (eta : Capacity.tol p ≤ 1-ε) (hl : 1 ≤ L)
    (rate : permRate L d ≤ C * Capacity.gain p (2^(n+1)) j) :
    Typical L d (L*2^L) C (Capacity.gain p (2^(n+1)) j) ε
      (fun t => graph (Function.Embedding.refl (W × W)) (withIdle e (family v t))) :=
  by
    let : Nonempty W := Nonempty.map e.symm inferInstance
    exact typical _ (fullBudget e v hv many) eta rate hl (Nat.le_mul_of_pos_left _ hl)

/-- Package the two rates with the exact same distribution and exponent
as in the overlap count. -/
theorem ensemble_law (E : Ensemble W) (hp : Budget E.F p E.k)
    (eta : Capacity.tol p ≤ 1-ε) (hl : 1 ≤ L) (ceiling : 2^L ≤ S)
    (rate : min (d*L*Nat.log 2 L) S ≤ C * E.k) :
    Typical L d S C E.k ε (fun t => graph E.e (E.F t)) :=
  typical E.e hp eta rate hl ceiling

theorem dyadic (eps : ε < 1) : ∃ p : ℕ, Capacity.tol p ≤ 1-ε := by
  obtain ⟨p,h⟩ := pow_unbounded_of_one_lt (1/(1-ε)) (by norm_num : (1:ℝ)<2)
  refine ⟨p, (div_le_iff₀ (by positivity : (0:ℝ)<2^p)).mpr ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ (by linarith : 0 < 1-ε)).mp h).le

/-- Remove the harmless factor two from the exceptional fraction, and express
the exponent using the capacity scale itself. -/
theorem exponential {K t b : ℕ} (large : 2*C ≤ K) (hc : 0 < C)
    (rate : K ≤ C*k) (count : b*2^k ≤ 2*t) :
    b*2^(K/(2*C)) ≤ t := by
  have hk : 2 ≤ k := le_of_mul_le_mul_left (by rw [mul_comm C 2]; exact large.trans rate) hc
  have h : K/(2*C) ≤ k-1 := by
    apply Nat.div_le_of_le_mul
    have a : k ≤ 2*(k-1) := by omega
    exact rate.trans ((Nat.mul_le_mul_left C a).trans_eq (by ring))
  apply le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ))
  apply le_trans _ count
  rw [mul_left_comm, ← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))


/-- A bound with the exception exponent stated in units of K. -/
def Law (L d S C : ℕ) (ε : ℝ) (E : Ensemble W) :=
  ∀ (n q r A : ℕ), n ≤ L^A → ∀ (H R : Type) [Fintype H] [Fintype R]
    (v : Ket n q H) (D : Readout n q H W R),
    ∃ bad : Finset E.T,
      bad.card * 2^(min (d*L*Nat.log 2 L) S / (2*C)) ≤ Fintype.card E.T ∧
      ∀ t ∉ bad, Hard L d S C A q r ε v D (graph E.e (E.F t))

theorem law (E : Ensemble W) (hp : Budget E.F p E.k) (eta : Capacity.tol p ≤ 1-ε)
    (hl : 2 ≤ L) (hc : 0 < C) (large : 2*C ≤ L) (hd : 1 ≤ d) (ceiling : 2^L ≤ S)
    (rate : min (d*L*Nat.log 2 L) S ≤ C * E.k) : Law L d S C ε E := by
  intro n q r A hn H R _ _ v D
  obtain ⟨bad,count,hard⟩ := ensemble_law E hp eta (by omega) ceiling rate n q r A hn H R v D
  have h : 2*C ≤ min (d*L*Nat.log 2 L) S := by
    apply large.trans
    exact le_min ((Nat.le_mul_of_pos_left L hd).trans (Nat.le_mul_of_pos_right _ (Nat.log_pos
      (by decide) hl))) (Nat.lt_two_pow_self.le.trans ceiling)
  exact ⟨bad,exponential h hc rate count,hard⟩

end FTQC.Instruments
end

