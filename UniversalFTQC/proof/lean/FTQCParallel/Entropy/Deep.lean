module
public import FTQCParallel.Entropy.Scale

/-! Integer round prices and the transition to the larger ceiling. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open Capacity Capacity.Lookup
open scoped Classical
variable {L d p n m j : ℕ}

def price1 (n : ℕ) := tariff 1 * 2^n
def duration (n : ℕ) := price1 n / weight n + 1
def rounds (n d : ℕ) := min (n+1) (d / duration n)
def fallbackC (p : ℕ) := 1 + 3*ratio p*(factor p*(2*tariff 1))
def largeC (p : ℕ) := (64 + 3*ratio p*(2*tariff 1))*(2*factor p)
def permC (p : ℕ) := fallbackC p * baseC p + largeC p

theorem duration_bound (hn : 4 ≤ n) :
    price1 n ≤ duration n * weight n ∧ duration n * weight n ≤ 2*price1 n := by
  have hp : 0 < weight n := Nat.mul_pos (by omega) (log_pos (by omega))
  have le : n*n ≤ 2^n := by
    clear hp
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; nlinarith
  have w : weight n ≤ price1 n :=
    (Nat.mul_le_mul_left n (Nat.log_le_self _ _)).trans
      (le.trans (Nat.le_mul_of_pos_left _ (by unfold tariff; positivity)))
  unfold duration
  rw [add_mul,one_mul]
  have hi := Nat.div_mul_le_self (price1 n) (weight n)
  have lo := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (price1 n / weight n))
  rw [Nat.succ_mul] at lo
  omega

theorem affordable_rounds (n d : ℕ) : rounds n d * duration n ≤ d :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos _ : 0 < duration n)).mp (min_le_right _ _)

theorem during (h : Room p L m) (e : L = n+6) (r : rounds n d < n+1) :
    d*L*Nat.log 2 L ≤ 3*ratio p * ((rounds n d+1)*(2*price1 n)) := by
  have hm : m ≤ n := by have := h.fit; omega
  have hn : 4 ≤ n := by have := h.big; omega
  have short : rounds n d = d / duration n := by unfold rounds at *; omega
  have bound : d < (rounds n d+1)*duration n := by
    rw [short]
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  calc
    _ = d * weight L := by rw [weight,mul_assoc]
    _ ≤ ((rounds n d+1)*duration n)*(3*ratio p*weight n) := Nat.mul_le_mul bound.le (h.compare hm)
    _ = 3*ratio p*((rounds n d+1)*(duration n * weight n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (duration_bound hn).2)

theorem bounded_rounds (h : Room p L m) (e : L = n+6) (small : rounds n d < factor p) :
    permRate L d ≤ fallbackC p * stateRate L d := by
  have hn : factor p ≤ n := by have := h.mat; have := h.fit; omega
  have a : 1 ≤ fallbackC p := by unfold fallbackC; omega
  rw [stateRate,mul_min]
  refine le_min ((min_le_left _ _).trans (Nat.le_mul_of_pos_left _ a)) ?_
  refine (min_le_left _ _).trans ((during h e (by omega)).trans ?_)
  calc
    _ = 3*ratio p*((rounds n d+1)*(2*tariff 1))*2^n := by unfold price1; ring
    _ ≤ 3*ratio p*(factor p*(2*tariff 1))*2^L := by
      have nl : n ≤ L := by omega
      gcongr
      exact small
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem deep_scale (h : Room p L m) (e : L = n+6) (large : factor p ≤ rounds n d) :
    permRate L d ≤ largeC p * gain p (2^(n+1)) (rounds n d) := by
  let c := 64 + 3*ratio p*(2*tariff 1)
  let j := rounds n d
  have lo : 1 ≤ j := (factor_pos p).trans_le large
  have l : j ≤ n+1 := min_le_left _ _
  suffices permRate L d ≤ c * (2^(n+1)*j) by
    rw [largeC,mul_assoc]
    exact this.trans (Nat.mul_le_mul_left c (gain_bound large (by exact Nat.one_le_pow _ _ (by decide))))
  rcases l.eq_or_lt with last | lt
  · refine (min_le_right _ _).trans ?_
    have e' : L = n+1+5 := by omega
    calc
      _ = (L*32)*2^(n+1) := by rw [show 2^L=2^(n+1)*32 by rw [e',pow_add]; rfl]; ring
      _ ≤ (64*j)*2^(n+1) := by
        apply Nat.mul_le_mul_right
        have := h.big
        have := h.fit
        omega
      _ = 64*(2^(n+1)*j) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · refine (min_le_left _ _).trans ((during h e lt).trans ?_)
    calc
      _ ≤ 3*ratio p * ((2*j)*(2*price1 n)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        change j+1 ≤ 2*j
        omega
      _ = (3*ratio p*(2*tariff 1))*(2^(n+1)*j) := by unfold price1; rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end FTQCParallel.Entropy
end
