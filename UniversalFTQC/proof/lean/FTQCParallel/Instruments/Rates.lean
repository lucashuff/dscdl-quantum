module
public import FTQCParallel.Instruments.Local

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open scoped Classical BigOperators

variable {n q r g : ℕ}

/-- Floor binary logarithms provide integer sufficient bounds. -/
def bits (x : ℕ) := Nat.log 2 x + 1
def portBits (L A r : ℕ) := (A+1)*r*bits L
def charge (L k A q r : ℕ) :=
  portBits L A r + 2 * Fintype.card (Coord q r) * bits k

def cutoff (L k A q r : ℕ) := k / charge L k A q r

theorem room (x : ℕ) : x+1 ≤ 2^bits x :=
  Nat.lt_pow_succ_log_self (by decide) x

theorem support_budget {L A : ℕ} (hn : n ≤ L^A) :
    Fintype.card (Shape n r g) ≤ (2^portBits L A r)^g := by
  rw [supports]
  apply Nat.pow_le_pow_left
  have h : n < (2^bits L)^(A+1) := calc
    _ ≤ L^A := hn
    _ ≤ (2^bits L)^A := Nat.pow_le_pow_left (by have := room L; omega) _
    _ < _ := Nat.pow_lt_pow_right (one_lt_pow₀ (by decide) (by unfold bits; omega)) (by omega)
  have t := Nat.pow_le_pow_left (show n+1 ≤ (2^bits L)^(A+1) from h) r
  rw [← pow_mul, ← pow_mul] at t
  unfold portBits
  convert t using 2
  ring

theorem charge_pos (L k A q r : ℕ) : 0 < charge L k A q r := by
  unfold charge bits
  rw [coordinates]
  positivity

theorem short_cost (L k A q r : ℕ) :
    cutoff L k A q r * charge L k A q r ≤ k := Nat.div_mul_le_self _ _

/-- Absorb the cost of specifying the power index into the logarithm of
the actual operation count. No upper bound on k in terms of L is needed. -/
theorem absorb {k L t : ℕ} (hl : 1 ≤ L) (hg : 0 < g) (ht : 0 < t) :
    bits k ≤ bits (2+L*g) + 2*t + k/(2*t*g) := by
  let j := k/(2*t*g)
  have hs : g ≤ 2^bits (2+L*g) := by
    have h := room (2+L*g)
    have := Nat.le_mul_of_pos_left g hl
    omega
  have hp (z : ℕ) : z+1 ≤ 2^z := Nat.lt_two_pow_self
  have h : k < 2^(bits (2+L*g) + 2*t + j) := by
    rw [pow_add, pow_add]
    calc
      _ < (k/(2*t*g)+1)*(2*t*g) := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add (by positivity)
      _ = g*(2*t)*(j+1) := by dsimp [j]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hs (by have := hp (2*t); omega)) (hp j)
  exact Nat.log_lt_of_lt_pow' (by unfold bits; positivity) h

def coefficient (A q r : ℕ) :=
  let u := (A+1)*r
  let t := 2 * Fintype.card (Coord q r)
  4*u + 4*t + 4*t*t

theorem beyond {L k A : ℕ} (hl : 1 ≤ L) (long : cutoff L k A q r < g) :
    k ≤ coefficient A q r * (g * Nat.log 2 (2+L*g)) := by
  let u := (A+1)*r
  let t := 2 * Fintype.card (Coord q r)
  let b := Nat.log 2 (2+L*g)
  let j := k/(2*t*g)
  have ht : 0 < t := by unfold t; rw [coordinates]; positivity
  have hg : 0 < g := (Nat.zero_le _).trans_lt long
  have hb : 1 ≤ b := Nat.log_pos (by decide) (by omega)
  have small : bits L ≤ 2*b := by
    have h : Nat.log 2 L ≤ b := Nat.log_mono_right (by
      have := Nat.le_mul_of_pos_right L hg
      omega)
    unfold bits; omega
  have second : bits k ≤ (2+2*t)*b+j := by
    have h : bits k ≤ b + 1 + 2*t + j := absorb hl hg ht
    nlinarith
  have z := (Nat.div_lt_iff_lt_mul (charge_pos L k A q r)).mp long
  have e : k < g*(u*(2*b) + t*((2+2*t)*b+j)) :=
    z.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left u small)
      (Nat.mul_le_mul_left t second)))
  have d : j*(2*t*g) ≤ k := Nat.div_mul_le_self _ _
  change k ≤ (4*u + 4*t + 4*t*t) * (g*b)
  nlinarith only [e, d]

theorem square_power {s : ℕ} (hs : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ (2:ℕ)]; nlinarith

theorem below_ceiling {L d A : ℕ} (large : 2^(2*(A+2)) ≤ L) (depth : d ≤ L^A) :
    d * L * Nat.log 2 L ≤ 2^L := by
  have hl : 0 < L := lt_of_lt_of_le (by positivity) large
  let s := Nat.log 2 L
  have hs : 2*(A+2) ≤ s := Nat.le_log_of_pow_le (by decide) large
  have h : (s+1)*(A+2) ≤ L := by
    apply le_trans _ ((square_power (s:=s) (by omega)).trans (Nat.pow_log_le_self 2 hl.ne'))
    nlinarith
  calc
    _ ≤ L^A * L * L := Nat.mul_le_mul (Nat.mul_le_mul_right L depth) (Nat.log_le_self _ _)
    _ = L^(A+2) := by rw [pow_succ, pow_succ]
    _ ≤ (2^(s+1))^(A+2) := Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le _
    _ ≤ 2^L := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h

/-- A single bound for every polynomial range, including both ceilings. -/
theorem linear_cost {L d A C S : ℕ} (large : 2^(2*(A+2)) ≤ L) (depth : d ≤ L^A)
    (ceiling : 2^L ≤ S)
    (cost : min (d*L*Nat.log 2 L) S ≤ C * (g * Nat.log 2 (2+L*g))) :
    d * L ≤ (1 + C*(2*(A+3))) * g := by
  rw [min_eq_left ((below_ceiling large depth).trans ceiling)] at cost
  by_cases h : d*L ≤ g
  · exact h.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hl : 2 ≤ L := (show 2^1 ≤ 2^(2*(A+2)) from
    Nat.pow_le_pow_right (by decide) (by omega)).trans large
  have lg : 1 ≤ Nat.log 2 L := Nat.log_pos (by decide) hl
  have l : 2+L*g ≤ L^(A+3) := by
    have h1 : g ≤ L^(A+1) := by
      rw [pow_succ]
      exact (le_of_not_ge h).trans (Nat.mul_le_mul_right L depth)
    have h2 : L*g ≤ L^(A+2) := by
      rw [pow_succ, mul_comm L g]
      exact Nat.mul_le_mul_right L h1
    have h3 : 2 ≤ L^(A+2) := hl.trans (Nat.le_self_pow (by omega) _)
    rw [pow_succ]
    nlinarith
  have lg' : Nat.log 2 (2+L*g) ≤ 2*(A+3)*Nat.log 2 L := by
    have h4 := l.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le _)
    rw [← pow_mul] at h4
    apply (Nat.log_mono_right (b:=2) h4).trans
    rw [Nat.log_pow (by decide), Nat.succ_eq_add_one]
    nlinarith
  apply le_of_mul_le_mul_right _ lg
  apply cost.trans
  calc
    _ ≤ C*(g*(2*(A+3)*Nat.log 2 L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lg')
    _ ≤ _ := by nlinarith [Nat.zero_le (g * Nat.log 2 L)]

end FTQC.Instruments
end

