module
public import FTQCParallel.Entropy.Targets
public import FTQCParallel.Lookup

/-! Uniform integer interpolation. The same small register supplies both
a bank block and the first affordable whole-domain lookup. -/
@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open Capacity Capacity.Lookup
open scoped Classical
variable {L d p n m b j A : ℕ}

def stride (p : ℕ) := 32 * reps p
def ratio (p : ℕ) := 2 * stride p
def threshold (p : ℕ) := stride p * (1024 + ratio p + tariff (factor p) + factor p)

theorem factor_pos (p : ℕ) : 0 < factor p := by unfold factor; positivity
theorem log_pos (hn : 2 ≤ n) : 1 ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) (by simpa using hn)

theorem compare_weight (hn : 2 ≤ n) (ha : A ≤ n) (hl : L ≤ A*n) :
    weight L ≤ 3*A * weight n := by
  have e : L < 2^((Nat.log 2 n+1)*2) := by
    rw [pow_mul,pow_two]
    have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    exact (hl.trans (Nat.mul_le_mul_right _ ha)).trans_lt (by gcongr)
  have r : Nat.log 2 L ≤ 3 * Nat.log 2 n := by
    have z := Nat.log_lt_of_lt_pow' (by omega) e
    have := log_pos hn
    omega
  exact (Nat.mul_le_mul hl r).trans (by unfold weight; exact le_of_eq (by ring))

structure Room (p L n : ℕ) : Prop where
  big : 1024 ≤ n
  mat : factor p ≤ n
  wide : ratio p ≤ n
  comp : L ≤ ratio p*n
  fit : n+factor p+6 ≤ L
  slack : tariff (factor p)+n+(4+8*(reps p*n)) ≤ L

theorem room (hl : threshold p ≤ L) : Room p L (L / stride p) := by
  let n := L / stride p
  have hs : 1 ≤ reps p := by unfold reps; omega
  have hp : 0 < stride p := by unfold stride; positivity
  have hg : 1024 + ratio p + tariff (factor p) + factor p ≤ n :=
    (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hl)
  have low : 32*(reps p*n) ≤ L := by
    rw [← mul_assoc,mul_comm]; exact Nat.div_mul_le_self _ _
  have r : n ≤ reps p*n := Nat.le_mul_of_pos_left _ hs
  refine ⟨by change 1024 ≤ n; omega,by change factor p ≤ n; omega,
    by change ratio p ≤ n; omega,?_,?_,?_⟩
  · change L ≤ ratio p*n
    have lt : L < (n+1)*stride p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    unfold ratio
    nlinarith [Nat.mul_le_mul_right (stride p) (show 1 ≤ n by omega)]
  · change n+factor p+6 ≤ L; omega
  · change tariff (factor p)+n+(4+8*(reps p*n)) ≤ L; omega

theorem Room.compare (h : Room p L n) (hm : n ≤ m) :
    weight L ≤ 3 * ratio p * weight m :=
  compare_weight (by have := h.big; omega) (h.wide.trans hm)
    (h.comp.trans (Nat.mul_le_mul_left _ hm))

theorem gain_bound {q M : ℕ} (mat : factor p ≤ M) (hq : 1 ≤ q) :
    q*M ≤ 2 * factor p * gain p q M := by
  have g : 1 ≤ gain p q M := by
    unfold gain
    rw [Nat.le_div_iff_mul_le (factor_pos p),one_mul]
    exact mat.trans (Nat.le_mul_of_pos_left _ hq)
  have e := (credit mat hq).2
  nlinarith only [e,Nat.mul_le_mul_left (factor p) g]

def bankC (p : ℕ) := (512 * ratio p) * (3 * ratio p) * (2 * factor p)
def bulkC (p : ℕ) := 2^(factor p+5) + 3 * ratio p * (2*tariff (factor p))
def baseC (p : ℕ) := bankC p + bulkC p
def blockSize (n b : ℕ) := Nat.log 2 n * n * b
def bankK (p n m b : ℕ) := gain p (pages m) (blockSize n b)

theorem bank_scale (h : Room p L n) (s : Scale L d p n m b) :
    factor p ≤ blockSize n b ∧ d*L*Nat.log 2 L ≤ bankC p * bankK p n m b := by
  have hn : 2 ≤ n := by have := h.big; omega
  have mat : factor p ≤ blockSize n b :=
    h.mat.trans ((Nat.le_mul_of_pos_left _ (log_pos hn)).trans (Nat.le_mul_of_pos_right _ s.pos))
  have e : d ≤ 512*ratio p*(pages m*b) := by
    apply le_of_mul_le_mul_right _ (show 0 < n by omega)
    refine s.pay.trans ?_
    calc
      _ ≤ 512*(ratio p*n)*(pages m*b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.comp)
      _ = _ := by ring
  refine ⟨mat,?_⟩
  calc
    _ = d * weight L := by rw [weight,mul_assoc]
    _ ≤ (512*ratio p*(pages m*b)) * (3*ratio p * weight n) := Nat.mul_le_mul e (h.compare le_rfl)
    _ = (512*ratio p)*(3*ratio p)*(pages m * blockSize n b) := by unfold weight blockSize; ring
    _ ≤ (512*ratio p)*(3*ratio p)*(2*factor p * bankK p n m b) :=
      Nat.mul_le_mul_left _ (gain_bound mat (by unfold pages; exact Nat.one_le_pow _ _ (by decide)))
    _ = _ := by unfold bankC; ring

def affordable (w d n : ℕ) := tariff w * 2^n ≤ d * weight n

theorem bulk_scale (h : Room p L n) (hd : 2^(L-(4+8*(reps p*n))) < d) :
    ∃ m, 1024 ≤ m ∧ m+factor p+5 ≤ L ∧ affordable (factor p) d m ∧
      stateRate L d ≤ bulkC p * 2^m := by
  have hh := h.big
  have hf := h.fit
  have first : affordable (factor p) d n := by
    have z : 1 ≤ weight n := Nat.mul_pos (by omega) (log_pos (by omega))
    have t : tariff (factor p) ≤ 2^(tariff (factor p)) := (Nat.lt_two_pow_self).le
    refine (Nat.mul_le_mul_right (2^n) t).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show tariff (factor p)+n ≤
      L-(4+8*(reps p*n)) by have := h.slack; omega)).trans
        (hd.le.trans (Nat.le_mul_of_pos_right _ z))
  let m := Nat.findGreatest (affordable (factor p) d) (L-(factor p+5))
  have lo : n ≤ m := Nat.le_findGreatest (by omega) first
  have hi : m ≤ L-(factor p+5) := Nat.findGreatest_le _
  refine ⟨m,by omega,by omega,Nat.findGreatest_spec (by omega) first,?_⟩
  by_cases last : m+factor p+5 = L
  · refine (min_le_right _ _).trans ?_
    calc
      _ = 2^(factor p+5)*2^m := by rw [← pow_add,show factor p+5+m=L by omega]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have ne : ¬ affordable (factor p) d (m+1) :=
    (Nat.findGreatest_eq_iff.mp (show Nat.findGreatest (affordable (factor p) d)
      (L-(factor p+5)) = m from rfl)).2.2 (by omega) (by omega)
  have next : d * weight (m+1) ≤ tariff (factor p) * 2^(m+1) := le_of_not_ge ne
  refine (min_le_left _ _).trans ?_
  calc
    _ = d * weight L := by rw [weight,mul_assoc]
    _ ≤ d * (3*ratio p * weight (m+1)) := Nat.mul_le_mul_left _ (h.compare (by omega))
    _ = 3*ratio p * (d*weight (m+1)) := by ring
    _ ≤ 3*ratio p * (tariff (factor p)*2^(m+1)) := Nat.mul_le_mul_left _ next
    _ = 3*ratio p * (2*tariff (factor p))*2^m := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end FTQCParallel.Entropy
end
