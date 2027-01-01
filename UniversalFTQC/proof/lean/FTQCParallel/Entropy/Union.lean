module
public import FTQCParallel.Entropy.Rounds

@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open Capacity Finset
open scoped Classical BigOperators
variable {n j p : ℕ}

theorem half_cutoff {q s : ℕ} (h : tol p / 4 * q < (s:ℝ)) :
    cutoff q p ≤ (s+1)/2 := by
  have e : (q:ℝ) < (s:ℝ)*2^(p+2) := by
    unfold tol at h
    rw [pow_add]
    field_simp at h
    linarith
  have eq : q < s * 2^(p+2) := by exact_mod_cast e
  have le : q / 2^(p+3) < (s+1)/2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    refine eq.trans_le ?_
    rw [pow_succ _ (p+2),← mul_assoc,mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold cutoff
  omega

def family (v : Fin j → Fin (n+1)) (t : Script n j) (x : Bits (n+1)) := play v t x

def roundsBound (n j p : ℕ) : ℝ :=
  let q := Fintype.card (Bits (n+1))
  2^q * (Fintype.card (Script n j):ℝ) / 2^(j*cutoff q p)

theorem union_tail (v : Fin j → Fin (n+1)) (hv : Function.Injective v) (p : ℕ) :
    tail (family v) (tol p/4) (roundsBound n j p) := by
  intro t
  let X := Bits (n+1)
  let q := Fintype.card X
  let r := cutoff q p
  let T := Script n j
  let masks := univ.filter fun S : Finset X => r ≤ (S.card+1)/2
  let A := fun S => matching S (Equiv.refl X) (family v t) v
  have sub : (univ.filter fun b => tol p/4 * q < coll (family v t) (family v b)) ⊆
      masks.biUnion A := by
    intro b hb
    let S := univ.filter fun x => family v t x = family v b x
    have h : tol p / 4 * q < (S.card:ℝ) := by
      have a := (mem_filter.mp hb).2
      have e : coll (family v t) (family v b) = (S.card:ℝ) := by
        unfold S coll
        rw [← show (∑ _x ∈ univ.filter (fun x => family v t x = family v b x), (1:ℝ)) = (S.card:ℝ)
          from by rw [sum_const,nsmul_eq_mul,mul_one],sum_filter]
        apply sum_congr rfl
        intro x _
        by_cases he : family v t x = family v b x <;> simp [he]
      exact a.trans_eq e
    refine mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,half_cutoff h⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro x hx
    exact (mem_filter.mp hx).2.symm
  have bound : (∑ S ∈ masks, (A S).card) * 2^(j*r) ≤ 2^q * Fintype.card T := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _ ∈ masks, Fintype.card T := by
        apply sum_le_sum
        intro S hS
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.mul_le_mul_left j (mem_filter.mp hS).2))).trans
          (agreement S (Equiv.refl _) _ v hv)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        apply Nat.mul_le_mul_right
        simpa only [Fintype.card_finset] using card_le_univ masks
  have c := (Nat.mul_le_mul_right (2^(j*r))
    ((card_le_card sub).trans card_biUnion_le)).trans bound
  unfold roundsBound
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast c

theorem roundsBudget (v : Fin j → Fin (n+1)) (hv : Function.Injective v)
    (large : factor p ≤ j) : Budget (family v) p (gain p (2^(n+1)) j) := by
  let q := Fintype.card (Bits (n+1))
  have eq : 2^(n+1) = q := by simp [q,Bit,ZMod.card]
  rw [eq]
  refine ⟨_,by unfold roundsBound; positivity,union_tail v hv p,?_⟩
  let k := gain p q j
  have h : (2:ℝ)^(q+2+p+(p+1)*(2*k)) ≤ 2^(j*cutoff q p) :=
    pow_le_pow_right₀ (by norm_num) (credit large (Fintype.card_pos (α:=Bits (n+1)))).1

  change 4*(2^q*(Fintype.card (Script n j):ℝ)/2^(j*cutoff q p)) ≤
    _*((tol p/2)^k)^2*tol p
  rw [tol,show (1:ℝ)/2^p/2 = 1/(2^(p+1)) by rw [pow_succ]; field_simp]
  simp only [div_pow,one_pow,← pow_mul]
  rw [pow_add,pow_add,pow_add,mul_comm 2 k,← mul_assoc (p+1) k 2] at h
  field_simp
  linarith

end FTQCParallel.Entropy
end
