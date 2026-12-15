module

public import UnitaryCapacity.Noiseless

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Strict excess at every finite block does not imply decay.
Even a one-dimensional excess in message size is compatible with
entanglement fidelity tending to one at a noiseless channel. -/
namespace UnitaryCapacity.Edge
open Channel Additivity Operational GenerationCapacity Filter Topology
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [Unique E]
    {K : E → Matrix A A ℂ}

theorem sharp (ht : ∑ e,(K e)ᴴ*K e=1) {n k : ℕ} (hk : Fintype.card A^n ≤ k) :
    IsGreatest {u | feasible (power K n) k u} (((Fintype.card A:ℝ)^n/k)^2) ∧
    IsGreatest {u | generates (power K n) k u} ((Fintype.card A:ℝ)^n/k) := by
  have hp : ∑ e,(power K n e)ᴴ*power K n e=1 := prodK_tp (fun _ => ht)
  have hk' : 0 < k := (pow_pos Fintype.card_pos n).trans_le hk
  let : NeZero k := ⟨hk'.ne'⟩
  obtain ⟨htx,hgen⟩ := Noiseless.powers ht n k hk
  refine ⟨⟨htx,?_⟩,hgen,?_⟩
  · rintro u ⟨_,_,C,D,hC,hD,h⟩
    simpa [Fintype.card_fun] using h.trans (Bottleneck.transmission hp hC hD)
  rintro u ⟨_,D,X,hD,hX,ht',h⟩
  simpa [Fintype.card_fun] using h.trans (Bottleneck.preparation hp hD hX ht')

theorem excess (ht : ∑ e,(K e)ᴴ*K e=1) (hd : 2 ≤ Fintype.card A) :
    let k := fun n : ℕ => Fintype.card A^n+1
    let u := fun n : ℕ => (Fintype.card A:ℝ)^n/(k n:ℝ)
    (∀ n : ℕ,(n:ℝ)*capacity K < Real.log (k n) ∧
      feasible (power K n) (k n) ((u n)^2) ∧ generates (power K n) (k n) (u n)) ∧
      Tendsto (fun n => (u n)^2) atTop (𝓝 1) ∧ Tendsto u atTop (𝓝 1) := by
  intro k u
  have hd' : 1 < (Fintype.card A:ℝ) := by exact_mod_cast hd
  have ht' : Tendsto u atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => 1 + ((Fintype.card A:ℝ)^n)⁻¹) atTop (𝓝 (1+0:ℝ)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hd'))
    rw [add_zero] at hh
    have h := hh.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr (fun n => ?_)
    have hn : 0 < (Fintype.card A:ℝ)^n := by positivity
    simp only [u,k,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    field_simp
  refine ⟨fun n => ⟨?_,Noiseless.powers ht n (k n) (Nat.le_succ _)⟩,?_,ht'⟩
  · rw [Noiseless.capacity_eq ht,← Real.log_pow]
    apply Real.log_lt_log (by positivity)
    simp [k]
  simpa using ht'.pow 2

end UnitaryCapacity.Edge

