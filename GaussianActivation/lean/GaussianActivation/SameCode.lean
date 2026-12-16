module

public import GaussianActivation.Secrecy

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Matrix Variance Variance.Channel Filter
open scoped ComplexOrder ENNReal

variable {X Y : System} {N : Wire X Y} {d : ℕ} {b : Option ℝ} {δ x ε E r : ℝ}

/-- For a fixed physical quantum code, measure the logical basis to send
private messages. There is no change to the physical average input.
Both success and secrecy use the actual decoder and physical split. -/
theorem QuantumCode.to_private (hv : N.Valid) (hd : 1 ≤ d)
    (hx : 0 < x) (hu : x ≤ 1/2) (hl : 2*x ≤ ε)
    (h : QuantumCode N d b (x^2)) : PrivateCode N d b ε := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨f,R,hf,h0,hb,hh⟩ := h
  obtain ⟨K,hk⟩ := realize (R.pos (hv.apply hf))
  have htp : ∑ i, (K i)ᴴ * K i = 1 := by
    ext i j
    rw [← choi_tp,hk,R.trace]
    exact (hv.unital (f i j)).trans (h0 i j)
  have hp : Private.Kraus (pull K) := .pullback K
  rw [← hk,fidelity_choi] at hh
  refine ⟨fun i => f i i,R,fun i => hf.restrict (fun _ : Unit => i),
    fun i => (h0 i i).trans (Matrix.one_apply_eq _),hb,?_,?_⟩
  · have hs := Private.success_sum hp hh
    rw [Fintype.card_fin] at hs
    refine (mul_le_mul_of_nonneg_left (show 1-ε ≤ 1-x^2 by nlinarith) (by positivity)).trans
      (hs.trans_eq (Finset.sum_congr rfl fun i _ => ?_))
    have ht := congrArg (fun M : Mat (Fin d × Fin d) => M (i,i) (i,i))
      ((Private.map_choi K).trans hk)
    exact congrArg Complex.re ht
  · intro U hU
    let D : Device := { A := Fin d, B := Fin d, I := Fin d × Fin d, K := K, tp := htp }
    have hs := Private.side_secret hp (pull_one _ htp) hx hu hh
      (fun i => testInput (D := D) f (U i))
      (fun i => restrict_split (D := D) hf R hk.symm (hU i))
    rw [Fintype.card_fin] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hl (by positivity))

theorem Rate.private_of_quantum (hv : N.Valid) (h : Rate (@QuantumCode) N E r) :
    Rate (@PrivateCode) N E r := by
  intro ε he
  let x := min (1/2) (ε/2)
  have hx : 0 < x := lt_min (by norm_num) (by positivity)
  filter_upwards [h (x^2) (by positivity)] with n hn
  obtain ⟨U,V,M,b,d,hB,hb,hd,hs,hc⟩ := hn
  exact ⟨U,V,M,b,d,hB,hb,hd,hs,hc.to_private (hB.valid hv) hd hx
    (min_le_left _ _) (by linarith only [show x ≤ ε/2 from min_le_right _ _])⟩

theorem quantum_le_private (hv : N.Valid) (E : ℝ) : Q N E ≤ P N E := by
  unfold Q P capacity
  exact iSup_le (fun r => le_iSup_of_le
    (⟨r.1,r.2.1,Rate.private_of_quantum hv r.2.2⟩ :
      {t : ℝ // 0 < t ∧ Rate (@PrivateCode) N E t}) le_rfl)

end GaussianActivation.Boson
end
