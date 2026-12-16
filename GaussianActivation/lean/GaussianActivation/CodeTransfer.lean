module

public import GaussianActivation.Transport

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix Variance Variance.Channel Private Filter
open scoped ComplexOrder MatrixOrder ENNReal

variable {X Y : System} {N : Wire X Y} {D : Device} {c e ε r : ℝ} {n : ℕ}

set_option maxHeartbeats 600000 in
theorem Gate.entanglement (h : Gate N D c) (he : c ≤ e)
    (hs : entSends D n r ε) :
    ∃ d : ℕ, 1 ≤ d ∧ r*n*Real.log 2 ≤ Real.log d ∧ QuantumCode N d (some e) ε := by
  obtain ⟨f,M,R,hf,h0,hm,hc,hr⟩ := h
  obtain ⟨d,a,b,U,V,hu,hv,hd,hl,hq⟩ := hs
  refine ⟨d,hd,hl,encode U f,R.post V hv,encode_normal hf U,encode_zero h0 hu,
    encode_budget hm hc hu he,?_⟩
  rw [← map_choi] at hr
  rw [Decoder.before (R.post V hv) N (R.after (.pullback _) hr V hv)]
  exact hq

theorem Implements.quantum {S : Alphabet} (h : Implements N S)
    {E : ℝ} (hp : EntPositive S E) : 0 < Q N E := by
  obtain ⟨r,hr,hh⟩ := hp
  refine capacity_pos.mpr ⟨r,hr,fun ε he => ?_⟩
  filter_upwards [hh ε he] with n hn
  obtain ⟨D,b,c,hd,hb,hc,hs⟩ := hn
  obtain ⟨_,_,_,hB,hg⟩ := h.place hd
  obtain ⟨d,h1,h2,h3⟩ := hg.entanglement hc hs
  exact ⟨_,_,_,b,d,hB,hb,h1,h2,h3⟩

def testInput (f : Family X D.A) (U : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)) : Mat D.A :=
  Matrix.of (fun i j => U (f i j) 0)

/-- Restrict Eve's instrument to the implemented input subspace.
Discarding extra receiver outputs only enlarges the set of tests. -/
theorem restrict_split {f : Family X D.A} (hf : Normal X f) (R : Decoder Y D.B)
    (hr : R.output (N.run f) = choi D.K)
    {U : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)} (h : Split N U) :
    Side (pull D.K) (testInput (D := D) f U) := by
  obtain ⟨h1,h2⟩ := h f hf
  obtain ⟨K,hk⟩ := realize (R.pos h1)
  obtain ⟨V,hv⟩ := realize (R.pos h2)
  have he : choi D.K = choi K + ofMap (pull V) := by
    rw [map_choi,hk,hv,← hr]
    ext ⟨a,b⟩ ⟨d,e⟩
    simp only [Decoder.output,of_apply,Matrix.add_apply,Wire.run,map_sub,Matrix.sub_apply]
    abel
  refine ⟨pull K,⟨.pullback _,?_⟩,?_⟩
  · rw [pull_eq D.K K _ (.pullback V) he]
    exact .pullback _
  · rw [← forget_choi,hk]
    ext i j
    exact R.trace _ i j

lemma observe_encoder {a d : ℕ} (U : Fin a → Matrix D.A (Fin d) ℂ)
    (f : Family X D.A) (T : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)) (i : Fin d) :
    (T (encode U f i i) 0).re = chance U i (testInput (D := D) f T) := by
  have he := eval_encode f U ((LinearMap.proj (0 : Y.V)).comp T) i i
  exact congrArg Complex.re he

theorem lift_secret {f : Family X D.A} (hf : Normal X f) (R : Decoder Y D.B)
    (hr : R.output (N.run f) = choi D.K)
    {a d : ℕ} {U : Fin a → Matrix D.A (Fin d) ℂ}
    (hs : Private.Secret D U ε) : Secret N (fun i => encode U f i i) ε := by
  intro T ht
  have h := hs (fun i => testInput (D := D) f (T i))
    (fun i => restrict_split (D := D) hf R hr (ht i))
  simp only [observe_encoder (D := D)]
  exact h

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix Variance Variance.Channel Private Filter
open scoped ComplexOrder MatrixOrder ENNReal

variable {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

def measureK (Z : C → Mat B) (k : C × B) : Matrix C B ℂ :=
  Matrix.of fun x b => if k.1 = x then Z x k.2 b else 0

omit [DecidableEq B] in
lemma measure_diagonal (Z : C → Mat B) (i : C) (b e : B) :
    choi (measureK Z) (b,i) (e,i) = ((Z i)ᴴ * Z i) b e := by
  rw [choi,of_apply,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp [Matrix.mul_apply,measureK]
  · intro j _ hj
    simp [measureK,hj]
  · simp

theorem measure_realize (M : C → Mat B) (hm : ∀ i, Effect (M i)) (hs : ∑ i, M i = 1) :
    ∃ V : C × B → Matrix C B ℂ, (∑ j, (V j)ᴴ * V j = 1) ∧
      ∀ i, pull V (single i i 1) = M i := by
  choose Z hz using fun i => factor (hm i).1
  refine ⟨measureK Z,?_,?_⟩
  · ext b e
    rw [← choi_tp,← hs,Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => (measure_diagonal Z i b e).trans
      (congrArg (fun N : Mat B => N b e) (hz i).symm))
  intro i
  ext b e
  have h := congrArg (fun T : Mat (B × C) => T (b,i) (e,i)) (map_choi (measureK Z))
  rw [measure_diagonal,← hz] at h
  exact h

variable {X Y : System} {N : Wire X Y} {D : Device} {c e ε r : ℝ} {n : ℕ}

theorem Gate.secret (h : Gate N D c) (he : c ≤ e)
    (hs : Private.Sends D n r ε) :
    ∃ d : ℕ, 1 ≤ d ∧ r*n*Real.log 2 ≤ Real.log d ∧ PrivateCode N d (some e) ε := by
  obtain ⟨f,M,R,hf,h0,hm,hc,hr⟩ := h
  obtain ⟨d,a,U,Q,hd,hl,hu,hq,h1,hcorr,hsec⟩ := hs
  obtain ⟨V,hv,hmv⟩ := measure_realize Q hq h1
  refine ⟨d,hd,hl,(fun i => encode U f i i),R.post V hv,
    (fun i => (encode_normal hf U).restrict (fun _ : Unit => i)),
    (fun i => (encode_zero h0 hu i i).trans (Matrix.one_apply_eq i)),
    encode_budget hm hc hu he,?_,lift_secret hf R hr hsec⟩
  rw [← map_choi] at hr
  have hh := (R.post V hv).before N (R.after (.pullback _) hr V hv) U
  have hdiag (i : Fin d) :
      ((R.post V hv).read (N.act (encode U f i i)) i i).re =
        chance U i (pull D.K (Q i)) := by
    have hq := congrArg (fun m : Mat (Fin d × Fin d) => m (i,i) (i,i)) hh
    change (R.post V hv).read (N.act (encode U f i i)) i i =
      pull U (pull D.K (pull V (single i i 1))) i i at hq
    rw [hmv] at hq
    exact congrArg Complex.re hq
  unfold Correct
  simp only [hdiag]
  exact hcorr

theorem Implements.private_positive {S : Alphabet} (h : Implements N S)
    {E : ℝ} (hp : Private.Positive S E) : 0 < P N E := by
  obtain ⟨r,hr,hh⟩ := hp
  refine capacity_pos.mpr ⟨r,hr,fun ε he => ?_⟩
  filter_upwards [hh ε he] with n hn
  obtain ⟨D,b,c,hd,hb,hc,hs⟩ := hn
  obtain ⟨_,_,_,hB,hg⟩ := h.place hd
  obtain ⟨d,h1,h2,h3⟩ := hg.secret hc hs
  exact ⟨_,_,_,b,d,hB,hb,h1,h2,h3⟩

end GaussianActivation.Boson
end
