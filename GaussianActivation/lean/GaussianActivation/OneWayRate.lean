module

public import GaussianActivation.RegisterDistance

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Filter
open scoped Topology ENNReal
variable {X Y : System} {f : (X.prod Y).V → ℂ} {n d : ℕ} {ε δ : ℝ}

/-- A one-way experiment on the whole block. The two tolerances
are independent. The auxiliary and public spaces can vary with n. -/
def Attains (X Y : System) (f : (X.prod Y).V → ℂ) (n d : ℕ) (ε δ : ℝ) : Prop :=
  0 < d ∧ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (R : Regular ((copies X n).prod (copies Y n)) H) (v : H) (T : Type) (_ : MeasurableSpace T)
    (A : Register R.left v d T) (B : Receiver (copies Y n) (Fin d) T),
      Purifies R v (iid X Y f n) ∧ A.error B ≤ ε ∧ A.distance ≤ δ

def bitsPerCopy (n d : ℕ) := Real.log d / ((n : ℝ)*Real.log 2)

/-- Arbitrary diverging block lengths are allowed. -/
def Achieves (X Y : System) (f : (X.prod Y).V → ℂ) (r : ℝ) : Prop :=
  ∃ (n d : ℕ → ℕ) (ε δ : ℕ → ℝ),
    Tendsto n atTop atTop ∧ (∀ i, Attains X Y f (n i) (d i) (ε i) (δ i)) ∧
    Tendsto ε atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
    r ≤ liminf (fun i => bitsPerCopy (n i) (d i)) atTop

def keyRate (X Y : System) (f : (X.prod Y).V → ℂ) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : Achieves X Y f r, ENNReal.ofReal r

/-- Exact risk bound, for a fixed block length and separate errors. -/
lemma Attains.bound (h : Attains X Y f n d ε δ) (hx : Law X) (hy : Law Y)
    {g} (he : Extends (copies X n) (copies Y n) (iid X Y f n) g) :
    1 - ε ≤ 1 / (d : ℝ) + δ := by
  obtain ⟨_,H,_,_,_,R,v,T,_,A,B,hv,ha,hb⟩ := h
  have hs := he.register_bound (copies_law hx n) (copies_law hy n) hv A B
  unfold Register.error at ha
  linarith only [hs,ha,hb]

lemma vanishing {d : ℕ → ℕ} {ε δ : ℕ → ℝ} (hd : ∀ i, 0 < d i)
    (h : ∀ i, 1 - ε i ≤ 1 / (d i : ℝ) + δ i)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ i in atTop, d i = 1 := by
  filter_upwards [hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hδ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i hi hj
  change ε i < 1/4 at hi
  change δ i < 1/4 at hj
  by_contra hn
  have ht : (2:ℝ) ≤ d i := by exact_mod_cast (show 2 ≤ d i by have := hd i; omega)
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ht
  linarith only [h i,hu,hi,hj]

theorem zero_of_eventually_one
    (h : ∀ (n d : ℕ → ℕ) (ε δ : ℕ → ℝ),
      (∀ i, Attains X Y f (n i) (d i) (ε i) (δ i)) →
      Tendsto ε atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) → ∀ᶠ i in atTop, d i = 1) :
    keyRate X Y f = 0 := by
  refine le_antisymm (iSup_le fun r => iSup_le fun hr => ?_) bot_le
  obtain ⟨n,d,ε,δ,_,ha,hε,hδ,hl⟩ := hr
  have hz : Tendsto (fun i => bitsPerCopy (n i) (d i)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h n d ε δ ha hε hδ] with i hi
    simp [bitsPerCopy,hi]
  rw [hz.liminf_eq] at hl
  exact (ENNReal.ofReal_eq_zero.mpr hl).le

end GaussianActivation.OneWay
end
