module

public import UnitaryCapacity.Bias

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Application of the signed path to one site under an arbitrary
positive pair functional from the other sites. -/
namespace UnitaryCapacity.PauliStep
open PauliData Pauli Operators UnitaryCapacity.Path FourierBlocks Bias
open scoped ComplexOrder

variable {J : Type} [Fintype J]

theorem step (l : Interval)
    (hTheta : ∀ b,edge (initial l) ≤ b → b ≤ edge (PauliData.terminal l) →
      ∀ y z,(theta (G l b) y z).PosSemidef)
    {C : Matrix (J × Label) (J × Label) ℝ} (hc : C.PosSemidef)
    (hp : ∀ j k Z,(Local.pair P Z).PosSemidef → 0 ≤ Local.integrate C j k Z)
    {r : J → Label → ℝ} (h : ∀ j w,(avg P w).PosDef → 0 < ∑ i,r j i*w i) :
    let f := fun b => Local.test r (response b)
    let J₀ := fun b => energy C (G l b) (f b) (f b)
    J₀ (edge (initial l)) ≤ J₀ (edge (PauliData.terminal l)) := by
  intro f J₀
  have he : edge (initial l) ≤ edge (PauliData.terminal l) :=
    div_le_div_of_nonneg_right (increasing l).2.1.le (by norm_num)
  refine PathDerivative.monotone hc l f ?_ (Set.left_mem_Icc.mpr he)
    (Set.right_mem_Icc.mpr he) he
  intro b hb
  refine ⟨fun j k y z => hp j k _ ?_,fun j y => ?_,flip_bias l hb.1 hb.2 h,
    deriv l hb.1 hb.2 h⟩
  · rw [pair_pack]
    exact hTheta b hb.1 hb.2 y z
  · exact inv_pos.mpr (Real.sqrt_pos.mpr (h j _ (response_pd l hb.1 hb.2 y)))

def scale (a : Node) (d : Mask) (i j : Label) :=
  atNode a d i j/(edge a)^(degree d i j)

def first : Matrix LabelMask LabelMask ℝ := pack (scale 0)
def start := response (edge 0)
def finish := response 1

theorem initial_G (l : Interval) :
    G l (edge (initial l))=scale (initial l) := by
  funext d i j
  rw [G,initial_eq]
  rfl

theorem terminal_G (l : Interval) :
    G l (edge (PauliData.terminal l))=scale (PauliData.terminal l) := by
  funext d i j
  rw [G,terminal_eq]
  rfl

theorem last_scale : scale 4=atNode 4 := by
  funext d i j
  have he : edge 4=1 := by norm_num [edge,beta]
  simp only [scale,he,one_pow,div_one]

theorem comparison (hTheta : ∀ l b,edge (initial l) ≤ b →
      b ≤ edge (PauliData.terminal l) → ∀ y z,(theta (G l b) y z).PosSemidef)
    {C : Matrix (J × Label) (J × Label) ℝ} (hc : C.PosSemidef)
    (hp : ∀ j k Z,(Local.pair P Z).PosSemidef → 0 ≤ Local.integrate C j k Z)
    {r : J → Label → ℝ} (h : ∀ j w,(avg P w).PosDef → 0 < ∑ i,r j i*w i) :
    Local.cost C first (Local.test r start) (Local.test r start) ≤
      Local.cost C (Local.terminal finish) (Local.test r finish) (Local.test r finish) := by
  let w := fun a => Local.test r (response (edge a))
  let J₀ := fun a => Local.cost C (pack (scale a)) (w a) (w a)
  have h₁ (l : Interval) : J₀ (initial l) ≤ J₀ (PauliData.terminal l) := by
    have hs := step l (hTheta l) hc hp h
    dsimp only at hs
    rw [initial_G,terminal_G,outcome,outcome] at hs
    exact hs
  have h₂ : J₀ 0 ≤ J₀ 4 := (h₁ 0).trans ((h₁ 1).trans ((h₁ 2).trans (h₁ 3)))
  have he : edge 4=1 := by norm_num [edge,beta]
  dsimp only [J₀,w] at h₂
  rw [last_scale,final_pack,he] at h₂
  exact h₂

theorem first_psd : first.PosSemidef := by
  let l : Interval := 0
  have he : edge (initial l) ≤ edge (PauliData.terminal l) :=
    div_le_div_of_nonneg_right (increasing l).2.1.le (by norm_num)
  have h := pack_psd _ (G_psd l le_rfl he)
  rw [initial_G] at h
  exact h

theorem first_pair (hTheta : ∀ l b,edge (initial l) ≤ b →
      b ≤ edge (PauliData.terminal l) → ∀ y z,(theta (G l b) y z).PosSemidef)
    (y z : Mask) : (Local.pair P (Local.slice first y z)).PosSemidef := by
  let l : Interval := 0
  have he : edge (initial l) ≤ edge (PauliData.terminal l) :=
    div_le_div_of_nonneg_right (increasing l).2.1.le (by norm_num)
  have h := hTheta l _ le_rfl he y z
  rw [initial_G] at h
  rw [first,pair_pack]
  exact h

theorem start_pd (y : Mask) : (avg P (start y)).PosDef :=
  response_pd 0 le_rfl (div_le_div_of_nonneg_right (increasing 0).2.1.le (by norm_num)) y

theorem finish_pd (y : Mask) : (avg P (finish y)).PosDef := by
  rw [finish,response_eq]
  exact Bloch.test_effect (by norm_num [Path.u]) y

end UnitaryCapacity.PauliStep

