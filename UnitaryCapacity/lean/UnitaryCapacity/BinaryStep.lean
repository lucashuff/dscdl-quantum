module

public import UnitaryCapacity.SignsLocal
public import UnitaryCapacity.Hybrid

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The binary site meets both positivity tests for mixed products.
The classical Gram matrix incorporates all characters above order one
through the packing inequality. -/
namespace UnitaryCapacity.BinaryStep
open Operators Local BinaryArray SignsLocal
open Packing
open scoped ComplexOrder

variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype J]

def law (β : ℝ) (x y X Y : Bits I) :=
  ∏ t,Binary.law β (x t) (y t) (X t) (Y t)

def kernel (β : ℝ) : Matrix (Basis I) (Basis I) ℝ :=
  Matrix.of fun r s => ∑ x,∑ X,ch r.1 x * law β x r.2 X s.2 * ch s.1 X

theorem initial : kernel (I := I) Binary.v=classicalGram := by
  ext r s
  exact (classical_entries r s).symm

theorem final : kernel (I := I) 1=terminal (reply 1) := by
  ext ⟨i,y⟩ ⟨l,z⟩
  have he (x X : Bits I) : law 1 x y X z =
      if y=z then noise 1 x y*noise 1 X y/2^Fintype.card I else 0 :=
    Binary.terminal_prod x y X z
  simp only [kernel,terminal,of_apply,he]
  by_cases h : y=z
  · simp only [h,ite_true,SignsLocal.card]
    have h₀ : (2:ℝ)^Fintype.card I ≠ 0 := by positivity
    calc
      _ = (∑ x,ch i x * noise 1 x z)*(∑ X,ch l X * noise 1 X z)/2^Fintype.card I := by
        simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [average,average];field_simp
  simp [h]

theorem pair_first {D : Option I → Matrix A A ℂ} (hd : ∀ x,(Frames.signs D x).PosDef)
    (y z : Bits I) :
    (pair D (slice classicalGram y z)).PosSemidef := by
  let W (r : Bits I × Bits I) := law Binary.v r.1 y r.2 z
  let Z (r : Bits I × Bits I) (i l) := ch i r.1*ch l r.2
  have he : slice classicalGram y z=fun i l => ∑ r,W r*Z r i l := by
    funext i l
    rw [← initial]
    simp only [slice,kernel,of_apply,Fintype.sum_prod_type,W,Z,mul_assoc,mul_comm]
  rw [he,pair_sum]
  refine Matrix.posSemidef_sum _ (fun r _ =>
    (pair_rank D (f := fun i => ch i r.1) (g := fun i => ch i r.2)
      (hd r.1).posSemidef (hd r.2).posSemidef).smul ?_)
  exact Complex.nonneg_iff.mpr ⟨Finset.prod_nonneg fun _ _ =>
    Binary.law_nonneg ⟨le_rfl,Binary.v_lt.le⟩ _ _ _ _,rfl⟩

def cross (C : Matrix (J × Option I) (J × Option I) ℝ) : Cross I J :=
  Matrix.of fun r s => integrate C r.1 s.1 (fun i l => ch i r.2*ch l s.2)

omit [Fintype J] in
theorem contract (C : Matrix (J × Option I) (J × Option I) ℝ) (β : ℝ)
    (j k : J) (y z : Bits I) :
    integrate C j k (slice (kernel β) y z)=
      ∑ x,∑ X,cross C (j,x) (k,X)*law β x y X z := by
  simp only [integrate,slice,kernel,cross,of_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Context.swap_four]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem permute {B : Type} [Fintype B] (f : J → J → B → B → B → B → ℝ) :
    (∑ j,∑ k,∑ y,∑ z,∑ x,∑ X,f j k y z x X) =
    ∑ u : (J × B) × B,∑ w : (J × B) × B,f u.1.1 w.1.1 u.2 w.2 u.1.2 w.1.2 := by
  let g (j k : J) (u w : B × B) := f j k u.2 w.2 u.1 w.1
  calc
    _ = ∑ j,∑ k,∑ u,∑ w,g j k u w := by
      simp only [g,Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j,∑ u,∑ k,∑ w,g j k u w :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [g,Fintype.sum_prod_type]

theorem convert_cost (C : Matrix (J × Option I) (J × Option I) ℝ)
    (r : J → Option I → ℝ) (β : ℝ) :
    cost C (kernel β) (test r (reply β)) (test r (reply β))=
    value (cross C) (distribution r) (fun _ => β) := by
  simp only [cost,contract,test,← SignsLocal.smooth,Finset.sum_mul]
  rw [permute]
  rfl

theorem transition {D : Option I → Matrix A A ℂ} (hd : ∀ x,(Frames.signs D x).PosDef) :
    Hybrid.Transition D classicalGram (reply Binary.v) (reply 1) := by
  intro J _ C hc hpair r hr
  have h₁ : (cross C).PosSemidef :=
    transport_psd hc (fun _ (x : Bits I) i => ch i x)
  have h₂ (u w : Index I J) : 0 ≤ cross C u w :=
    hpair _ _ _ (pair_rank D (f := fun i => ch i u.2) (g := fun i => ch i w.2)
      (hd u.2).posSemidef (hd w.2).posSemidef)
  have h₃ (j : J) (x : Bits I) : 0 < distribution r j x :=
    div_pos (hr j _ (hd x)) (by positivity)
  rw [← initial,← final,convert_cost,convert_cost]
  exact BinaryArray.compare h₁ h₂ h₃

end UnitaryCapacity.BinaryStep

