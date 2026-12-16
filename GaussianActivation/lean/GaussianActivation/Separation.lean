module

public import GaussianActivation.CompressionForm

@[expose] public section
noncomputable section

namespace GaussianActivation.Short
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {A F Y : Cross V}

def Covers (Y A : Cross V) : Prop := Symmetric Y ∧ ∀ x y, 2*A x y ≤ Y x x + Y y y

lemma Covers.flip (hf : Alternating F) (h : Covers Y F) : Covers Y (-F) := by
  refine ⟨h.1,?_⟩
  intro x y
  simpa only [LinearMap.neg_apply,← hf y x,add_comm] using h.2 y x

lemma scale_bound {r t y a f : ℝ} (hp : 2*|f| ≤ r+2*(t*f))
    (hm : 2*|f| ≤ r+2*(t*(-f))) (hu : r+2*(t*f) ≤ y-2*a) :
    2*f ≤ (1+|t|)⁻¹*r ∧ 2*a ≤ y-(1+|t|)⁻¹*r := by
  have hn : 2*|t| * |f| ≤ r-2*|f| := by
    rw [mul_assoc,← abs_mul,← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul,
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    refine abs_le.mpr ⟨?_,?_⟩ <;> linarith
  have h0 : 0 < 1+|t| := by positivity
  have hl : 2*|f| ≤ (1+|t|)⁻¹*r := (le_inv_mul_iff₀ h0).mpr (by linarith only [hn])
  refine ⟨(mul_le_mul_of_nonneg_left (le_abs_self f) (by norm_num)).trans hl,?_⟩
  have ht := mul_le_mul_of_nonneg_left hl (abs_nonneg t)
  have hv := neg_le_abs (t*f)
  rw [abs_mul] at hv
  have he : (1+|t|)*((1+|t|)⁻¹*r) = r := mul_inv_cancel_left₀ h0.ne' _
  linarith only [hu,ht,hv,he]

/-- A skew form coming from a single mode can be separated with exactly
enough noise to dominate it in both orientations. -/
theorem split [FiniteDimensional ℝ V] (hy : Symmetric Y)
    (ha : Alternating A) (hf : Alternating F) (hs : Simple F) (h : Both Y A F) :
    ∃ R S, Y = R + S ∧ Covers R A ∧ Covers S F := by
  by_cases h0 : ∃ u v, F u v ≠ 0
  · obtain ⟨u,v,h0⟩ := h0
    obtain ⟨R,T,hr,ht,hk,hcomp⟩ := compress hy ha hf h
    obtain ⟨t,he⟩ := simple_factor hs ht hk u v h0
    let S := (1+|t|)⁻¹ • R
    have hw (x y : V) : 2*F x y ≤ S x x + S y y ∧
        2*A x y ≤ (Y-S) x x + (Y-S) y y := by
      obtain ⟨hx,hx'⟩ := hcomp x y
      have hh := (hcomp y x).1
      rw [he] at hx hx' hh
      rw [hf y x,abs_neg,add_comm (R y y)] at hh
      obtain ⟨hb,hd⟩ := scale_bound hx hh hx'
      simp only [S,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      constructor <;> linarith only [hb,hd]
    have hs' : Symmetric S := fun x y => congrArg ((1+|t|)⁻¹ * ·) (hr x y)
    exact ⟨Y-S,S,(sub_add_cancel Y S).symm,⟨fun x y => congrArg₂ (· - ·) (hy x y) (hs' x y),
      fun x y => (hw x y).2⟩,⟨hs',fun x y => (hw x y).1⟩⟩
  push Not at h0
  exact ⟨Y,0,(add_zero Y).symm,⟨hy,fun x y => by simpa [h0] using h x y⟩,
    ⟨fun _ _ => rfl,fun x y => by simp [h0]⟩⟩

end GaussianActivation.Short
end
