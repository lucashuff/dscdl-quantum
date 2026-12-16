module

public import GaussianActivation.Shorting

@[expose] public section
noncomputable section

namespace GaussianActivation.Short
open LinearMap Module
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def Alternating (F : Cross V) : Prop := ∀ x y, F x y = -F y x

/-- The two-dimensional Plücker identity. We include the zero form. -/
def Simple (F : Cross V) : Prop :=
  ∀ u v x y, F u v * F x y = F u x * F v y - F u y * F v x

variable {A F Y T : Cross V}
lemma alternating_diag (h : Alternating F) (x : V) : F x x = 0 := by
  linarith only [h x x]

lemma simple_factor (h : Simple F)
    (ht : Alternating T) (hk : ∀ x, F x = 0 → ∀ y, T x y = 0)
    (u v : V) (h0 : F u v ≠ 0) :
    ∃ t : ℝ, ∀ x y, T x y = t * F x y := by
  have red (x y : V) : F u v*T x y = F u x*T v y - F v x*T u y := by
    let w := F u v • x - F u x • v + F v x • u
    have hw : F w = 0 := by
      ext z
      simp only [w,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
        LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply]
      linarith only [h u v x z]
    have hw' := hk w hw y
    simp only [w,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul] at hw'
    linarith only [hw']
  refine ⟨T u v / F u v,fun x y => ?_⟩
  have e := red x y
  have eu := red y u
  have ev := red y v
  rw [ht v u,alternating_diag ht] at eu
  rw [alternating_diag ht] at ev
  rw [ht v y,ht u y] at e
  field_simp
  apply mul_left_cancel₀ h0
  linear_combination (F u v)*e - F u x * ev + F v x * eu - T u v * h u v x y

end GaussianActivation.Short

namespace GaussianActivation.Short
open LinearMap Module
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Realification of Y+iA. -/
def double (Y A : Cross V) : Cross (V × V) :=
  let p := LinearMap.fst ℝ V V
  let q := LinearMap.snd ℝ V V
  Y.compl₁₂ p p + Y.compl₁₂ q q - A.compl₁₂ p q + A.compl₁₂ q p

def rot (x : V × V) : V × V := (-x.2,x.1)

variable {A F Y : Cross V}
lemma double_val (Y A : Cross V) (x y : V × V) :
    double Y A x y = Y x.1 y.1 + Y x.2 y.2 - A x.1 y.2 + A x.2 y.1 := rfl

lemma double_diag (ha : Alternating A) (Y : Cross V) (x y : V) :
    double Y A (x,y) (x,y) = Y x x + Y y y - 2*A x y := by
  simp only [double_val,ha y x]
  ring

lemma double_sym (hy : Symmetric Y) (ha : Alternating A) : Symmetric (double Y A) := by
  intro x y
  rw [double_val,double_val,hy x.1 y.1,hy x.2 y.2,ha x.1 y.2,ha x.2 y.1]
  ring

lemma double_rot (Y A : Cross V) (x y : V × V) :
    double Y A (rot x) (rot y) = double Y A x y := by
  simp only [double_val,rot,map_neg,LinearMap.neg_apply,neg_neg]
  ring

lemma double_cross (Y A : Cross V) (x y : V × V) :
    double Y A (rot x) y = -double Y A x (rot y) := by
  simp only [double_val,rot,map_neg,LinearMap.neg_apply]
  ring

end GaussianActivation.Short

namespace GaussianActivation.Short
open LinearMap Module
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {A F Y : Cross V}

def nullPair (F : Cross V) : Submodule ℝ (V × V) := (ker F).prod (ker F)

lemma rot_mem {x : V × V} (h : x ∈ nullPair F) : rot x ∈ nullPair F :=
  ⟨(ker F).neg_mem h.2,h.1⟩

lemma invariant {x u : V × V} (hf : Alternating F)
    (h : x-u ∈ nullPair F) : F x.1 x.2 = F u.1 u.2 := by
  have h1 : F (x.1-u.1) = 0 := h.1
  have h2 : F (x.2-u.2) = 0 := h.2
  rw [map_sub,sub_eq_zero] at h1 h2
  rw [h1,hf u.1 x.2,h2,hf u.2 u.1,neg_neg]

def Both (Y A F : Cross V) := ∀ x y,
  2*A x y + 2*|F x y| ≤ Y x x + Y y y

lemma realified (ha : Alternating A) (h : Both Y A F) (x : V × V) :
    2*|F x.1 x.2| ≤ double Y A x x := by
  obtain ⟨x,y⟩ := x
  rw [double_diag ha]
  exact le_sub_iff_add_le.mpr ((add_comm ..).le.trans (h x y))

def shift : (V × V) →ₗ[ℝ] V × V where
  toFun := rot
  map_add' x y := by simp [rot,add_comm]
  map_smul' t x := by simp [rot]

variable [FiniteDimensional ℝ V]

/-- Short on both copies of the radical of F. Keep representatives
linear on the real copy, and rotate them for the imaginary copy. -/
lemma compress (hy : Symmetric Y) (ha : Alternating A) (hf : Alternating F)
    (h : Both Y A F) :
    ∃ R T : Cross V, Symmetric R ∧ Alternating T ∧
      (∀ x, F x = 0 → ∀ y, T x y = 0) ∧
      ∀ x y, 2*|F x y| ≤ R x x + R y y + 2*T x y ∧
        R x x + R y y + 2*T x y ≤ Y x x + Y y y - 2*A x y := by
  let H := double Y A
  have hs : Symmetric H := double_sym hy ha
  have hp : Nonnegative H := fun w => le_trans (by positivity) (realified ha h w)
  obtain ⟨P,hP,hK⟩ := short hs hp (nullPair F)
  let U := P.comp (LinearMap.inl ℝ V V)
  let R := H.compl₁₂ U U
  let T := H.compl₁₂ U (shift.comp U)
  have hr (x y : V) : R x y = H (U x) (U y) := rfl
  have ht (x y : V) : T x y = H (U x) (rot (U y)) := rfl
  have hT : Alternating T := by
    intro x y
    rw [ht,ht,hs]
    exact double_cross Y A _ _
  refine ⟨R,T,fun x y => hs _ _,hT,?_,?_⟩
  · intro x hx y
    have hu : U x ∈ nullPair F := by
      have hx' : (x,(0:V)) ∈ nullPair F := ⟨hx,(ker F).zero_mem⟩
      have hh := (nullPair F).sub_mem hx' (hP (x,0))
      change P (x,0) ∈ nullPair F
      simpa only [sub_sub_cancel] using hh
    rw [hT,ht]
    change -H (P (y,0)) (rot (U x)) = 0
    rw [hK _ _ (rot_mem hu),neg_zero]
  intro x y
  let w := U x + rot (U y)
  have hw : (x,y) - w ∈ nullPair F := by
    have hx : (x,(0:V))-U x ∈ nullPair F := hP (x,0)
    have hyy : (y,(0:V))-U y ∈ nullPair F := hP (y,0)
    convert (nullPair F).add_mem hx (rot_mem hyy) using 1
    simp only [w,rot]
    ext <;> simp <;> abel
  have hor : ∀ z, z ∈ nullPair F → H w z = 0 := by
    intro z hz
    rw [show H w z = H (U x) z + H (rot (U y)) z from
      congrArg (fun l : V × V →ₗ[ℝ] ℝ => l z) (map_add H _ _)]
    rw [show H (rot (U y)) z = -H (U y) (rot z) from double_cross Y A _ _]
    change H (P (x,0)) z + -H (P (y,0)) (rot z) = _
    rw [hK _ _ hz,hK _ _ (rot_mem hz),neg_zero,add_zero]
  have hww : R x x + R y y + 2*T x y = H w w := by
    simp only [hr,ht,w,map_add,LinearMap.add_apply,hs (rot (U y)) (U x)]
    rw [show H (rot (U y)) (rot (U y)) = H (U y) (U y) from double_rot Y A _ _]
    ring
  rw [hww]
  constructor
  · have hh := realified ha h w
    rw [← invariant hf hw] at hh
    exact hh
  rw [← double_diag ha]
  change H w w ≤ H (x,y) (x,y)
  have hh := hp ((x,y) - w)
  have hb := hor _ hw
  simp only [map_sub,LinearMap.sub_apply,hs (x,y) w] at hh hb
  linarith only [hh,hb]

end GaussianActivation.Short
end
