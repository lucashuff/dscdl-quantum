module

public import GaussianActivation.Regular

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Matrix PositiveKernel
open scoped InnerProductSpace ComplexConjugate

variable {X : System} {L : Type}

/-- Finite matrix labels are sufficient for an encoder but unnecessary
for this representation theorem. All families use a common representation. -/
def Represented (X : System) (f : Family X L) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (U : Regular X H) (v : L → H), ∀ i j x, ⟪v i,U.W x (v j)⟫_ℂ = f i j x

theorem Normal.translation {f : Family X L} (hf : Normal X f) (h : Law X)
    [Fact (PositiveKernel (characteristicKernel X f))] :
    ∃ U : Regular X (Hilbert (characteristicKernel X f)), ∀ i x,
      U.W x (ray (characteristicKernel X f) (i,0)) = ray (characteristicKernel X f) (i,x) := by
  let g := characteristicKernel X f
  let r := ray g
  have hi (i j : L) (x y : X.V) :
      ⟪r (i,x),r (j,y)⟫_ℂ = X.phase x y * f i j (y-x) := ray_ip _ _
  let w (x : X.V) (a : L × X.V) := X.phase a.2 x • r (a.1,x+a.2)
  have hw (x : X.V) (a b : L × X.V) : ⟪w x a,w x b⟫_ℂ = g a b := by
    unfold w
    rw [inner_smul_left,inner_smul_right,hi,add_sub_add_left_eq_sub,← mul_assoc (X.phase b.2 x),
      ← mul_assoc,h.translated]
    rfl
  have hc (i : L) : Continuous (fun x : X.V => r (i,x)) := by
    apply Schmidt.continuous_of_kernel
    simp only [hi]
    exact h.cont.mul ((hf.cont i i).comp (continuous_snd.sub continuous_fst))
  choose U hu using fun x => PositiveKernel.isometry (g := g) (w x) (hw x)
  have e (x : X.V) (i : L) (y : X.V) : U x (r (i,y)) = X.phase y x • r (i,x+y) :=
    hu x (i,y)
  have e0 (v : Hilbert g) : U 0 v = v := by
    refine by_rays (p := fun v => U 0 v = v) (isClosed_eq (U 0).continuous continuous_id)
      (map_zero _) (fun x y hx hy => by rw [map_add,hx,hy])
      (fun c x hx => by rw [map_smul,hx]) ?_ v
    rintro ⟨i,x⟩
    rw [hu]
    change X.phase x 0 • r (i,0+x) = r (i,x)
    rw [h.right_zero,one_smul,zero_add]
  have em (x y : X.V) (v : Hilbert g) :
      U x (U y v) = X.phase y x • U (x+y) v := by
    refine by_rays (p := fun v => U x (U y v) = X.phase y x • U (x+y) v)
      (isClosed_eq ((U x).continuous.comp (U y).continuous)
        ((U (x+y)).continuous.const_smul (X.phase y x))) (by simp) ?_ ?_ ?_ v
    · intro u v hu hv
      rw [map_add,map_add,hu,hv,map_add,smul_add]
    · intro c u he
      rw [map_smul,map_smul,he,map_smul,smul_comm]
    rintro ⟨i,z⟩
    change U x (U y (r (i,z))) = X.phase y x • U (x+y) (r (i,z))
    rw [e,map_smul,e,e,h.left,h.right,add_assoc,smul_smul,smul_smul]
    congr 1
    ring
  have ect (v : Hilbert g) : Continuous (fun x => U x v) := by
    refine continuous_action U ?_ v
    rintro ⟨i,y⟩
    simp only [hu]
    exact (h.cont.comp (continuous_const.prodMk continuous_id)).smul
      ((hc i).comp (continuous_id.add continuous_const))
  refine ⟨⟨U,e0,em,ect⟩,fun i x => ?_⟩
  change U x (r (i,0)) = r (i,x)
  rw [e,h.left_zero,one_smul,add_zero]

theorem Normal.represent {f : Family X L} (hf : Normal X f) (h : Law X) :
    Represented X f := by
  let g := characteristicKernel X f
  let : Fact (PositiveKernel g) := ⟨hf.positiveKernel⟩
  obtain ⟨U,hu⟩ := hf.translation h
  refine ⟨Hilbert g,inferInstance,inferInstance,inferInstance,U,fun i => ray g (i,0),?_⟩
  intro i j x
  unfold g
  rw [hu,ray_ip]
  simp only [characteristicKernel,h.left_zero,one_mul,sub_zero]

theorem matrix_bochner (h : Law X) (f : Family X L) : Normal X f ↔ Represented X f := by
  refine ⟨fun hf => hf.represent h,?_⟩
  rintro ⟨H,_,_,_,U,v,he⟩
  have hr := U.normal h v
  simpa only [he] using hr

end GaussianActivation.Boson
end
