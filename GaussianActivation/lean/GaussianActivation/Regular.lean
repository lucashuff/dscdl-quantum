module

public import GaussianActivation.WeylLaw

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Matrix
open scoped InnerProductSpace ComplexConjugate

/-- A strongly continuous Weyl representation, with arbitrary multiplicity.
The Weyl law itself supplies the inverse at -x. -/
structure Regular (X : System) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  W : X.V → H →ₗᵢ[ℂ] H
  zero : ∀ v, W 0 v = v
  mul : ∀ x y v, W x (W y v) = X.phase y x • W (x+y) v
  cont : ∀ v, Continuous fun x => W x v

variable {X : System} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type}

lemma Regular.inverse (U : Regular X H) (h : Law X) (x : X.V) (v : H) :
    U.W x (U.W (-x) v) = v := by
  have he := h.left (-x) x x
  rw [neg_add_cancel,h.left_zero,X.diag,mul_one] at he
  rw [U.mul,← he,add_neg_cancel,U.zero,one_smul]

lemma Regular.pairing (U : Regular X H) (h : Law X) (x y : X.V) (v w : H) :
    ⟪U.W x v,U.W y w⟫_ℂ = X.phase x y * ⟪v,U.W (y-x) w⟫_ℂ := by
  have he : U.W y w = U.W x (X.phase x y • U.W (y-x) w) := by
    rw [map_smul,U.mul,h.swap x (y-x),h.subtract,← h.swap x y,smul_smul,
      h.collapse,one_smul,show x+(y-x)=y by abel]
  rw [he,LinearIsometry.inner_map_map,inner_smul_right]

theorem Regular.normal (U : Regular X H) (h : Law X) (v : L → H) :
    Normal X (fun i j x => ⟪v i,U.W x (v j)⟫_ℂ) := by
  refine ⟨fun _ _ => continuous_const.inner (U.cont _),?_⟩
  intro I _ a x
  convert (Form.vacuum_positive H).gram (fun i => U.W (x i) (v (a i))) using 1
  ext i j
  exact (U.pairing h _ _ _ _).symm

def characteristicKernel (X : System) (f : Family X L)
    (a b : L × X.V) := X.phase a.2 b.2 * f a.1 b.1 (b.2-a.2)

lemma Normal.positiveKernel {f : Family X L} (h : Normal X f) :
    PositiveKernel (characteristicKernel X f) :=
  fun i => h.pos (fun j => (i j).1) (fun j => (i j).2)

lemma Law.translated (h : Law X) (u x y : X.V) :
    conj (X.phase x u) * (X.phase y u * X.phase (u+x) (u+y)) = X.phase x y := by
  rw [← h.swap,h.left,h.right,h.right,X.diag,one_mul]
  calc
    _ = X.phase u x * X.phase x u * (X.phase y u * X.phase u y) * X.phase x y := by ring
    _ = _ := by rw [h.collapse,h.collapse,one_mul,one_mul]

end GaussianActivation.Boson
end
