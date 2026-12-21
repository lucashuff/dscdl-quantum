module

public import GaussianActivationFull.Area

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

def axes (J : Cross V) (x y : V) : V →ₗ[ℝ] ℂ where
  toFun z := (J z y:ℂ) + Complex.I * (J x z:ℂ)
  map_add' a b := by
    simp only [map_add,LinearMap.add_apply,Complex.ofReal_add]
    ring
  map_smul' r a := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul,RingHom.id_apply]
    ring

lemma axes_re (J : Cross V) (x y z : V) : (axes J x y z).re = J z y := by
  change ((J z y : ℂ) + Complex.I * (J x z : ℂ)).re = _
  simp

lemma axes_im (J : Cross V) (x y z : V) : (axes J x y z).im = J x z := by
  change ((J z y : ℂ) + Complex.I * (J x z : ℂ)).im = _
  simp

def place (x y : V) : ℂ →ₗ[ℝ] V :=
  Complex.reLm.smulRight x + Complex.imLm.smulRight y

lemma place_apply (x y : V) (z : ℂ) : place x y z = z.re • x + z.im • y := rfl

variable {ν : ℝ} {x y : V}

lemma Pair.coordinates (p : Pair W J ν x y) (h : Canonical J) (z : ℂ) :
    axes J x y (place x y z) = z := by
  apply Complex.ext <;> first | rw [axes_re] | rw [axes_im]
  all_goals simp only [place_apply,map_add,LinearMap.add_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul,p.unit,alternating_diag h.alt,mul_one,mul_zero,
    add_zero,zero_add]

def split (f : V →ₗ[ℝ] U) (g : U →ₗ[ℝ] V) (h : ∀ z, f (g z) = z) :
    V ≃ₗ[ℝ] U × LinearMap.ker f where
  toFun z := (f z,⟨z-g (f z),by rw [LinearMap.mem_ker,map_sub,h,sub_self]⟩)
  invFun p := g p.1 + p.2.val
  left_inv z := add_sub_cancel _ _
  right_inv := by
    rintro ⟨u,z⟩
    apply Prod.ext
    · exact (map_add f _ _).trans (by rw [h,LinearMap.mem_ker.mp z.property,add_zero])
    · apply Subtype.ext
      change g u + z.val - g (f (g u + z.val)) = z.val
      rw [map_add,h,LinearMap.mem_ker.mp z.property,add_zero,add_sub_cancel_left]
  map_add' z w := by
    apply Prod.ext (map_add f _ _)
    apply Subtype.ext
    change z+w-g (f (z+w)) = z-g (f z)+(w-g (f w))
    rw [map_add,map_add]
    abel
  map_smul' r z := by
    apply Prod.ext (map_smul f _ _)
    apply Subtype.ext
    change r • z - g (f (r • z)) = r • (z-g (f z))
    rw [map_smul,map_smul,smul_sub]

abbrev planeKer (J : Cross V) (x y : V) := (axes J x y).ker

def Pair.splitOff (p : Pair W J ν x y) (h : Canonical J) :=
  split (axes J x y) (place x y) (p.coordinates h)

lemma Pair.dimension [FiniteDimensional ℝ V] (p : Pair W J ν x y) (h : Canonical J) :
    finrank ℝ V = 2 + finrank ℝ (planeKer J x y) := by
  rw [(p.splitOff h).finrank_eq,Module.finrank_prod,Complex.finrank_real_complex]

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

variable {ν : ℝ} {x y : V}

lemma from_ker (z : planeKer J x y) :
    J z y = 0 ∧ J x z = 0 := by
  have hh : axes J x y z = 0 := LinearMap.mem_ker.mp z.property
  rw [← axes_re J x,← axes_im J x y,hh]
  exact ⟨rfl,rfl⟩

lemma ker_zero (h : Canonical J) (z : planeKer J x y) (a : ℂ) :
    J z (place x y a) = 0 := by
  simp only [place_apply,map_add,map_smul,smul_eq_mul,h.alt z.val x,
    (from_ker z).1,(from_ker z).2,neg_zero,mul_zero,add_zero]

def restrict (W : Cross V) (K : Submodule ℝ V) := W.compl₁₂ K.subtype K.subtype

lemma Definite.restrict (h : Definite W) (K : Submodule ℝ V) :
    Definite (restrict W K) :=
  ⟨fun x y => h.sym x y,fun x hx => h.pos x (fun hz => hx (Subtype.ext hz))⟩

lemma Pair.canonical_restrict (p : Pair W J ν x y) (h : Canonical J) :
    Canonical (restrict J (planeKer J x y)) := by
  refine ⟨fun u v => h.alt u v,?_⟩
  intro u hu
  apply Subtype.ext
  apply h.sep
  intro z
  obtain ⟨⟨a,w⟩,rfl⟩ := (p.splitOff h).symm.surjective z
  change J u (place x y a + w.val) = 0
  rw [map_add,ker_zero h,zero_add]
  exact hu w

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

variable {ν : ℝ} {x y : V}

lemma Pair.J_place (p : Pair W J ν x y) (h : Canonical J) (a b : ℂ) :
    J (place x y a) (place x y b) = (⟪a,b⟫_ℂ).im := by
  simp only [place_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,h.alt y x,p.unit,alternating_diag h.alt,RCLike.inner_apply,
    Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma Pair.W_place (p : Pair W J ν x y) (h : Canonical J) (a b : ℂ) :
    W (place x y a) (place x y b) = ν * (⟪a,b⟫_ℂ).re := by
  simp only [place_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,p.first,p.second,p.unit,alternating_diag h.alt,RCLike.inner_apply,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma Pair.W_zero (p : Pair W J ν x y) (z : planeKer J x y) (a : ℂ) :
    W z (place x y a) = 0 := by
  simp only [place_apply,map_add,map_smul,smul_eq_mul,p.first,p.second,
    (from_ker z).1,(from_ker z).2,mul_zero,add_zero]

lemma Pair.split_gram (p : Pair W J ν x y) (h : Canonical J) (hw : Definite W) (u v : V) :
    J u v = (⟪(p.splitOff h u).1,(p.splitOff h v).1⟫_ℂ).im +
      restrict J (planeKer J x y) (p.splitOff h u).2 (p.splitOff h v).2 ∧
    W u v = ν * (⟪(p.splitOff h u).1,(p.splitOff h v).1⟫_ℂ).re +
      restrict W (planeKer J x y) (p.splitOff h u).2 (p.splitOff h v).2 := by
  obtain ⟨⟨a,z⟩,rfl⟩ := (p.splitOff h).symm.surjective u
  obtain ⟨⟨b,w⟩,rfl⟩ := (p.splitOff h).symm.surjective v
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change J (place x y a + z.val) (place x y b + w.val) =
      (⟪a,b⟫_ℂ).im + J z w ∧
    W (place x y a + z.val) (place x y b + w.val) =
      ν * (⟪a,b⟫_ℂ).re + W z w
  simp only [map_add,LinearMap.add_apply,h.alt (place x y a) w.val,
    hw.sym (place x y a) w.val,ker_zero h,p.W_zero,p.J_place h,p.W_place h,neg_zero,
    add_zero,zero_add,and_self]

end GaussianActivation.Williamson

end
