module

public import GaussianActivationFull.Pencil

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}


structure Solve (W J : Cross V) (t : ℝ) (r : V →ₗ[ℝ] ℝ) (x y : V) : Prop where
  re : ∀ z, W z x - t * J z y = r z
  im : ∀ z, W z y + t * J z x = 0

lemma Definite.surj [FiniteDimensional ℝ V] (hw : Definite W) :
    Function.Surjective W := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
  · refine (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_))
    intro x he
    by_contra hx
    have hh := hw.pos x hx
    rw [he,LinearMap.zero_apply] at hh
    exact lt_irrefl _ hh
  exact (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm

lemma solve [FiniteDimensional ℝ V] (hs : Alternating J) (hw : Definite W)
    (h : Covers W J) {t : ℝ} (ht : |t| < 1) (r : V →ₗ[ℝ] ℝ) :
    ∃ x y, Solve W J t r x y := by
  have hb := double_definite hs h hw ht
  obtain ⟨⟨x,y⟩,he⟩ := hb.surj (r.comp (.fst ℝ V V))
  refine ⟨x,y,fun z => ?_,fun z => ?_⟩
  · have hh := hb.sym (z,0) (x,y)
    rw [he] at hh
    simpa [double_val] using hh
  · have hh := hb.sym (0,z) (x,y)
    rw [he] at hh
    simpa [double_val] using hh

variable {r : V →ₗ[ℝ] ℝ} {x y : V} {t : ℝ}

lemma Solve.imag (H : Solve W J t r x y) (hw : Short.Symmetric W) (hj : Alternating J) :
    r y = 0 := by
  rw [← H.re,alternating_diag hj,hw]
  have hh := H.im x
  rw [alternating_diag hj] at hh
  linarith

lemma Solve.self (H : Solve W J t r x y) (hj : Alternating J) :
    W x x + W y y - 2*t*J x y = r x := by
  have hh := H.im y
  rw [hj y x] at hh
  linarith [H.re x]


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

variable {r : V →ₗ[ℝ] ℝ} {x y : V} {t : ℝ}

lemma Solve.maximal (H : Solve W J t r x y) (hj : Alternating J) (hw : Definite W)
    (h : Covers W J) (ht : |t| < 1) (z w : V) :
    2*r z - (W z z + W w w - 2*t*J z w) ≤ r x := by
  have hh := (double_definite hj h hw ht).nonneg (z-x,w-y)
  rw [double_diag (scalar_alt hj t)] at hh
  simp only [LinearMap.smul_apply,smul_eq_mul,map_sub,LinearMap.sub_apply] at hh
  rw [hw.sym x z,hw.sym y w,hj x w] at hh
  linarith [H.re z,H.im w,H.self hj]

def addDirection (W : Cross V) (r : V →ₗ[ℝ] ℝ) : Cross V :=
  W + r.smulRight r

lemma addDirection_val (W : Cross V) (r : V →ₗ[ℝ] ℝ) (x y : V) :
    addDirection W r x y = W x y + r x * r y := rfl

lemma addDirection_cover (h : Covers W J) (r : V →ₗ[ℝ] ℝ) : Covers (addDirection W r) J := by
  simp only [Covers,Short.Symmetric,addDirection_val]
  exact ⟨fun x y => by rw [h.1 x y,mul_comm],fun x y => by nlinarith [h.2 x y]⟩


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

open Matrix

variable {n : ℕ} {ι : Type}

variable [Fintype ι] [DecidableEq ι]

lemma det_update (M : Matrix ι ι ℂ) (u v : ι → ℂ) :
    det (M + vecMulVec (M *ᵥ u) v) = det M * (1 + ∑ i, v i * u i) := by
  let A : Matrix ι Unit ℂ := .of fun i _ => u i
  let B : Matrix Unit ι ℂ := .of fun _ i => v i
  have e : M + vecMulVec (M *ᵥ u) v = M * (1 + A * B) := by
    rw [mul_add,mul_one,← Matrix.mul_assoc]
    congr 1
    ext i j
    simp [vecMulVec_apply,mul_apply,A,B,mulVec,dotProduct]
  rw [e,det_mul,det_one_add_mul_comm,det_unique (1+B*A)]
  simp [mul_apply,A,B]

omit [DecidableEq ι] in
lemma recombine (b : Basis ι ℝ V) (r : V →ₗ[ℝ] ℝ) (x : V) :
    (∑ i, (r (b i) : ℂ) * ↑(b.repr x i)) = (r x:ℂ) := by
  have e := congrArg r (b.sum_repr x)
  rw [map_sum] at e
  simp only [map_smul,smul_eq_mul] at e
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
  rw [← e]
  simp [mul_comm]


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

open Matrix

variable {n : ℕ} {ι : Type}

variable [Fintype ι]
variable {r : V →ₗ[ℝ] ℝ} {x y : V} {t : ℝ}

def expansion (b : Basis ι ℝ V) (x y : V) (i : ι) :=
  ↑(b.repr x i) + Complex.I * ↑(b.repr y i)

lemma expand_pair (b : Basis ι ℝ V) (x y : V) (s : V →ₗ[ℝ] ℝ) :
    (∑ i, ↑(s (b i)) * expansion b x y i) = ↑(s x) + Complex.I * ↑(s y) := by
  simp only [expansion,mul_add,Finset.sum_add_distrib,recombine]
  rw [← recombine b s y,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma Solve.expanded (H : Solve W J t r x y) (b : Basis ι ℝ V) :
    pencil W J t b *ᵥ expansion b x y = fun i => ↑(r (b i)) := by
  funext i
  rw [mulVec,dotProduct]
  simp only [pencil_apply,add_mul,mul_assoc (↑t * Complex.I : ℂ),Finset.sum_add_distrib,
    ← Finset.mul_sum,expand_pair]
  have he := congrArg Complex.ofReal (H.im (b i))
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero] at he
  rw [← H.re,Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination Complex.I * he + (↑t * ↑(J (b i) y)) * Complex.I_sq

theorem Solve.ratio [FiniteDimensional ℝ V] (H : Solve W J t r x y)
    (hj : Canonical J) (hw : Short.Symmetric W)
    {m : ℕ} (D : Reduction W J n) (E : Reduction (addDirection W r) J m) :
    poly E.ν t = poly D.ν t * (1 + r x) := by
  let b := Module.finBasis ℝ V
  have hc : Fintype.card (Fin (finrank ℝ V)) = finrank ℝ V := Fintype.card_fin _
  have e := det_update (pencil W J t b) (expansion b x y) (fun i => ↑(r (b i)))
  rw [H.expanded,expand_pair,H.imag hw hj.alt,Complex.ofReal_zero,mul_zero,add_zero] at e
  have he : pencil W J t b + vecMulVec (fun i => (r (b i) : ℂ)) (fun i => ↑(r (b i))) =
      pencil (addDirection W r) J t b := by
    ext i j
    rw [Matrix.add_apply,pencil_apply,pencil_apply,addDirection_val,vecMulVec_apply,Complex.ofReal_add,
      Complex.ofReal_mul]
    ring
  rw [he,det_pencil E t b hc,det_pencil D t b hc,mul_assoc] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
  exact mul_left_cancel₀ (det_skew_ne hj b) e


end GaussianActivation.Williamson

end
