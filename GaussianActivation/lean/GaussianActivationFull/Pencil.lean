module

public import GaussianActivationFull.ThermalIntegral

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

open Matrix

variable {n : ℕ} {ι : Type}

def combine (W J : Cross V) (a c : ℂ) (f : ι → V) : Matrix ι ι ℂ :=
  .of fun i j => a * (W (f i) (f j) : ℂ) + c * (J (f i) (f j) : ℂ)

def pencil (W J : Cross V) (t : ℝ) (f : ι → V) := combine W J 1 (↑t * Complex.I) f

def skewMatrix (J : Cross V) (f : ι → V) : Matrix ι ι ℂ := .of fun i j => J (f i) (f j)

lemma pencil_apply (t : ℝ) (f : ι → V) (i j) :
    pencil W J t f i j = (W (f i) (f j) : ℂ) + ↑t * Complex.I * ↑(J (f i) (f j)) := by
  rw [pencil,combine,of_apply,one_mul]

def cell (u c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![u,c;-c,u]

def parts (x : ℂ) : Fin 2 → ℂ := ![↑x.re,↑x.im]

lemma det_cell (u c : ℂ) : det (cell u c) = u^2 + c^2 := by
  rw [cell,det_fin_two]
  simp
  ring

lemma cell_pair (u c x y : ℂ) :
    (∑ j, (∑ i, parts x i * cell u c i j) * parts y j) =
    u * ↑(⟪x,y⟫_ℂ).re + c * ↑(⟪x,y⟫_ℂ).im := by
  simp [parts,cell,Fin.sum_univ_two,RCLike.inner_apply,Complex.mul_re,Complex.mul_im]
  ring


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

open Matrix

variable {n : ℕ} {ι : Type}

def components (D : Reduction W J n) (f : ι → V) : Matrix (Fin 2 × Fin n) ι ℂ :=
  .of fun u i => parts (D.coord (f i) u.2) u.1

lemma factor (D : Reduction W J n) (a c : ℂ) (f : ι → V) :
    combine W J a c f = (components D f)ᵀ *
      (blockDiagonal fun k => cell (a * D.ν k) c) * components D f := by
  ext i j
  rw [combine,of_apply,D.real,D.skew,Complex.ofReal_sum,Complex.ofReal_sum,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,mul_apply,Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_mul,← mul_assoc,← cell_pair]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_apply,transpose_apply,components,of_apply,Fintype.sum_prod_type,
    blockDiagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma det_full (D : Reduction W J n) (a c : ℂ) (f : (Fin 2 × Fin n) → V) :
    det (combine W J a c f) = (det (components D f))^2 *
      ∏ k, ((a * D.ν k)^2 + c^2) := by
  rw [factor D,det_mul,det_mul,det_transpose,det_blockDiagonal]
  simp_rw [det_cell]
  ring

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

open Matrix

variable {n : ℕ} {ι : Type}

lemma det_coord (D : Reduction W J n) (t : ℝ) (f : (Fin 2 × Fin n) → V) :
    det (pencil W J t f) = det (skewMatrix J f) * (poly D.ν t:ℂ) := by
  have e : skewMatrix J f = combine W J 0 1 f := by ext; simp [skewMatrix,combine]
  rw [pencil,e,det_full D,det_full D]
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),one_pow,zero_add,
    Finset.prod_const_one,mul_one,one_mul,poly,Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow,Complex.I_sq,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_pow]
  ring

variable [Fintype ι] [DecidableEq ι]

theorem det_pencil (D : Reduction W J n) (t : ℝ) (f : ι → V)
    (hf : Fintype.card ι = finrank ℝ V) :
    det (pencil W J t f) = det (skewMatrix J f) * (poly D.ν t:ℂ) := by
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin 2 × Fin n) = Fintype.card ι
    by rw [hf,dimension D,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
  rw [← det_submatrix_equiv_self e,← det_submatrix_equiv_self e (skewMatrix J f)]
  exact det_coord D t (f ∘ e)

lemma det_skew_ne (h : Canonical J) (b : Basis ι ℝ V) :
    det (skewMatrix J b) ≠ 0 := by
  have hh : LinearMap.BilinForm.Nondegenerate J := by
    exact ⟨fun x hx => h.sep x hx,fun x hx => h.sep x fun y =>
      (h.alt x y).trans (by rw [hx,neg_zero])⟩
  have hn := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hh
  have he := Complex.ofRealHom.map_det (LinearMap.BilinForm.toMatrix b J)
  have hm : skewMatrix J b = Complex.ofRealHom.mapMatrix (LinearMap.BilinForm.toMatrix b J) := by
    ext i j
    simp [skewMatrix,RingHom.mapMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
  rw [hm,← he]
  exact Complex.ofReal_ne_zero.mpr hn


end GaussianActivation.Williamson

end
