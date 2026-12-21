module

public import GaussianActivationFull.UnitGain

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {D : Data} {M Z : Three →ₗ[ℝ] Three}

lemma UnitGain.onto (g : UnitGain D M Z) : Function.Surjective M := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
  apply (omega_canonical Three).sep
  intro y
  rw [← g.symmetric,hx,← map_zero M,g.symmetric,map_zero,LinearMap.zero_apply]

def tests (b : Fin 3 → Vec) : Fin 3 ⊕ Fin 3 → Three :=
  Sum.elim (fun i => join (b i) 0) (fun j => join 0 (b j))

def picks (g : UnitGain D M Z) (b : Fin 3 → Vec) (i : Fin 3 ⊕ Fin 3) :=
  (g.onto (tests b i)).choose

lemma picked (g : UnitGain D M Z) (b : Fin 3 → Vec) (i : Fin 3 ⊕ Fin 3) :
    M (picks g b i) = tests b i := (g.onto _).choose_spec

lemma pulled (g : UnitGain D M Z) (b : Fin 3 → Vec) (W : Cross Three) (i j : Fin 3 ⊕ Fin 3) :
    output M Z W (picks g b i) (picks g b j) =
      W (tests b i) (tests b j) + D.noise (tests b i) (tests b j) := by
  rw [output_apply,← g.covariance,picked,picked]

lemma pulled_skew (g : UnitGain D M Z) (b : Fin 3 → Vec) (i j : Fin 3 ⊕ Fin 3) :
    omega Three (picks g b i) (picks g b j) = D.skew (tests b i) (tests b j) := by
  rw [← g.symmetric,picked,picked]

lemma three_finrank : finrank ℝ Three = 6 := by
  rw [(WithLp.linearEquiv 2 ℝ (Fixed.Modes × ℂ)).finrank_eq,Module.finrank_prod,Complex.finrank_real_complex,
    (unpack 2).finrank_eq,finrank_pi_fintype]
  simp
end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma skew_det (X : Matrix ι ι ℂ) :
    det (fromBlocks 0 X (-Xᵀ) 0) = (det X)^2 := by
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks (0 : Matrix ι ι ℂ) 1 (-1) 0
  let T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks (1 : Matrix ι ι ℂ) 1 0 1
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks (1 : Matrix ι ι ℂ) 0 (-1) 1
  have hJ : det J = 1 := by
    have he : J = T * S * T := by simp [J,T,S,fromBlocks_multiply]
    rw [he,det_mul,det_mul]
    simp [T,S]
  have hh : fromBlocks 0 X (-Xᵀ) 0 =
      (fromBlocks X 0 0 (1 : Matrix ι ι ℂ)) * J * fromBlocks Xᵀ 0 0 (1 : Matrix ι ι ℂ) := by
    simp [J,fromBlocks_multiply]
  rw [hh,det_mul,det_mul,hJ,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,det_transpose,
    det_one,mul_one,mul_one,pow_two]

def imaginary (Q P L : Matrix ι ι ℂ) (t : ℝ) :=
  fromBlocks Q ((↑t * Complex.I : ℂ) • L) ((-(↑t * Complex.I) : ℂ) • Lᵀ) P

lemma remove_i (Q P L : Matrix ι ι ℂ) (t : ℝ) :
    det (imaginary Q P L t) = det (fromBlocks Q ((t:ℂ) • L) ((t:ℂ) • Lᵀ) P) := by
  let I : Matrix ι ι ℂ := (-Complex.I) • (1:Matrix ι ι ℂ)
  let S := fromBlocks (1:Matrix ι ι ℂ) 0 0 I
  have he : imaginary Q P L t * S =
      S * fromBlocks Q ((t:ℂ) • L) ((t:ℂ) • Lᵀ) P := by
    simp only [imaginary,S,I,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.mul_one,Matrix.one_mul,zero_add,add_zero,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,smul_zero]
    rw [show -Complex.I*((t:ℂ)*Complex.I) = t by
      rw [mul_comm,mul_neg,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_neg],
      mul_neg]
  have hn : det S ≠ 0 := by
    unfold S I
    rw [det_fromBlocks_zero₂₁,det_smul,det_one,mul_one,one_mul]
    exact pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  apply mul_right_cancel₀ hn
  rw [← det_mul,he,det_mul,mul_comm]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sextic (Q P L : Matrix ι ι ℝ) (t : ℝ) :=
  det (fromBlocks Q (t • L) (t • Lᵀ) P)

def cast (M : Matrix ι ι ℝ) := Complex.ofRealHom.mapMatrix M

lemma cast_val (M : Matrix ι ι ℝ) (i j : ι) : cast M i j = (M i j : ℂ) := by
  rw [cast,RingHom.mapMatrix_apply,map_apply]
  rfl

lemma cast_det (M : Matrix ι ι ℝ) : det (cast M) = ((det M:ℝ):ℂ) :=
  (Complex.ofRealHom.map_det M).symm

lemma cast_sextic (Q P L : Matrix ι ι ℝ) (t : ℝ) :
    det (imaginary (cast Q) (cast P) (cast L) t) = (sextic Q P L t : ℂ) := by
  rw [remove_i,sextic,← cast_det]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [cast_val,Matrix.smul_apply]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {D : Data} {M Z : Three →ₗ[ℝ] Three}

def LR (D : Data) (b : Fin 3 → Vec) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i j => D.L (b i) (b j)

def QQ (D : Data) (b : Fin 3 → Vec) (W : Cross Three) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i j => W (join (b i) 0) (join (b j) 0) + D.Y (b i) (b j)

def PP (D : Data) (b : Fin 3 → Vec) (W : Cross Three) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i j => W (join 0 (b i)) (join 0 (b j)) + D.Y (b i) (b j)

@[simp] lemma L_zero (x : Vec) : D.L x 0 = 0 := by simp [Data.L,dotR,rot]
@[simp] lemma zero_L (x : Vec) : D.L 0 x = 0 := by simp [Data.L,dotR]
@[simp] lemma Y_zero (x : Vec) : D.Y x 0 = 0 := by simp [Data.Y,dotR]
@[simp] lemma zero_Y (x : Vec) : D.Y 0 x = 0 := by simp [Data.Y,dotR]

lemma skew_blocks (g : UnitGain D M Z) (b : Fin 3 → Vec) :
    skewMatrix (omega Three) (picks g b) =
      fromBlocks 0 (cast (LR D b)) (-(cast (LR D b))ᵀ) 0 := by
  ext i j
  cases i <;> cases j <;> simp [skewMatrix,pulled_skew,tests,Data.skew,cast_val,LR]

lemma pencil_blocks (g : UnitGain D M Z) (b : Fin 3 → Vec) {W : Cross Three}
    (h : Short.Symmetric W) (hc : ∀ x y, W (join x 0) (join 0 y) = 0) (t : ℝ) :
    pencil (output M Z W) (omega Three) t (picks g b) =
      imaginary (cast (QQ D b W)) (cast (PP D b W)) (cast (LR D b)) t := by
  have h' (x y) : W (join 0 y) (join x 0) = 0 := (h _ _).trans (hc x y)
  ext i j
  cases i <;> cases j <;>
    simp [pencil_apply,pulled,pulled_skew,tests,Data.skew,Data.noise,imaginary,cast_val,
      LR,QQ,PP,Matrix.smul_apply,hc,h']

theorem reduced_determinant (g : UnitGain D M Z) (b : Fin 3 → Vec) {W : Cross Three}
    (h : Short.Symmetric W) (hc : ∀ x y, W (join x 0) (join 0 y) = 0)
    (hp : Covers (output M Z W) (omega Three)) (t : ℝ) :
    sextic (QQ D b W) (PP D b W) (LR D b) t =
      (det (LR D b))^2 * discriminant hp t := by
  have he := det_pencil (spec hp) t (picks g b) (by simp [three_finrank])
  rw [pencil_blocks g b h hc,skew_blocks,skew_det,cast_det,cast_sextic] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  exact he

end GaussianActivation.Loss

end
