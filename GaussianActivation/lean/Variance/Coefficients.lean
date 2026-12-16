module

public import Variance.Response
public import Variance.Output
public import Variance.Limit

@[expose] public section

noncomputable section
namespace Variance.Coefficients

open Matrix Channel Windows Operator Response Receiver Limit Frequency
open scoped ComplexConjugate
variable {A B I q l p : Type*} [Fintype A] [Fintype B] [Fintype I]
    [Fintype q] [Fintype l] [Fintype p]
    {K : I → Matrix B A ℂ} {u : A → ℂ}

/-- The coefficient matrix of the channel's Stinespring image. -/
def output (K : I → Matrix B A ℂ) (u : A → ℂ) : Matrix B I ℂ :=
  of fun b i => (K i *ᵥ u) b

def encode (Q : q → Op A) (x : q → ℝ) (H : ℝ → ℝ) (u : A → ℂ) :=
  multiplier Q (fun i => asComplex H (x i)) *ᵥ u

omit [Fintype B] [Fintype I] in
lemma output_add (K : I → Matrix B A ℂ) (u v : A → ℂ) :
    output K (u+v) = output K u + output K v := by
  ext b i
  simp [output, mulVec_add]

lemma encode_add (Q : q → Op A) (x : q → ℝ) (H G J : ℝ → ℝ) (u : A → ℂ)
    (h : ∀ t, H t + G t = J t) :
    encode Q x H u + encode Q x G u = encode Q x J u := by
  simp only [encode, ← add_mulVec, multiplier_add,asComplex, ← Complex.ofReal_add, h]

lemma ket_inner (X Y : Matrix B I ℂ) :
    inner ℂ (ket X) (ket Y) = ∑ i, star (fun b => X b i) ⬝ᵥ (fun b => Y b i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [dotProduct, Fintype.sum_prod_type, ket, WithLp.ofLp_toLp, Pi.star_apply]
  exact Finset.sum_comm

omit [Fintype I] in
lemma left_column (R : Op B) (K : I → Matrix B A ℂ) (u : A → ℂ) (i : I) :
    (fun b => (R * output K u) b i) = R *ᵥ (K i *ᵥ u) := by
  funext b
  rfl

lemma left_inner (R S : Op B) (K : I → Matrix B A ℂ) (u v : A → ℂ) :
    inner ℂ (ket (R * output K u)) (ket (S * output K v)) =
      star u ⬝ᵥ (pull K (Rᴴ*S) *ᵥ v) := by
  rw [ket_inner,pull_apply, Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [left_column,left_column]
  simp only [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

lemma ket_trace (X : Matrix B I ℂ) :
    (Entropy.tr (Entropy.retained X) : ℂ) = inner ℂ (ket X) (ket X) := by
  have hh : (Entropy.retained X).IsHermitian := isHermitian_mul_conjTranspose_self _
  have ht : conj (Entropy.retained X).trace = (Entropy.retained X).trace := by
    change star (Entropy.retained X).trace = _
    rw [← trace_conjTranspose, hh.eq]
  rw [Entropy.tr, Complex.conj_eq_iff_re.mp ht, ket_inner]
  simp only [Entropy.retained, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    dotProduct, Pi.star_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma output_mass [DecidableEq A] [DecidableEq B]
    (hK : ∑ i, (K i)ᴴ * K i = 1) (u : A → ℂ) :
    (Entropy.tr (Entropy.retained (output K u)) : ℂ) = star u ⬝ᵥ u := by
  rw [ket_trace]
  simpa only [Matrix.one_mul,conjTranspose_one,pull_one K hK, one_mulVec] using
    left_inner 1 1 K u u

variable [DecidableEq A] [DecidableEq B] [DecidableEq q] [DecidableEq l] [DecidableEq p]
    {Q : q → Op A} {L : l → Op B} {P : p → Op B}

lemma encode_inner (hQ : Resolution Q) (x : q → ℝ) (H G : ℝ → ℝ) (u v : A → ℂ) :
    star (encode Q x H u) ⬝ᵥ encode Q x G v =
      star u ⬝ᵥ multiplier Q (fun i => ((H (x i) * G (x i) : ℝ) : ℂ)) *ᵥ v := by
  rw [encode,encode, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ.star,hQ.mul]
  simp [asComplex]

lemma separate (hQ : Resolution Q) (x : q → ℝ) (H G : ℝ → ℝ)
    (h : ∀ t, H t * G t = 0) (u : A → ℂ) :
    star (encode Q x H u) ⬝ᵥ encode Q x G u = 0 := by
  rw [encode_inner hQ]
  simp [multiplier,h]

theorem pair_mass (hK : ∑ i, (K i)ᴴ * K i = 1) (hQ : Resolution Q)
    (x : q → ℝ) (H G J : ℝ → ℝ) (hj : ∀ t, H t + G t = J t)
    (hd : ∀ t, H t * G t = 0) (u : A → ℂ) :
    mass u Q x (fun t => ((J t ^ 2 : ℝ) : ℂ)) =
      (Entropy.weight (output K (encode Q x H u)) (output K (encode Q x G u)) : ℂ) := by
  have hsq (t) : J t ^ 2 = H t * H t + G t * G t := by
    rw [← hj]
    linarith only [hd t]
  have htr (X Y : Matrix B I ℂ) : Entropy.weight X Y =
      Entropy.tr (Entropy.retained X) + Entropy.tr (Entropy.retained Y) := by
    rw [Entropy.weight,Entropy.tr,trace_add,Complex.add_re]; rfl
  rw [htr,Complex.ofReal_add,output_mass hK,output_mass hK,
    encode_inner hQ, encode_inner hQ, ← dotProduct_add, ← add_mulVec,multiplier_add]
  simp only [mass, expect, LinearMap.coe_mk, AddHom.coe_mk,hsq, Complex.ofReal_add]

def transform (X : Matrix B I ℂ) : Op B →ₗ[ℂ] Experiment.Vec (B × I) where
  toFun T := ket (T * X)
  map_add' T U := by rw [Matrix.add_mul]; ext; rfl
  map_smul' z T := by rw [Matrix.smul_mul]; ext; rfl

def filterAt (η j : ℝ) (P : p → Op B) (L : l → Op B) (z : p → ℝ) (y : l → ℝ) (x : ℝ) :=
  multiplier P (fun i => wave (z i/(2*j)*x)) * multiplier L (fun i => readout η x (y i))

omit [DecidableEq B] [DecidableEq p] [DecidableEq l] in
lemma read_eq (η j : ℝ) (P : p → Op B) (L : l → Op B) (z : p → ℝ) (y : l → ℝ)
    (x : ℝ) (X : Matrix B I ℂ) :
    Output.read η j P L z y X x = ket (filterAt η j P L z y x * X) := by
  have he := congrArg (transform X) (pieces_sum P L (fun i => z i/(2*j))
    (fun i => Variance.Normal.pulse η (y i)) x)
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

lemma shift (z j x u : ℝ) :
    conj (wave (z/(2*j)*x)) * wave (z/(2*j)*u) = tone (Comparison.difference j x u) z := by
  change conj (tone (z/(2*j)) x) * tone (z/(2*j)) u = _
  rw [tone_conj, ← tone_add, Comparison.difference,tone,tone]
  congr 1
  ring

lemma filter_product (hP : Resolution P) (hL : Resolution L)
    (η j : ℝ) (z : p → ℝ) (y : l → ℝ) (x u : ℝ) :
    (filterAt η j P L z y x)ᴴ * filterAt η j P L z y u =
      multiplier L (fun i => readout η x (y i)) *
      multiplier P (fun i => tone (Comparison.difference j x u) (z i)) *
      multiplier L (fun i => readout η u (y i)) := by
  unfold filterAt
  rw [conjTranspose_mul, hL.star, hP.star, Matrix.mul_assoc, ← Matrix.mul_assoc
    (multiplier P _), hP.mul]
  simp only [shift,readout,Complex.conj_ofReal,Matrix.mul_assoc]

theorem physical_inner (hQ : Resolution Q) (hP : Resolution P) (hL : Resolution L)
    (K : I → Matrix B A ℂ) (u : A → ℂ) (η j : ℝ)
    (w : q → ℝ) (z : p → ℝ) (y : l → ℝ) (H : ℝ → ℝ) (x t : ℝ) :
    let Z := Output.read η j P L z y (output K (encode Q w H u))
    inner ℂ (Z x) (Z t) =
      physical K u Q L P w y z (Comparison.difference j x t)
        (asComplex H) (readout η x) (readout η t) (asComplex H) := by
  dsimp only
  rw [read_eq,read_eq,left_inner,filter_product hP hL]
  unfold physical ordered
  rw [Matrix.mul_assoc (multiplier Q _), expect_mul, hQ.star, ← mulVec_mulVec]
  simp only [asComplex,Complex.conj_ofReal,encode]

end Variance.Coefficients
end
