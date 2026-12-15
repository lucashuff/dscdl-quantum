module

public import UnitaryCapacity.Decoder
public import UnitaryCapacity.Signs

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The sign ensemble. No probability or asymptotic assumption enters
the two identities and the Gram variance inequality. -/
namespace UnitaryCapacity.Arrays
open Operators Binary Signs
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B M J : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype J]
    [DecidableEq A] [DecidableEq M]

def signs (s : A × M → Bool) : Matrix A M ℂ :=
  Matrix.of fun a i => sign (s (a,i))

omit [Fintype M] in
theorem bilinear (X : Matrix A A ℂ) (s : A × M → Bool) (i j : M) :
    ((signs s)ᴴ*X*signs s) i j-(if i=j then X.trace else 0)=
      ∑ u : A × A,term (u.1,i) (u.2,j) (X u.1 u.2) s := by
  have h (a b : A) :
      star (signs s a i)*X a b*signs s b j =
        term (a,i) (b,j) (X a b) s + (if a=b ∧ i=j then X a b else 0) := by
    by_cases he : a=b ∧ i=j
    · rcases he with ⟨rfl,rfl⟩
      cases hx : s (a,i) <;> simp [term,signs,hx,sign]
    · simp [term,signs,Prod.mk.injEq,he]
      ring
  rw [sub_eq_iff_eq_add]
  simp only [Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul,h,Finset.sum_add_distrib,
    Fintype.sum_prod_type_right]
  congr 1
  by_cases h' : i=j
  · simp [h',Matrix.trace,Matrix.diag]
  · simp [h']

theorem bilinear_mean (X : Matrix A A ℂ) (i j : M) :
    (∑ s : A × M → Bool,((signs s)ᴴ*X*signs s) i j)=
      (Fintype.card (A × M → Bool):ℂ)*(if i=j then X.trace else 0) := by
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  simp_rw [bilinear X]
  rw [Finset.sum_comm]
  simp only [Signs.first,Finset.sum_const_zero]

theorem mean_hs (T : Matrix B A ℂ) :
    (∑ s : A × M → Bool,hsSq (T*signs s))=
      (Fintype.card (A × M → Bool):ℝ)*((Fintype.card M:ℝ)*hsSq T) := by
  have h : (∑ s : A × M → Bool,((signs s)ᴴ*(Tᴴ*T)*signs s).trace)=
      (Fintype.card (A × M → Bool):ℂ)*((Fintype.card M:ℂ)*(Tᴴ*T).trace) := by
    simp only [Matrix.trace,Matrix.diag_apply]
    rw [Finset.sum_comm]
    simp only [bilinear_mean,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [mul_left_comm]
    rfl
  simp only [hsSq,conjTranspose_mul,Matrix.mul_assoc,← Complex.re_sum]
  simp only [Matrix.mul_assoc] at h
  rw [h]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]

open Decoder

def bundle (W : J → Matrix B A ℂ) (s : A × M → Bool) : Matrix B (M × J) ℂ :=
  Matrix.of fun b u => (W u.2*signs s) b u.1

def gram (W : J → Matrix B A ℂ) := (columns W)ᴴ*columns W

omit [Fintype J] [DecidableEq A] in
theorem gram_entry (W : J → Matrix B A ℂ) (e f : J) :
    gram W e f = ((W e)ᴴ*W f).trace := dot _ _ _ _

omit [DecidableEq A] in
theorem gram_psd (W : J → Matrix B A ℂ) : (gram W).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq A] in
theorem gram_trace (W : J → Matrix B A ℂ) :
    (gram W).trace.re=∑ e,hsSq (W e) := by
  simp only [Matrix.trace,Matrix.diag_apply,gram_entry,Complex.re_sum,hsSq]

omit [Fintype M] [Fintype J] [DecidableEq A] [DecidableEq M] in
theorem bundle_gram (W : J → Matrix B A ℂ) (s : A × M → Bool) (i j : M) (e f : J) :
    ((bundle W s)ᴴ*bundle W s) (i,e) (j,f) =
      ((signs s)ᴴ*((W e)ᴴ*W f)*signs s) i j := by
  have h : (W e*signs s)ᴴ*(W f*signs s)=(signs s)ᴴ*((W e)ᴴ*W f)*signs s := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [← h]
  rfl

theorem bundle_mean (W : J → Matrix B A ℂ) :
    (∑ s : A × M → Bool,hsSq (bundle W s))=
      (Fintype.card (A × M → Bool):ℝ)*((Fintype.card M:ℝ)*(gram W).trace.re) := by
  have h (s : A × M → Bool) : hsSq (bundle W s)=∑ e,hsSq (W e*signs s) := by
    simp only [hsSq_entries,bundle,Fintype.sum_prod_type_right,Matrix.of_apply]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_comm,gram_trace]
  simp_rw [mean_hs,← Finset.mul_sum]

omit [Fintype J] in
theorem entry_var (W : J → Matrix B A ℂ) (u v : M × J) :
    (∑ s : A × M → Bool,Complex.normSq
      (((bundle W s)ᴴ*bundle W s-((1 : Matrix M M ℂ) ⊗ₖ gram W)) u v)) ≤
      (Fintype.card (A × M → Bool):ℝ)*(2*hsSq ((W u.2)ᴴ*W v.2)) := by
  obtain ⟨i,e⟩ := u
  obtain ⟨j,f⟩ := v
  have h := Signs.second (fun t : A × A => ((W e)ᴴ*W f) t.1 t.2) i j
  rw [Fintype.sum_prod_type (f := fun t : A × A => Complex.normSq (((W e)ᴴ*W f) t.1 t.2))]
    at h
  simp only [Matrix.sub_apply,bundle_gram,Matrix.kroneckerMap_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,gram_entry,bilinear,hsSq_entries]
  exact h

theorem variance (W : J → Matrix B A ℂ) :
    (∑ s : A × M → Bool,hsSq ((bundle W s)ᴴ*bundle W s-((1 : Matrix M M ℂ) ⊗ₖ gram W))) ≤
      (Fintype.card (A × M → Bool):ℝ)*(2*(Fintype.card M:ℝ)^2 *
        (∑ e,∑ f,hsSq ((W e)ᴴ*W f))) := by
  simp only [hsSq_entries (A := M × J) (B := M × J)]
  rw [Finset.sum_comm]
  have h (u : M × J) :
      (∑ s : A × M → Bool,∑ v,Complex.normSq
        (((bundle W s)ᴴ*bundle W s-((1 : Matrix M M ℂ) ⊗ₖ gram W)) u v)) ≤
        ∑ v : M × J, (Fintype.card (A × M → Bool):ℝ)*(2*hsSq ((W u.2)ᴴ*W v.2)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun _ _ => entry_var W u _
  refine (Finset.sum_le_sum fun u _ => h u).trans_eq ?_
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

end UnitaryCapacity.Arrays

