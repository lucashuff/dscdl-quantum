module

public import UnitaryCapacity.Coding
public import UnitaryCapacity.Polar

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The dimension-dependent part of the decoder estimate, in coordinates
on the message system. The unused decoder register can have any finite
size and its cardinality does not enter the estimate. -/
namespace UnitaryCapacity.Decoder
open Operators Spectral Channel Coding Estimates
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B M E G I : Type*} [Fintype A] [Fintype B] [Fintype M]
    [Fintype E] [Fintype G] [Fintype I]

def columns (X : I → Matrix B M ℂ) : Matrix (B × M) I ℂ :=
  Matrix.of fun i j => X j i.1 i.2

omit [Fintype G] [Fintype I] in
theorem dot (X : I → Matrix B M ℂ) (Y : G → Matrix B M ℂ) (i : I) (g : G) :
    ((columns X)ᴴ*columns Y) i g=((X i)ᴴ*Y g).trace := by
  simp [columns,Matrix.mul_apply,Fintype.sum_prod_type_right,Matrix.trace,Matrix.diag]

theorem gram_hs (X : Matrix B M ℂ) : hsSq (X*Xᴴ)=hsSq (Xᴴ*X) := by
  rw [hsSq,hsSq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]

theorem gram_cauchy (X : Matrix A I ℂ) (Y : Matrix A G ℂ) :
    hsSq (Yᴴ*X)^2 ≤ hsSq (Xᴴ*X)*hsSq (Yᴴ*Y) := by
  have hh := inner_cauchy (X*Xᴴ) (Y*Yᴴ)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,gram_hs,gram_hs] at hh
  have hi : hsSq (Yᴴ*X)=((X*Xᴴ)*(Y*Yᴴ)).trace.re := by
    rw [hsSq,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc X Xᴴ,Matrix.trace_mul_comm X]
    simp only [Matrix.mul_assoc]
  rw [hi]
  exact le_trans (by rw [Complex.normSq_apply];nlinarith [sq_nonneg ((X*Xᴴ*(Y*Yᴴ)).trace.im)]) hh

theorem decoder_mass [DecidableEq B] {D : G → Matrix M B ℂ}
    (htp : ∑ j, (D j)ᴴ*D j=1) (W : Matrix B B ℂ) :
    (∑ g,∑ j, hsSq (D g*W*(D j)ᴴ))=hsSq W := by
  rw [Finset.sum_comm]
  have hh (j) : (∑ g,hsSq (D g*W*(D j)ᴴ))=hsSq (D j*Wᴴ) := by
    simp_rw [Matrix.mul_assoc,kraus_total htp]
    rw [← adjoint_sq (W*(D j)ᴴ),conjTranspose_mul,conjTranspose_conjTranspose]
  simp_rw [hh,kraus_total htp,adjoint_sq]

theorem decoder_cost [DecidableEq B] {D : G → Matrix M B ℂ}
    (htp : ∑ j, (D j)ᴴ*D j=1) (Z : Matrix B B ℂ) :
    let Y := columns (fun j => (D j*Z)ᴴ)
    hsSq (Yᴴ*Y) ≤ (Fintype.card M:ℝ)*hsSq (Z*Zᴴ) := by
  dsimp only
  rw [hsSq_entries,← decoder_mass htp (Z*Zᴴ)]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun j _ => ?_
  rw [dot,conjTranspose_conjTranspose,conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using trace_sq (D g*(Z*Zᴴ)*(D j)ᴴ)

theorem filtered_bound [DecidableEq B] {D : G → Matrix M B ℂ}
    (htp : ∑ j, (D j)ᴴ*D j=1) (Z : Matrix B B ℂ) (X : I → Matrix B M ℂ) :
    (∑ i, ∑ j, Complex.normSq (D j*Z*X i).trace)^2 ≤
      hsSq ((columns X)ᴴ*columns X) * ((Fintype.card M:ℝ)*hsSq (Z*Zᴴ)) := by
  let Y := columns (fun j => (D j*Z)ᴴ)
  have h := (gram_cauchy (columns X) Y).trans
    (mul_le_mul_of_nonneg_left (decoder_cost htp Z) (hsSq_nonneg _))
  have he : hsSq (Yᴴ*columns X) = ∑ i, ∑ j, Complex.normSq (D j*Z*X i).trace := by
    rw [hsSq_entries,Finset.sum_comm]
    simp only [Y,dot,conjTranspose_conjTranspose]
  rwa [he] at h

variable [DecidableEq E] [DecidableEq B]

theorem select_sum {i : I → E} (hi : Function.Injective i)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : ∑ a, w (i a) ≤ ∑ e,w e := by
  rw [← Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hw e

omit [DecidableEq B] in
theorem gram_entry (K : E → Matrix B A ℂ) {r : E → ℝ} (hr : ∀ e,0 < r e)
    (T : Matrix A M ℂ) (F : Matrix B B ℂ) (e f : E) :
    ((F*K e*T)ᴴ*(F*K f*T)).trace =
      (r f:ℂ)*weighted K r (T*Tᴴ) (Fᴴ*F) f e*(r e:ℂ) := by
  have h1 : (r e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr e).ne'
  have h2 : (r f:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr f).ne'
  have h : ((F*K e*T)ᴴ*(F*K f*T)).trace=(Fᴴ*F*(K f*(T*Tᴴ)*(K e)ᴴ)).trace := by
    rw [Matrix.trace_mul_comm,conjTranspose_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Fᴴ]
    simp only [Matrix.mul_assoc]
  rw [h,weighted_entry]
  field_simp

omit [DecidableEq B] in
theorem gram_cost {K : E → Matrix B A ℂ} {r : E → ℝ} (hr : ∀ e,0 < r e)
    {T : Matrix A M ℂ} {F : Matrix B B ℂ} {b : ℝ}
    (hf : hsSq (weighted K r (T*Tᴴ) (Fᴴ*F)) ≤ 1)
    {i : I → E} (hi : Function.Injective i) (hb : ∀ a, r (i a)^4 ≤ b) (hp : 0 ≤ b) :
    let X := columns (fun a => F*K (i a)*T)
    hsSq (Xᴴ*X) ≤ b := by
  let Z := weighted K r (T*Tᴴ) (Fᴴ*F)
  have h (a d : I) : Complex.normSq ((F*K (i a)*T)ᴴ*(F*K (i d)*T)).trace ≤
      b*Complex.normSq (Z (i d) (i a)) := by
    rw [gram_entry K hr,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,
      Complex.normSq_ofReal,mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    nlinarith [hb a,hb d,sq_nonneg (r (i a)^2-r (i d)^2)]
  dsimp only
  rw [hsSq_entries]
  simp only [dot]
  apply le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ => h a d)
  simp only [← Finset.mul_sum]
  apply le_trans _ ((mul_le_mul_of_nonneg_left hf hp).trans (mul_one b).le)
  apply mul_le_mul_of_nonneg_left _ hp
  rw [hsSq_entries,Finset.sum_comm]
  refine le_trans (b := ∑ d,∑ e,Complex.normSq (Z (i d) e)) (Finset.sum_le_sum fun d _ =>
    select_sum hi (w := fun e => Complex.normSq (Z (i d) e)) (fun _ => Complex.normSq_nonneg _)) ?_
  exact select_sum hi (w := fun f => ∑ e, Complex.normSq (Z f e))
    (fun _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem undo [DecidableEq M] {K : E → Matrix B A ℂ} {r : E → ℝ} (hr : ∀ e,0 < r e)
    {T : Matrix A M ℂ} {U P : Matrix B B ℂ} {b : ℝ}
    (hU : U.PosDef) (hP : P.IsHermitian)
    (hf : hsSq (weighted K r (T*Tᴴ) U) ≤ 1)
    {i : I → E} (hi : Function.Injective i) (hb : ∀ a, r (i a)^4 ≤ b) (hp : 0 ≤ b)
    {D : G → Matrix M B ℂ} (htp : ∑ j,(D j)ᴴ*D j=1) :
    (∑ a,∑ j, Complex.normSq (D j*(P*K (i a)*T)).trace)^2 ≤
      b*((Fintype.card M:ℝ)*hsSq (P*U⁻¹*P)) := by
  let F := cfc Real.sqrt U
  obtain ⟨hs,hf'⟩ := Polar.root_props hU.posSemidef
  have he : Fᴴ*F=U := (congrArg (fun Z => Z*F) hs.1.eq).trans hf'
  have hu : IsUnit F.det := by
    have h := (Matrix.isUnit_iff_isUnit_det _).mp hU.isUnit
    rw [← hf',Matrix.det_mul,IsUnit.mul_iff] at h
    exact h.1
  let Z := P*F⁻¹
  have hh : Z*Zᴴ=P*U⁻¹*P := by
    unfold Z
    rw [conjTranspose_mul,hP.eq,← he,Matrix.mul_inv_rev,Matrix.conjTranspose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have hc := gram_cost (K := K) (F := F) (T := T) hr (by rw [he]; exact hf) hi hb hp
  have h := (filtered_bound htp Z (fun a => F*K (i a)*T)).trans
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg _) (hsSq_nonneg _)))
  rw [hh] at h
  have hd (j a) : D j*Z*(F*K (i a)*T)=D j*(P*K (i a)*T) := by
    simp only [Z,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F⁻¹ F,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
  simpa only [hd] using h

end UnitaryCapacity.Decoder

