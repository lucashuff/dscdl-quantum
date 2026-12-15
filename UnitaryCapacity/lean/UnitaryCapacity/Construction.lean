module

public import UnitaryCapacity.Frames
public import UnitaryCapacity.Distance

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Construction of the two positive sign frames. All norms here are
operator norms except for the explicitly named Hilbert--Schmidt squares. -/
namespace UnitaryCapacity.Construction
open Operators Spectral Channel Frames Packing Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A I E : Type*} [Fintype A] [Fintype I] [Fintype E]
    [DecidableEq A] [DecidableEq I]

def signed (F : I → Matrix A A ℂ) (x : I → Bool) :=
  ∑ i, (Binary.sign (x i):ℂ) • F i

omit [Fintype A] [DecidableEq I] in
theorem split_signs (L : Option I → Matrix A A ℂ) (h : L none=1) (x : I → Bool) :
    signs L x = 1 + signed (fun i => L (some i)) x := by
  simp [signs,Fintype.sum_option,h,ch,signed]

omit [Fintype A] [DecidableEq A] [DecidableEq I] in
theorem signed_self {F : I → Matrix A A ℂ} (hF : ∀ i, (F i).IsHermitian) (x : I → Bool) :
    (signed F x).IsHermitian := by
  rw [Matrix.IsHermitian,signed,conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [(hF i).eq]

theorem signed_norm {F : I → Matrix A A ℂ}
    (hF : ∀ i, (F i).IsHermitian)
    (ho : ∀ i j, (F i*F j).trace=if i=j then 1 else 0)
    (x : I → Bool) : ‖signed F x‖ ≤ Real.sqrt (Fintype.card I) := by
  have he : hsGram F=1 := by
    ext i j
    simp only [hsGram,Matrix.of_apply,(hF i).eq,ho,Matrix.one_apply]
    split <;> simp
  apply Real.le_sqrt_of_sq_le
  refine (op_le_hs _).trans ?_
  rw [signed,← hsGram_form F (fun i => Binary.sign (x i)),he,Matrix.one_mulVec]
  simp [dotProduct,← sq,Binary.sign_sq]

omit [Fintype I] in
theorem single_norm {F : I → Matrix A A ℂ} (hF : ∀ i, (F i).IsHermitian)
    (ho : ∀ i j, (F i*F j).trace=if i=j then 1 else 0) (i : I) : ‖F i‖ ≤ 1 := by
  have h := op_le_hs (F i)
  simp only [hsSq,(hF i).eq,ho,ite_true,Complex.one_re] at h
  nlinarith

def centered (θ X : Matrix A A ℂ) := X - (θ*X).trace • (1 : Matrix A A ℂ)

theorem centered_self {θ X : Matrix A A ℂ} (ht : θ.IsHermitian) (hx : X.IsHermitian) :
    (centered θ X).IsHermitian := by
  rw [centered,← trace_real ht hx,Matrix.IsHermitian,conjTranspose_sub,
    conjTranspose_smul,hx.eq,conjTranspose_one]
  simp

theorem centered_norm [Nonempty A] {θ X : Matrix A A ℂ} (hp : θ.PosSemidef)
    (ht : θ.trace=1) (hx : X.IsHermitian) : ‖centered θ X‖ ≤ 2*‖X‖ := by
  refine (norm_sub_le X ((θ*X).trace • (1 : Matrix A A ℂ))).trans ?_
  rw [norm_smul,norm_one,mul_one,two_mul]
  exact add_le_add le_rfl (expectation_abs hp ht hx)

omit [DecidableEq I] in
theorem centered_signs (θ : Matrix A A ℂ) (F : I → Matrix A A ℂ)
    (g : ℝ) (x : I → Bool) :
    signed (fun i => (g:ℂ) • centered θ (F i)) x =
      (g:ℂ) • centered θ (signed F x) := by
  simp only [signed,centered,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    Finset.sum_smul,Finset.smul_sum,smul_sub,Finset.sum_sub_distrib,smul_smul,smul_eq_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring_nf

def R (θ : Matrix A A ℂ) (F : I → Matrix A A ℂ) (g : ℝ) : Option I → Matrix A A ℂ
  | none => θ
  | some i => (g:ℂ)⁻¹ • F i

def D (θ : Matrix A A ℂ) (F : I → Matrix A A ℂ) (g : ℝ) : Option I → Matrix A A ℂ
  | none => 1
  | some i => (g:ℂ) • centered θ (F i)

omit [Fintype I] [DecidableEq I] in
theorem frame_adjoint {θ : Matrix A A ℂ} {F : I → Matrix A A ℂ} (g : ℝ)
    (hθ : θ.IsHermitian) (hF : ∀ i, (F i).IsHermitian) :
    (∀ i, (D θ F g i).IsHermitian) ∧ (∀ i, (R θ F g i).IsHermitian) := by
  constructor
  · rintro (_|i)
    · exact Matrix.isHermitian_one
    simp [D,Matrix.IsHermitian,(centered_self hθ (hF i)).eq]
  · rintro (_|i)
    · exact hθ
    simp [R,Matrix.IsHermitian,(hF i).eq]

omit [Fintype I] in
theorem frame_dual {θ : Matrix A A ℂ} {F : I → Matrix A A ℂ} {g : ℝ}
    (ht : θ.trace=1) (hF : ∀ i, (F i).trace=0)
    (ho : ∀ i j, (F i*F j).trace=if i=j then 1 else 0) (hg : 0 < g)
    (i j : Option I) :
    (D θ F g i*R θ F g j).trace = if i=j then 1 else 0 := by
  have h : (g:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  cases i <;> cases j
  · simp [D,R,ht]
  · simp [D,R,hF]
  · simp [D,R,centered,Matrix.sub_mul,ht,Matrix.trace_mul_comm _ θ]
  · simp [D,R,centered,Matrix.sub_mul,hF,ho,h]

omit [DecidableEq A] in
theorem frame_scale {θ : Matrix A A ℂ} {F : I → Matrix A A ℂ} {g : ℝ}
    (ho : ∀ i j, (F i*F j).trace=if i=j then 1 else 0)
    (hg : g⁻¹^2=16*(Fintype.card I:ℝ)) (i j : I) :
    (R θ F g (some i)*R θ F g (some j)).trace =
      if i=j then 16*(Fintype.card I:ℂ) else 0 := by
  rw [R,R,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,ho,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,← Complex.ofReal_inv,
    ← Complex.ofReal_pow,hg]
  split <;> simp

theorem frame_norm [Nonempty A] {θ : Matrix A A ℂ} (hp : θ.PosSemidef) (ht : θ.trace=1)
    {F : I → Matrix A A ℂ} {g : ℝ} (hF : ∀ i, (F i).IsHermitian)
    (ho : ∀ i j, (F i*F j).trace=if i=j then 1 else 0)
    (hg : 0 < g) (hg' : g * Real.sqrt (Fintype.card I)=1/4) :
    (∀ x, ‖signed (fun i => D θ F g (some i)) x‖ ≤ 1/2) ∧
    (∀ i, ‖D θ F g (some i)‖ ≤ 2*g) := by
  constructor
  · intro x
    simp only [D]
    rw [centered_signs,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    have h := (centered_norm hp ht (signed_self hF x)).trans
      (mul_le_mul_of_nonneg_left (signed_norm hF ho x) (by norm_num : (0:ℝ) ≤ 2))
    exact (mul_le_mul_of_nonneg_left h hg.le).trans (by linarith)
  · intro i
    rw [D,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    have h := (centered_norm hp ht (hF i)).trans
      (mul_le_mul_of_nonneg_left (single_norm hF ho i) (by norm_num : (0:ℝ) ≤ 2))
    exact (mul_le_mul_of_nonneg_left h hg.le).trans (by linarith)

omit [DecidableEq I] in
theorem positive_signs {L : Option I → Matrix A A ℂ} (h : L none=1)
    (hs : ∀ i, (L (some i)).IsHermitian)
    (hn : ∀ x, ‖signed (fun i => L (some i)) x‖ < 1) (x : I → Bool) :
    (signs L x).PosDef := by
  rw [split_signs L h]
  exact strict_perturbation (signed_self hs _) (hn _)

omit [DecidableEq A] [DecidableEq I] in
theorem map_signs (K : E → Matrix A A ℂ) {D V : Option I → Matrix A A ℂ}
    (he : ∀ i, dual K (V (some i))=(Binary.z:ℂ) • D (some i)) (x : I → Bool) :
    dualL K (signed (fun i => V (some i)) x) =
      (Binary.z:ℂ) • signed (fun i => D (some i)) x := by
  simp only [signed,map_sum,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ • dual K (V (some i)) = _
  rw [he,smul_comm]

omit [DecidableEq I] in
theorem receiver_frame [Nonempty A] {K : E → Matrix A A ℂ}
    (hinv : Function.Bijective (dualL K)) (hn : ∀ X, ‖X‖ ≤ 2*‖dualL K X‖)
    {D : Option I → Matrix A A ℂ} (hd : ∀ i, (D i).IsHermitian)
    (hs : ∀ x, ‖signed (fun i => D (some i)) x‖ ≤ 1/2)
    {g : ℝ} (hg' : g*Real.sqrt (Fintype.card I)=1/4)
    (hD : ∀ i, ‖D (some i)‖ ≤ 2*g) :
    ∃ V : Option I → Matrix A A ℂ, V none=1 ∧
      (∀ i, dual K (V (some i))=(Binary.z:ℂ) • D (some i)) ∧
      (∀ x, (signs V x).PosDef) ∧ (∑ i, ‖V i‖^2) ≤ 2 := by
  choose W hW using fun i => hinv.2 ((Binary.z:ℂ) • D (some i))
  let V : Option I → Matrix A A ℂ := fun i => i.elim 1 W
  have he (i) : dual K (V (some i))=(Binary.z:ℂ) • D (some i) := hW i
  have hz : 0 < Binary.z := by norm_num [Binary.z]
  have hu : Binary.z < 1 := by norm_num [Binary.z]
  refine ⟨V,rfl,he,positive_signs rfl ?_ ?_,?_⟩
  · intro i
    apply hinv.1
    change dual K (V (some i))ᴴ=dual K (V (some i))
    rw [← dual_adj,he,conjTranspose_smul,(hd _).eq]
    simp
  · intro x
    refine lt_of_le_of_lt (hn _) ?_
    rw [map_signs K he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
    nlinarith [mul_le_mul_of_nonneg_left (hs x) hz.le]
  · have hw (i) : ‖V (some i)‖^2 ≤ (4*g)^2 := by
      have h := hn (V (some i))
      rw [show dualL K (V (some i)) = _ from hW i,norm_smul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hz] at h
      exact pow_le_pow_left₀ (norm_nonneg _) (by
        nlinarith [hD i,mul_le_mul_of_nonneg_right hu.le (norm_nonneg (D (some i)))]) 2
    rw [Fintype.sum_option,show V none=1 from rfl,norm_one,one_pow]
    have h := Finset.sum_le_sum (s := univ) (fun i _ => hw i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    have hh := congrArg (fun t : ℝ => t^2) hg'
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
    linarith

omit [Fintype I] in
theorem trace_match {K : E → Matrix A A ℂ} (htp : ∑ i,(K i)ᴴ*K i=1)
    {D V R : Option I → Matrix A A ℂ}
    (hD : D none=1) (hV : V none=1)
    (he : ∀ i, dual K (V (some i))=(Binary.z:ℂ) • D (some i))
    (hd : ∀ i j, (D i*R j).trace=if i=j then 1 else 0) (i j : Option I) :
    (V j*recv K (R i)).trace=(centre i j:ℂ) := by
  cases j with
  | none =>
    rw [hV,Matrix.one_mul,recv_trace htp,← Matrix.one_mul (R i),← hD,hd]
    cases i <;> simp [centre]
  | some j =>
    rw [trace_dual,he,Matrix.smul_mul,trace_smul,hd]
    cases i with
    | none => simp [centre]
    | some i => by_cases h : i=j <;> simp [centre,h,Ne.symm]

omit [DecidableEq I] in
theorem scale_exists (hm : 0 < (Fintype.card I:ℝ)) :
    ∃ g : ℝ, 0 < g ∧ g*Real.sqrt (Fintype.card I)=1/4 ∧
      g⁻¹^2=16*(Fintype.card I:ℝ) := by
  have h := Real.sqrt_pos.mpr hm
  refine ⟨(4*Real.sqrt (Fintype.card I))⁻¹,by positivity,?_,?_⟩
  · field_simp
  · rw [inv_inv,mul_pow,Real.sq_sqrt hm.le]
    norm_num

theorem frames [Nonempty A] {K : E → Matrix A A ℂ} (htp : ∑ i,(K i)ᴴ*K i=1)
    (hinv : Function.Bijective (dualL K)) (hn : ∀ X, ‖X‖ ≤ 2*‖dualL K X‖)
    {θ : Matrix A A ℂ} (hp : θ.PosSemidef) (ht : θ.trace=1)
    {F : I → Matrix A A ℂ} (hm : 0 < (Fintype.card I:ℝ))
    (hF : ∀ i, (F i).IsHermitian) (htt : ∀ i, (F i).trace=0)
    (ho : ∀ i j, (F i*F j).trace=if i=j then 1 else 0) :
    ∃ D R V : Option I → Matrix A A ℂ,
      R none=θ ∧ D none=1 ∧ V none=1 ∧
      (∀ i j, (D i*R j).trace=if i=j then 1 else 0) ∧
      (∀ i, (D i).IsHermitian) ∧ (∀ i, (R i).IsHermitian) ∧
      (∀ x, (signs D x).PosDef) ∧ (∀ y, (signs V y).PosDef) ∧
      (∀ i j, (V j*recv K (R i)).trace=(centre i j:ℂ)) ∧
      (∀ i j : I, (R (some i)*R (some j)).trace =
        if i=j then 16*(Fintype.card I:ℂ) else 0) ∧ (∑ j, ‖V j‖^2) ≤ 2 := by
  obtain ⟨g,hg,hg',hg''⟩ := scale_exists hm
  obtain ⟨hd,hr⟩ := frame_adjoint g hp.1 hF
  obtain ⟨hs,hs'⟩ := frame_norm hp ht hF ho hg hg'
  obtain ⟨V,hv,hv',hpos,hb⟩ := receiver_frame hinv hn hd hs hg' hs'
  have hdual := frame_dual ht htt ho hg
  exact ⟨D θ F g,R θ F g,V,rfl,rfl,hv,hdual,hd,hr,
    positive_signs rfl (fun i => hd (some i)) (fun x => (hs x).trans_lt (by norm_num)),
    hpos,trace_match htp rfl hv hv' hdual,frame_scale ho hg'',hb⟩

end UnitaryCapacity.Construction

