module

public import UnitaryCapacity.Frames

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Quantitative estimates for the reference-line residual. All spectral scales
are fourth roots of eigenvalues. None of the estimates uses a lower bound
on an environmental eigenvalue. -/
namespace UnitaryCapacity.Estimates
open Operators Channel Packing Frames
open scoped ComplexOrder

section Hilbert
variable {I A B C : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype C]

theorem cauchy (x y : I → ℂ) :
    Complex.normSq (∑ i, x i * y i) ≤
      (∑ i, Complex.normSq (x i)) * (∑ i, Complex.normSq (y i)) := by
  simp_rw [Complex.normSq_eq_norm_sq]
  have h := norm_sum_le univ (fun i => x i * y i)
  simp_rw [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))

theorem inner_cauchy (X Y : Matrix A B ℂ) :
    Complex.normSq (Xᴴ * Y).trace ≤ hsSq X * hsSq Y := by
  have h := cauchy (fun i : B × A => star (X i.2 i.1)) (fun i => Y i.2 i.1)
  simp only [Fintype.sum_prod_type, Complex.star_def,Complex.normSq_conj] at h
  rw [hsSq_entries,hsSq_entries, Finset.sum_comm (f := fun i j => Complex.normSq (X i j)),
    Finset.sum_comm (f := fun i j => Complex.normSq (Y i j))]
  simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply,conjTranspose_apply,Complex.star_def] using h

theorem adjoint_sq (X : Matrix A B ℂ) : hsSq Xᴴ = hsSq X := by
  rw [hsSq,conjTranspose_conjTranspose,Matrix.trace_mul_comm,hsSq]

theorem product_sq (X : Matrix A B ℂ) (Y : Matrix B C ℂ) :
    hsSq (X*Y) ≤ hsSq X * hsSq Y := by
  rw [hsSq_entries,hsSq_entries,hsSq_entries,
    Finset.sum_comm (f := fun i j => Complex.normSq (Y i j)),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => cauchy (fun k => X i k) (fun k => Y k j)

theorem contraction {V : Matrix B B ℂ} {v : ℝ} [DecidableEq B]
    (h : Vᴴ*V ≤ (v:ℂ) • (1 : Matrix B B ℂ)) (K : Matrix B A ℂ) :
    hsSq (V*K) ≤ v*hsSq K := by
  have hh := trace_order h (Matrix.posSemidef_self_mul_conjTranspose K)
  rw [Matrix.mul_smul, Matrix.mul_one,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul, sub_zero,Matrix.trace_mul_comm K,
    Matrix.trace_mul_comm (K*Kᴴ)] at hh
  rw [hsSq,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,Matrix.trace_mul_comm]
  simpa only [Matrix.mul_assoc,hsSq] using hh

theorem bessel [DecidableEq I] {F : I → Matrix A B ℂ} {c : ℝ}
    (hc : 0 ≤ c) (ho : ∀ i j, ((F i)ᴴ * F j).trace = if i=j then (c:ℂ) else 0) (X : Matrix A B ℂ) :
    (∑ i, Complex.normSq ((F i)ᴴ * X).trace) ≤ c * hsSq X := by
  let a (i) := ((F i)ᴴ * X).trace
  let Y := ∑ i, a i • F i
  let t := ∑ i, Complex.normSq (a i)
  have hv (i : I) : star (a i)*a i = ((Complex.normSq (a i):ℝ):ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hx : (Yᴴ*X).trace = (t:ℂ) := by
    simp only [Y,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.smul_mul,
      trace_sum,trace_smul,smul_eq_mul,t,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hv i
  have hf (i) : ((F i)ᴴ*Y).trace = a i * c := by
    simp [Y,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,ho]
  have hy : hsSq Y = t*c := by
    simp only [hsSq,Y,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul, Matrix.smul_mul,
      trace_sum,trace_smul,smul_eq_mul]
    change (∑ i, star (a i) * ((F i)ᴴ*Y).trace).re = _
    simp_rw [hf,← mul_assoc,hv, ← Finset.sum_mul,← Complex.ofReal_sum,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    rfl
  have h := inner_cauchy Y X
  rw [hx,hy,Complex.normSq_ofReal,mul_assoc] at h
  change t ≤ c * hsSq X
  by_cases ht : 0 < t
  · exact le_of_mul_le_mul_left h ht
  · exact (not_lt.mp ht).trans (mul_nonneg hc (hsSq_nonneg _))

end Hilbert

section Kraus
variable {A B E I : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype I]
    [DecidableEq I] [DecidableEq E]

theorem row_bound {R : Option I → Matrix A A ℂ}
    (hs : ∀ i, (R i).IsHermitian) (h0 : hsSq (R none) ≤ 1)
    (ho : ∀ i j : I, (R (some i)*R (some j)).trace =
      if i=j then 16*(Fintype.card I:ℂ) else 0) (X : Matrix A A ℂ) :
    (∑ i, Complex.normSq (R i*X).trace) ≤ (1+16*(Fintype.card I:ℝ))*hsSq X := by
  have h := inner_cauchy (R none) X
  rw [(hs none).eq] at h
  rw [Fintype.sum_option,add_mul]
  refine add_le_add (h.trans (mul_le_mul_of_nonneg_right h0 (hsSq_nonneg X))) ?_
  have ho' (i j : I) : ((R (some i))ᴴ*R (some j)).trace =
      if i=j then ((16*(Fintype.card I:ℝ):ℝ):ℂ) else 0 := by
    rw [(hs _).eq,ho]
    push_cast
    rfl
  have h' := bessel (by positivity) ho' X
  simpa only [fun i => (hs (some i)).eq] using h'

omit [Fintype E] [DecidableEq E] in
theorem raw_bound [DecidableEq B]
    {K : E → Matrix B A ℂ} {R : Option I → Matrix A A ℂ} {V : Option I → Matrix B B ℂ}
    (hs : ∀ i, (R i).IsHermitian) (h0 : hsSq (R none) ≤ 1)
    (ho : ∀ i j : I, (R (some i)*R (some j)).trace =
      if i=j then 16*(Fintype.card I:ℂ) else 0)
    {v : Option I → ℝ} (hv : ∀ j, (V j)ᴴ*V j ≤ (v j:ℂ) • (1 : Matrix B B ℂ))
    (hvs : ∑ j, v j ≤ 2) (k l : E) :
    (∑ q : Pair I, Complex.normSq (V q.2 * (K k*R q.1*(K l)ᴴ)).trace) ≤
      (1+16*(Fintype.card I:ℝ))*(hsSq (K l)* (2*hsSq (K k))) := by
  let X (j) := (K l)ᴴ*(V j * K k)
  have he (i j) : (V j * (K k*R i*(K l)ᴴ)).trace = (R i * X j).trace := by
    rw [Matrix.trace_mul_comm (R i),show X j = (K l)ᴴ*(V j*K k) from rfl,
      Matrix.mul_assoc (K l)ᴴ,Matrix.trace_mul_comm (K l)ᴴ]
    simp only [Matrix.mul_assoc]
  rw [Fintype.sum_prod_type_right]
  simp_rw [he]
  refine (Finset.sum_le_sum fun j _ => (row_bound hs h0 ho (X j)).trans
    (mul_le_mul_of_nonneg_left ((product_sq (K l)ᴴ (V j * K k)).trans
      (mul_le_mul_of_nonneg_left (contraction (hv j) (K k)) (hsSq_nonneg _))) (by positivity))).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, adjoint_sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hvs (hsSq_nonneg _)) (hsSq_nonneg _)) (by positivity)

omit [Fintype E] in
theorem kraus_sq [DecidableEq A] [DecidableEq B] {K : E → Matrix B A ℂ}
    {r : E → ℝ} {d : ℝ} (hd : 0 < d) {θ : Matrix A A ℂ}
    (he : env K θ = spec r)
    (hθ : (((2*d:ℝ)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ θ) (k : E) :
    hsSq (K k) ≤ 2*d * r k^4 := by
  have h := trace_order hθ (Matrix.posSemidef_conjTranspose_mul_self (K k))
  have hkk := congrArg (fun X => X k k) he
  simp only [env,joint,Matrix.of_apply, Matrix.one_mul,spec, diagonal_apply_eq,
    Matrix.trace_mul_cycle (K k) θ _] at hkk
  rw [Matrix.mul_smul, Matrix.mul_one,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero, hkk,← Complex.ofReal_pow,
    Complex.ofReal_re] at h
  exact (inv_mul_le_iff₀ (by positivity : 0 < 2*d)).mp h

omit [DecidableEq I] in
theorem synthesis_entry {K : E → Matrix B A ℂ} {R : Option I → Matrix A A ℂ}
    {V : Option I → Matrix B B ℂ} {r : E → ℝ}
    (w : Pair I → ℝ) (k l : E) :
    Complex.normSq (synthesis K r R V w k l) ≤
      (∑ q, w q ^ 2) * (∑ q : Pair I, Complex.normSq (V q.2 * (K k*R q.1*(K l)ᴴ)).trace) /
      (r k^2*r l^2) := by
  rw [synthesis, Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,cylinder,weighted_entry]
  refine (cauchy (fun q => (w q:ℂ)) _).trans ?_
  simp only [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
    ← Finset.sum_mul,← Finset.mul_sum, ← pow_two]
  exact le_of_eq (by rw [div_eq_mul_inv,mul_inv]; ring)

theorem entry_bound [DecidableEq A] [DecidableEq B]
    {K : E → Matrix B A ℂ} {R : Option I → Matrix A A ℂ}
    {V : Option I → Matrix B B ℂ} {r : E → ℝ} {d : ℝ}
    (hd : 0 < d) (hm : 1 ≤ (Fintype.card I:ℝ))
    (hr : ∀ k, 0 < r k) (he : env K (R none) = spec r)
    (hθ : (((2*d:ℝ)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ R none)
    (hs : ∀ i, (R i).IsHermitian) (h0 : hsSq (R none) ≤ 1)
    (ho : ∀ i j : I, (R (some i)*R (some j)).trace =
      if i=j then 16*(Fintype.card I:ℂ) else 0)
    {v : Option I → ℝ} (hv : ∀ j, (V j)ᴴ*V j ≤ (v j:ℂ) • (1 : Matrix B B ℂ))
    (hvs : ∑ j, v j ≤ 2) (w : Pair I → ℝ) (k l : E) :
    Complex.normSq (synthesis K r R V w k l) ≤
      (136*Fintype.card I*d^2*(∑ q, w q ^ 2))*r k^2*r l^2 := by
  have hkl := kraus_sq hd he hθ
  have hb := (raw_bound (K := K) hs h0 ho hv hvs k l).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hkl l)
      (mul_le_mul_of_nonneg_left (hkl k) (by norm_num : (0:ℝ) ≤ 2))
      (mul_nonneg (by norm_num) (hsSq_nonneg _)) (by positivity)) (by positivity))
  have hscale : 1+16*(Fintype.card I:ℝ) ≤ 17*Fintype.card I := by linarith
  have h' := hb.trans (mul_le_mul_of_nonneg_right hscale (by positivity))
  apply (synthesis_entry (r := r) w k l).trans
  have hk := hr k
  have hl := hr l
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h' (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (le_of_eq (by ring))

theorem mass_eq (w : Pair I → ℝ) (hw : w (none,none) = 0) :
    (∑ q, w q^2) = mass (fun i j => w (i,j)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_option,hw,
    zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option, Fintype.sum_eq_add_sum_subtype_ne _ i]
  ring

theorem remove_constant [DecidableEq B] {K : E → Matrix B A ℂ} {r : E → ℝ}
    {R : Option I → Matrix A A ℂ} {V : Option I → Matrix B B ℂ}
    (hr : ∀ k, 0 < r k) (he : env K (R none) = spec r) (hv : V none = 1)
    (w : Pair I → ℝ) :
    ∃ u : Pair I → ℝ, (∑ q, u q^2) = mass (fun i j => w (i,j)) ∧
      synthesis K r R V u = synthesis K r R V w - (w (none,none):ℂ) • root r := by
  let u (q : Pair I) := w q - if q=(none,none) then w q else 0
  refine ⟨u,?_,?_⟩
  · rw [mass_eq u (by simp [u])]
    simp [u, mass]
  · unfold synthesis u
    simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single (none,none)]
    · simp [cylinder,hv,weighted_ref hr he]
    · intro b _ hne
      simp [hne]
    · simp

end Kraus

section Tail

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem double_square (x y : ℂ) :
    Complex.normSq (x-y) ≤ 2*Complex.normSq x + 2*Complex.normSq y := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith only [sq_nonneg (x.re+y.re),sq_nonneg (x.im+y.im)]

omit [Fintype E] in
theorem tail_entry {r : E → ℝ} {X : Matrix E E ℂ} {c : ℝ} (e : E)
    (h : ∀ k l, Complex.normSq (X k l) ≤ c*r k^2*r l^2) {b : ℂ}
    (hb : Complex.normSq b ≤ c) (he : b*(r e:ℂ)^2 = X e e) (k l : E) :
    Complex.normSq ((X-b • root r) k l) ≤ c*r k^2*r l^2 +
      (if k=l then 3*c*r k^4 else 0) -
      (if k=e then if l=e then 4*c*r e^4 else 0 else 0) := by
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,root,Matrix.diagonal_apply]
  by_cases hkl : k=l
  · subst l
    by_cases hk : k=e
    · subst k
      simp [he]
      ring_nf
      exact le_rfl
    · simp only [hk,ite_false,ite_self,sub_zero,ite_true]
      have h' := double_square (X k k) (b * (r k:ℂ)^2)
      rw [Complex.normSq_mul,map_pow,Complex.normSq_ofReal] at h'
      linarith only [h',h k k,mul_le_mul_of_nonneg_right hb (sq_nonneg (r k*r k))]
  · by_cases hk : k=e
    · subst k
      simpa [hkl,Ne.symm hkl] using h e l
    · simpa [hk,hkl] using h k l

theorem tail_residual {r : E → ℝ} {X : Matrix E E ℂ} {c : ℝ} (e : E)
    (hr : 0 < r e) (hn : ∑ k, r k^4 = 1)
    (h : ∀ k l, Complex.normSq (X k l) ≤ c*r k^2*r l^2) :
    ∃ b : ℂ, hsSq (X - b • root r) ≤ c*((∑ k, r k^2)^2 + 3 - 4*r e^4) := by
  let b := X e e / (r e:ℂ)^2
  have hb : Complex.normSq b ≤ c := by
    unfold b
    rw [Complex.normSq_div, map_pow, Complex.normSq_ofReal,
      div_le_iff₀ (by positivity)]
    exact (h e e).trans (le_of_eq (by ring))
  have h' : b*(r e:ℂ)^2 = X e e := div_mul_cancel₀ _ (pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr hr.ne'))
  refine ⟨b,?_⟩
  rw [hsSq_entries]
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    tail_entry e h hb h' k l).trans ?_
  have hi (k : E) : (∑ l : E, if k=e then if l=e then 4*c*r e^4 else 0 else 0) =
      (if k=e then 4*c*r e^4 else 0) := by by_cases hk : k=e <;> simp [hk]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib, Finset.sum_ite_eq, hi,
    Finset.sum_ite_eq', Finset.mem_univ,ite_true,
    ← Finset.mul_sum, ← Finset.sum_mul,hn]
  exact le_of_eq (by ring)

theorem tail_mass {r : E → ℝ} {d u : ℝ} (e : E)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hc : (Fintype.card E:ℝ) ≤ d^2)
    (hn : ∑ k, r k^4 = 1) (he : 1-r e^4 ≤ u^2) :
    (∑ k, r k^2) ≤ r e^2 + d*u := by
  let f (k) := r k^2 - if k=e then r k^2 else 0
  have h1 : (∑ k, f k) = (∑ k, r k^2) - r e^2 := by
    simp [f,Finset.sum_sub_distrib]
  have h2 : (∑ k, f k^2) = 1-r e^4 := by
    have h (k) : f k^2 = r k^4 - if k=e then r k^4 else 0 := by
      by_cases hk : k=e <;> simp [f,hk]
      ring
    simp [h,Finset.sum_sub_distrib,hn]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h1,h2] at h
  have h' := h.trans (mul_le_mul he hc (by positivity) (sq_nonneg _))
  rw [mul_comm (u^2),← mul_pow] at h'
  have hn' : 0 ≤ d*u := mul_nonneg hd hu
  nlinarith only [h',hn']

theorem spectral_scale {d δ : ℝ} (hd : 2 ≤ d)
    (hδ : δ ≤ 1/(10^10*d^14)) :
    δ ≤ (1/(100000*d^7))^2 ∧ d*(1/(100000*d^7)) ≤ 1 := by
  have hd' : 0 < d := by linarith
  constructor
  · rw [div_pow,one_pow,mul_pow,← pow_mul,show (100000:ℝ)^2=10^10 by norm_num]
    exact hδ
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),one_mul]
    have h : d^1 ≤ d^7 := pow_le_pow_right₀ (by linarith : 1 ≤ d) (by decide)
    rw [pow_one] at h
    linarith

theorem tail_scale {r : E → ℝ} {d u : ℝ} (e : E)
    (hd : 2 ≤ d) (hu : 0 ≤ u) (hu' : d*u ≤ 1)
    (hc : (Fintype.card E:ℝ) ≤ d^2)
    (hn : ∑ k, r k^4 = 1) (he : 1-r e^4 ≤ u^2) :
    ((∑ k, r k^2)^2 + 3 - 4*r e^4) ≤ 4*d*u := by
  have hd' : 0 ≤ d := by linarith
  have h := tail_mass e hd' hu hc hn he
  have h₀ : r e^4 ≤ 1 := by
    rw [← hn]
    exact Finset.single_le_sum (f := fun k => r k^4) (fun _ _ => by positivity) (mem_univ e)
  have h₁ : r e^2 ≤ 1 := by nlinarith only [h₀, sq_nonneg (r e^2-1)]
  have h₂ : d^2*u^2 ≤ d*u := by nlinarith only [hu',mul_nonneg hd' hu]
  have h₃ : 3*u^2 ≤ d*u := by
    have h₄ : 3 ≤ d^2 := by nlinarith only [hd]
    exact (mul_le_mul_of_nonneg_right h₄ (sq_nonneg u)).trans h₂
  linarith only [pow_le_pow_left₀ (by positivity) h 2,he,h₂,h₃,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg hd' hu)]

theorem coefficient_scale {m d M : ℝ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hm' : m ≤ d^2)
    (hM : 0 ≤ M) :
    (136*m*d^2*M) * (4*d*(1/(100000*d^7))) ≤ M/(125*m) := by
  have hd' : 0 < d := by linarith
  have hmp : 0 < m := by linarith
  have h := pow_le_pow_left₀ hmp.le hm' 2
  rw [← pow_mul] at h
  norm_num at h
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hM, mul_nonneg (pow_nonneg hd'.le 4) hM]

theorem no_floor {r : E → ℝ} {X : Matrix E E ℂ} {m d δ M : ℝ} (e : E)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hm' : m ≤ d^2) (hM : 0 ≤ M)
    (hδ : δ ≤ 1/(10^10*d^14)) (hc : (Fintype.card E:ℝ) ≤ d^2)
    (hr : 0 < r e) (hn : ∑ k, r k^4 = 1) (he : 1-r e^4 ≤ δ)
    (h : ∀ k l, Complex.normSq (X k l) ≤ (136*m*d^2*M)*r k^2*r l^2) :
    ∃ b : ℂ, hsSq (X - b • root r) ≤ M/(125*m) := by
  have hd' : 0 < d := by linarith
  have hmp : 0 < m := by linarith
  obtain ⟨hu,hu'⟩ := spectral_scale hd hδ
  have ht := tail_scale e hd (by positivity) hu' hc hn (he.trans hu)
  obtain ⟨b,hb⟩ := tail_residual e hr hn h
  exact ⟨b,hb.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (coefficient_scale hd hm hm' hM))⟩

end Tail

section Main
variable {A B E I : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype I]
    [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq B]

/-- Discharge the local matrix inequality of the finite criterion. No lower
bound on the smallest nonzero spectral weight is an input to this result. -/
theorem local_residual
    {K : E → Matrix B A ℂ} {R : Option I → Matrix A A ℂ}
    {V : Option I → Matrix B B ℂ} {r : E → ℝ} {d δ : ℝ} (e : E)
    (hd : 2 ≤ d) (hm : 1 ≤ (Fintype.card I:ℝ)) (hm' : (Fintype.card I:ℝ) ≤ d^2)
    (hδ : δ ≤ 1/(10^10*d^14)) (hc : (Fintype.card E:ℝ) ≤ d^2)
    (hr : ∀ k, 0 < r k) (hn : ∑ k, r k^4 = 1) (ht : 1-r e^4 ≤ δ)
    (he : env K (R none) = spec r)
    (hθ : (((2*d:ℝ)⁻¹:ℝ):ℂ) • (1 : Matrix A A ℂ) ≤ R none)
    (hs : ∀ i, (R i).IsHermitian) (h0 : hsSq (R none) ≤ 1)
    (ho : ∀ i j : I, (R (some i)*R (some j)).trace =
      if i=j then 16*(Fintype.card I:ℂ) else 0)
    (hv0 : V none = 1)
    {v : Option I → ℝ} (hv : ∀ j, (V j)ᴴ*V j ≤ (v j:ℂ) • (1 : Matrix B B ℂ))
    (hvs : ∑ j, v j ≤ 2) (w : Pair I → ℝ) :
    ∃ b : ℂ, hsSq (synthesis K r R V w - b • root r) ≤ budget (fun i j => w (i,j)) := by
  obtain ⟨u,hu,hu'⟩ := remove_constant hr he hv0 w
  have h := entry_bound (by linarith : 0 < d) hm hr he hθ hs h0 ho hv hvs u
  obtain ⟨b,hb⟩ := no_floor e hd hm hm' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hδ hc (hr e) hn ht h
  rw [hu',hu,sub_sub,← add_smul] at hb
  exact ⟨(w (none,none):ℂ)+b,hb.trans (budget_lower _)⟩

end Main

end UnitaryCapacity.Estimates

