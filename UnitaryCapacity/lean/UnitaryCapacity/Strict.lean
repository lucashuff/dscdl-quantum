module

public import UnitaryCapacity.Additivity

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Strict loss under a finite measurement with definite effects.
We split off a small, input-independent copy of the null distribution. -/
namespace UnitaryCapacity.Strict
open Operators Channel Spectral Quadratic Measurement
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem mix {a x y : ℝ} (ha : 0 < a) (ha' : a < 1) (hx : 0 ≤ x) (hy : 0 < y) :
    (a*y+(1-a)*x)*(Real.log (a*y+(1-a)*x)-Real.log y) ≤
      (1-a)*(x*(Real.log x-Real.log y)) := by
  have h : 0 < a*y+(1-a)*x :=
    add_pos_of_pos_of_nonneg (mul_pos ha hy) (mul_nonneg (sub_nonneg.mpr ha'.le) hx)
  linarith [mul_le_mul_of_nonneg_left (log_minor hy.le h) ha.le,
    mul_le_mul_of_nonneg_left (log_minor hx h) (sub_nonneg.mpr ha'.le)]

variable {B J : Type*} [Fintype B] [Fintype J] [DecidableEq B]

theorem minorize [Nonempty J] [Nonempty B] {F : J → Matrix B B ℂ}
    (hf : ∀ j, (F j).PosDef) {q : J → ℝ} (hq : ∀ i, 0 < q i) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ j, ((a*q j:ℝ):ℂ) • (1 : Matrix B B ℂ) ≤ F j := by
  let t (i : J × B) := (hf i.1).1.eigenvalues i.2 / q i.1
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ t univ_nonempty
  let a := min (1/2) (t i)
  have hp : 0 < a := lt_min (by norm_num) (div_pos ((hf _).eigenvalues_pos _) (hq _))
  refine ⟨a,hp,lt_of_le_of_lt (min_le_left _ _) (by norm_num),fun j => ?_⟩
  have hb (b) : a*q j ≤ (hf j).1.eigenvalues b :=
    (le_div_iff₀ (hq j)).mp ((min_le_right _ _).trans (hi (j,b) (mem_univ _)))
  let U := (hf j).1.eigenvectorUnitary
  have hu : U.val * U.valᴴ=1 := right_unitary _
  apply le_trans _ (diagonalize (hf j).1).symm.le
  rw [scalar_form _ U.val hu,Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub,← diagR_sub]
  exact (Matrix.PosSemidef.diagonal (fun b =>
    Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hb b),rfl⟩)).mul_mul_conjTranspose_same _

theorem split_povm {F : J → Matrix B B ℂ} (hu : ∑ j,F j=1)
    {q : J → ℝ} (hs : ∑ j,q j=1) {a : ℝ} (ha : a < 1)
    (hl : ∀ j, ((a*q j:ℝ):ℂ) • (1 : Matrix B B ℂ) ≤ F j) :
    ∃ G : J → Matrix B B ℂ, (∀ j, (G j).PosSemidef) ∧ (∑ j,G j=1) ∧
      ∀ X : Matrix B B ℂ, X.trace=1 → ∀ j, outcome X F j=a*q j+(1-a)*outcome X G j := by
  let W (j) := F j-((a*q j:ℝ):ℂ) • (1 : Matrix B B ℂ)
  let G (j) := (((1-a)⁻¹:ℝ):ℂ) • W j
  have hp : 0 < 1-a := by linarith
  have ho (j) : (G j).PosSemidef :=
    (Matrix.le_iff.mp (hl j)).smul (Complex.nonneg_iff.mpr ⟨(inv_pos.mpr hp).le,rfl⟩)
  have hv : ∑ j,W j = ((1-a:ℝ):ℂ) • (1 : Matrix B B ℂ) := by
    simp only [W,Finset.sum_sub_distrib,hu,← Finset.sum_smul,← Complex.ofReal_sum,
      ← Finset.mul_sum,hs,mul_one,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  refine ⟨G,ho,?_,?_⟩
  · unfold G
    rw [← Finset.smul_sum,
        hv,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hp.ne',Complex.ofReal_one,one_smul]
  intro X ht j
  have he : F j=((a*q j:ℝ):ℂ) • (1 : Matrix B B ℂ)+((1-a:ℝ):ℂ) • G j := by
    rw [show G j=_ from rfl,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hp.ne',
      Complex.ofReal_one,one_smul]
    exact (add_sub_cancel _ _).symm
  simp only [outcome,he,Matrix.mul_add,Matrix.mul_smul,trace_add,
    trace_smul,ht,smul_eq_mul,mul_one,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem strict_dpi [Nonempty J] [Nonempty B] {X Y : Matrix B B ℂ} {F : J → Matrix B B ℂ}
    (hf : ∀ j, (F j).PosDef) (hu : ∑ j, F j=1)
    (hx : X.PosSemidef) (hy : Y.PosDef) (ht : X.trace=1) (ht' : Y.trace=1)
    (hq : ∀ i, 0 < outcome Y F i) (hne : X ≠ Y) :
    divergence (outcome X F) (outcome Y F) < rel X Y := by
  obtain ⟨a,ha,ha',hl⟩ := minorize hf hq
  have hs : (∑ j,outcome Y F j)=1 := by rw [outcome_sum _ hu,ht',Complex.one_re]
  obtain ⟨G,hg,hg',he⟩ := split_povm hu hs ha' hl
  have hy' : outcome Y G=outcome Y F := by
    funext i
    apply mul_left_cancel₀ (sub_pos.mpr ha').ne'
    linarith [he Y ht' i]
  have hm := data_processing hg hg' hx hy (by rw [hy'];exact hq)
  rw [hy'] at hm
  have hp := lt_of_le_of_ne (rel_nonneg hx hy ht ht') (Ne.symm (mt (rel_zero hx hy ht ht').mp hne))
  apply lt_of_le_of_lt _ (mul_lt_of_lt_one_left hp (show 1-a<1 by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ha'.le))
  rw [divergence,divergence,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [he X ht]
    exact mix ha ha' (trace_mul_nonneg hx (hg j)) (hq j)

variable {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

theorem strict_upper [Nonempty J] [Nonempty B]
    {K : E → Matrix B A ℂ} (htp : ∑ k, (K k)ᴴ*K k=1)
    {θ ρ : Matrix A A ℂ} (htθ : θ.trace=1)
    (hρ : ρ.PosSemidef) (hn : ρ.trace=1)
    (hτ : (recv K θ).PosDef) {r : E → ℝ} (hr : ∀ i, 0 < r i) (he : env K θ=spec r)
    {F : J → Matrix B B ℂ} (hf : ∀ j, (F j).PosDef) (hu : ∑ j,F j=1)
    (hq : ∀ j, 0 < (recv K θ*F j).trace.re)
    {h : J → ℝ} (hh : ∀ j, 0 < h j)
    (hw : ∑ j, (recv K θ*F j).trace.re * (h j)⁻¹^2 = 1)
    (hc : hsSq (weighted K r ρ (avg F h)) ≤ 1)
    (hne : recv K ρ ≠ recv K θ) :
    Stationary.coherent K ρ < (Stationary.tangent K θ ρ).re := by
  have ha := (Strip.fixed_null htp hρ hn hτ hr (fun j => (hf j).posSemidef) hu hq hh hw hc).1
  have hb := strict_dpi hf hu (recv_pos K hρ) hτ ((recv_trace htp ρ).trans hn)
    ((recv_trace htp θ).trans htθ) hq hne
  rw [Stationary.coherent_eq K θ,he]
  linarith

omit [DecidableEq A] [DecidableEq E] in
theorem recv_inj {K : E → Matrix A A ℂ} (h : Function.Surjective (Distance.dualL K)) :
    Function.Injective (recv K) := by
  intro X Y he
  refine Matrix.ext_iff_trace_mul_left.mpr ?_
  intro Z
  obtain ⟨M,rfl⟩ := h Z
  change (Distance.dual K M*X).trace=(Distance.dual K M*Y).trace
  rw [← Distance.trace_dual,← Distance.trace_dual,he]

section Product
open Distance Products Frames Packing Resolution Transport Stationary
variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
  [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)]
  [∀ t,Fintype (E t)] [∀ t,DecidableEq (E t)]
  [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,E t)]

omit [(t : S) → DecidableEq (E t)] [DecidableEq ((t : S) → E t)] in
theorem joint_injective {K : ∀ t,E t → Matrix (A t) (A t) ℂ}
    (h : ∀ t, Function.Surjective (dualL (K t))) : Function.Injective (recv (prodK K)) := by
  intro X Y he
  ext i j
  choose M hM using fun t => h t (Matrix.single (j t) (i t) 1)
  have hel : dual (prodK K) (tensor M)=Matrix.single j i 1 := by
    have ht (t) : dual (K t) (M t) = Matrix.single (j t) (i t) 1 := hM t
    rw [← tensor_single]
    simp_rw [← ht]
    simp only [dual,prodK,tensor_conj,tensor_mul]
    exact (tensor_sum (J := E) (fun t k => (K t k)ᴴ*M t*K t k)).symm
  have h' := congrArg (fun Z => (tensor M*Z).trace) he
  simpa only [trace_dual,hel,Matrix.trace_single_mul,one_smul] using h'

set_option maxHeartbeats 1800000 in
theorem unique_product {K : ∀ t,E t → Matrix (A t) (A t) ℂ}
    {U : ∀ t,Matrix (A t) (A t) ℂ} {δ : S → ℝ}
    (hd : ∀ t,2 ≤ Fintype.card (A t)) (htp : ∀ t,∑ i,(K t i)ᴴ*K t i=1)
    (hu : ∀ t,(U t)ᴴ*U t=1) (hu' : ∀ t,U t*(U t)ᴴ=1)
    (hδ : ∀ t,0 ≤ δ t) (hb : ∀ t,δ t ≤ 1/(10^10*(Fintype.card (A t):ℝ)^14))
    (hn : ∀ t, diamondAtMost (K t) (U t) (δ t)) :
    ∃! ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ, ρ.PosSemidef ∧ ρ.trace=1 ∧
      coherent (prodK K) ρ=Q₁ (prodK K) := by
  classical
  let : ∀ t, Nonempty (A t) := fun t => Fintype.card_pos_iff.mp (by have := hd t;omega)
  choose p L r D R V hL ht hp htr htau hr he hst hval hdu hD hR hd₀ hv₀ hDP hVP hmatch hf
    using fun t => resolve (hd t) (htp t) (hu t) (hu' t) (hδ t) (hb t) (hn t)
  let T := fun t => Fin (Fintype.card (A t)^2-1)
  let θ := fun t => R t none
  have hh : (tensor θ).PosSemidef := tensor_psd fun t => (hp t).posSemidef
  have h1 : (tensor θ).trace=1 := by rw [tensor_trace]; simp [θ,htr]
  have hE (t) : (env (L t) (θ t)).PosDef := by
    unfold θ
    rw [he]
    exact faithful (hr t)
  have sumEq := (Additivity.heterogeneous hd htp hu hu' hδ hb hn).1
  have hv (ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ) (h : ρ.trace=1) :
      (tangent (prodK L) (tensor θ) ρ).re=Q₁ (prodK K) := by
    rw [product_tangent ht htau hE hst,h,one_mul,Complex.ofReal_re,sumEq]
    simp_rw [hval]
  refine ⟨tensor θ,⟨hh,h1,?_⟩,?_⟩
  · rw [prod_aligned hu hu' hL hh,← tangent_at]
    exact hv _ h1
  rintro ρ ⟨hρ,h1',hmax⟩
  by_contra hne
  have hi (t) : Function.Surjective (dualL (L t)) := by
    have hn' : near (L t) (δ t) := by
      intro X
      rw [← Compression.dual_eq (hL t)]
      exact rotated_near (hu t) (hu' t) (hn t).1 X
    obtain ⟨_,_,_,hδ',_⟩ := Interior.radius_budget (by exact_mod_cast hd t) (hb t)
    exact (recoverable hn' hδ').1.2
  have hne' := (joint_injective hi).ne hne
  obtain ⟨h,hh',hw,hc,_,_⟩ := finite_criterion hr he (fun t => (dims (hd t)).1)
    hdu hD hR hd₀ hv₀ (fun t x => (hDP t x).posSemidef)
    (fun t x => (hVP t x).posSemidef) hmatch hf hρ h1'
  have hu0 (t) (i) : (V t i * recv (L t) (θ t)).trace = if i=none then 1 else 0 := by
    unfold θ
    rw [hmatch]; cases i <;> simp [centre]
  have hq (y : Cube T) : 0 < (recv (prodK L) (tensor θ)*measure V y).trace.re := by
    rw [recv_tensor,measure_uniform hu0]
    exact inv_pos.mpr size_pos
  have hrr (k) : 0 < prodR r k := Finset.prod_pos fun t _ => hr t _
  have hdef (y : Cube T) : (measure V y).PosDef := by
    have ha : 0 < (size T:ℂ) :=
      lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨size_pos.le,rfl⟩)
        (Ne.symm (Complex.ofReal_ne_zero.mpr size_pos.ne'))
    exact (Strip.tensor_definite fun t => hVP t (y t)).smul (inv_pos.mpr ha)
  have hσ : env (prodK L) (tensor θ)=spec (prodR r) := by
    rw [env_tensor,spec_tensor]
    exact congrArg tensor (funext he)
  have hτ : (recv (prodK L) (tensor θ)).PosDef := by
    rw [recv_tensor]
    exact Strip.tensor_definite htau
  have hl := strict_upper (prodK_tp ht) h1 hρ h1' hτ hrr hσ hdef
    (measure_total hv₀) hq hh' (by rw [recv_tensor];exact hw) hc hne'
  rw [← prod_aligned hu hu' hL hρ,hmax,hv ρ h1'] at hl
  exact (lt_irrefl _) hl

end Product

end UnitaryCapacity.Strict

