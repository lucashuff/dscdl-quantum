module

public import UnitaryCapacity.Mass
public import UnitaryCapacity.Coupling

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! From Gram perturbations to the existence of an encoder with
large Hilbert--Schmidt norm. -/
namespace UnitaryCapacity.Selection
open Operators Spectral Channel Arrays Blocks Polar Coupling Mass
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem select {I : Type*} [Fintype I] [Nonempty I] {k l m b : ℝ}
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (x t d g z : I → ℝ)
    (hx : ∑ i,x i=(Fintype.card I:ℝ)*(k*m))
    (ht : ∑ i,t i=(Fintype.card I:ℝ)*k)
    (hg : ∑ i,g i ≤ (Fintype.card I:ℝ)*(2*k^2*b))
    (hd : ∀ i,d i^2 ≤ (k*l)*g i)
    (hz : ∀ i,x i+k*m-d i ≤ z i+t i) :
    ∃ i,k*(2*m-1-Real.sqrt (2*k*l*b)) ≤ z i := by
  let n := (Fintype.card I:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs : (∑ i,d i)^2 ≤ n*∑ i,d i^2 := by
    simpa [n] using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) d
  have hsq : (∑ i,d i)^2 ≤ (n*k*Real.sqrt (2*k*l*b))^2 := by
    refine hs.trans (le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hd i) hn) ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (mul_nonneg hk hl)) hn).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    unfold n
    ring
  have hsum := le_of_sq_le_sq hsq (by positivity)
  by_contra! h
  have hz' := Finset.sum_le_sum (s := univ) fun i _ => hz i
  have hlt := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
  rw [Finset.sum_const,card_univ,nsmul_eq_mul] at hlt
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,hx,ht,
    Finset.sum_const,card_univ,nsmul_eq_mul] at hz'
  unfold n at hsum
  linarith

variable {A B M J : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq M] [DecidableEq J]

omit [DecidableEq A] [DecidableEq B] in
theorem polarization (X Y : Matrix A B ℂ) :
    hsSq X + hsSq Y - hsSq (X-Y) = 2*(Yᴴ*X).trace.re := by
  have h : (Xᴴ*Y).trace.re=(Yᴴ*X).trace.re := by
    have he := Matrix.trace_conjTranspose (Yᴴ*X)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at he
    rw [he,Complex.star_def,Complex.conj_re]
  simp only [hsSq,conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,h]
  ring

theorem root_cost {X : Matrix A A ℂ} (hx : X.PosSemidef) :
    hsSq (cfc Real.sqrt X)=X.trace.re := by
  rw [hsSq,(root_props hx).1.1.eq,(root_props hx).2]

omit [DecidableEq A] [DecidableEq M] in
theorem tangent_bound (C T : Matrix A M ℂ) :
    2*(Cᴴ*T).trace.re ≤ hsSq C+hsSq T := by
  rw [← polarization T C]
  linarith [hsSq_nonneg (T-C)]

omit [DecidableEq J] in
theorem trace_target (M : Type) [Fintype M] [DecidableEq M] (X : Matrix J J ℂ) :
    (((1 : Matrix M M ℂ) ⊗ₖ X).trace.re) = (Fintype.card M:ℝ)*X.trace.re := by
  rw [Matrix.trace_kronecker,Matrix.trace_one]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]

set_option maxHeartbeats 900000 in
theorem encoder_exists (M : Type) [Fintype M] [DecidableEq M]
    {W : J → Matrix B A ℂ} (hw : ∑ e,(W e)ᴴ*W e ≤ 1)
    {F : Matrix A A ℂ} (hf : hsSq F=1) {b : ℝ} (hb : 0 ≤ b)
    (hout : output (fun e => W e*F) ≤ (b:ℂ) • (1 : Matrix B B ℂ)) :
    let m := (gram (fun e => W e*F)).trace.re
    ∃ (Y : Matrix J J ℂ) (D : Matrix (M × J) B ℂ), hsSq Y ≤ 1 ∧ Dᴴ*D ≤ 1 ∧
      (Fintype.card M:ℝ)*(2*m-1-Real.sqrt (2*(Fintype.card M:ℝ)*Fintype.card J*b)) ≤
        hsSq (encoder W Y D) := by
  intro m
  let V := fun e => W e*F
  let R := gram V
  let Y := cfc Real.sqrt R
  let Z := (1 : Matrix M M ℂ) ⊗ₖ R
  let X := fun s : A × M → Bool => bundle V s
  let N := fun s => (X s)ᴴ*X s
  let k := (Fintype.card M:ℝ)
  let l := (Fintype.card J:ℝ)
  have hm : m ≤ 1 := mass_le hw hf
  have hR : R.PosSemidef := gram_psd V
  have hZ : Z.PosSemidef := Matrix.PosSemidef.one.kronecker hR
  have hN (s) : (N s).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  choose D hD he using fun s => Polar.polar (X s)
  let C := fun s => encoder W Y (D s)
  let d := fun s => hsSq (cfc Real.sqrt (N s)-cfc Real.sqrt Z)
  let g := fun s => hsSq (N s-Z)
  have h1 : (∑ s,hsSq (X s))=(Fintype.card (A × M → Bool):ℝ)*(k*m) := bundle_mean V
  have h2 : (∑ s : A × M → Bool,hsSq (F*signs s))=(Fintype.card (A × M → Bool):ℝ)*k := by
    rw [mean_hs,hf,mul_one]
  have h3 : (∑ s,g s) ≤ (Fintype.card (A × M → Bool):ℝ)*(2*k^2*b) :=
    (variance (M := M) V).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (energy_le hb hout hm) (by positivity)) (by positivity))
  have h4 (s) : d s^2 ≤ (k*l)*g s := by
    simpa only [k,l,Fintype.card_prod,Nat.cast_mul] using stability (hN s) hZ
  have h5 (s) : hsSq (X s)+k*m-d s ≤ hsSq (C s)+hsSq (F*signs s) := by
    have hh := tangent_bound (C s) (F*signs s)
    have he' : D s*X s=cfc Real.sqrt (N s) := he s
    have hc : ((C s)ᴴ*(F*signs s)).trace =
        ((cfc Real.sqrt Z)ᴴ*cfc Real.sqrt (N s)).trace := by
      rw [(root_props hZ).1.1.eq,← he',← Matrix.mul_assoc _ (D s)]
      unfold Z
      rw [root_kronecker M hR]
      exact match_trace W (root_props hR).1.1 (D s) F s
    rw [hc,← polarization,root_cost (hN s),root_cost hZ] at hh
    rw [show Z.trace.re=k*m from trace_target M R] at hh
    exact hh
  obtain ⟨s,hs⟩ := select (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb
    (fun s => hsSq (X s)) (fun s => hsSq (F*signs s)) d g (fun s => hsSq (C s))
    h1 h2 h3 h4 h5
  exact ⟨Y,D s,(root_cost hR).trans_le hm,hD s,hs⟩

end UnitaryCapacity.Selection

