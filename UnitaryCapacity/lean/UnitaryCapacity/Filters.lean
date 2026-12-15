module

public import UnitaryCapacity.FilterGram

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! From one-site comparisons to an actual positive receiver filter
for every (possibly entangled) input. -/
namespace UnitaryCapacity.Filters
open Operators Local Channel Context Expect Hybrid FilterGram
open scoped ComplexOrder

variable {S : Type} [Fintype S] [DecidableEq S] {Y A : S → Type} [∀ s,Fintype (Y s)]
  [∀ s,Nonempty (Y s)] [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)]

theorem size_pos : 0 < size Y := by unfold size; positivity

theorem definite {V : Family Y A} (hv : ∀ s y,(V s y).PosDef) (y : Tuple Y) :
    (measure V y).PosDef := by
  have hh : (0:ℂ) < (size Y:ℂ) :=
    lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨size_pos.le,rfl⟩)
      (Ne.symm (Complex.ofReal_ne_zero.mpr size_pos.ne'))
  exact (Regroup.positive fun s => hv s (y s)).smul (inv_pos.mpr hh)

omit [(s : S) → Fintype (A s)] in
theorem total {V : Family Y A}
    (ht : ∀ s,∑ y,V s y=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ)) :
    ∑ y,measure V y=1 := by
  unfold FilterGram.measure
  rw [← Finset.smul_sum,Expect.total ht,smul_smul,
    ← show (size Y:ℂ)=(Fintype.card (Tuple Y):ℂ) by simp [size],
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr size_pos.ne'),one_smul]

omit [∀ (s : S), Nonempty (Y s)] [(s : S) → DecidableEq (A s)] in
theorem uniform {V : Family Y A} {τ : ∀ s,Matrix (A s) (A s) ℂ}
    (hu : ∀ s y,(V s y * τ s).trace=1) (y : Tuple Y) :
    (tensor τ * measure V y).trace.re = (size Y)⁻¹ := by
  rw [Matrix.trace_mul_comm,FilterGram.measure,expansion,Matrix.smul_mul,tensor_mul,
    trace_smul,tensor_trace]
  simp only [hu,Finset.prod_const_one,smul_eq_mul,mul_one,← Complex.ofReal_inv,Complex.ofReal_re]

variable {I E : S → Type} [∀ s,Fintype (I s)] [∀ s,DecidableEq (I s)]
    [∀ s,DecidableEq (Y s)] [∀ s,Nonempty (A s)]
    [∀ s,Fintype (E s)] [∀ s,DecidableEq (E s)]

theorem criterion (K : Family E A) (r : ∀ s,E s → ℝ)
    {D R : Family I A} {V : Family Y A} {a q : Test I Y} {G : Kernel I Y}
    {τ : ∀ s,Matrix (A s) (A s) ℂ}
    (hc : ∀ s,Fintype.card (I s)=Fintype.card (A s)^2)
    (hd : ∀ s i j,(D s i*R s j).trace=if i=j then 1 else 0)
    (hD : ∀ s i,(D s i).IsHermitian) (hR : ∀ s i,(R s i).IsHermitian)
    (hv : ∀ s y,(V s y).PosDef)
    (hV : ∀ s,∑ y,V s y=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ))
    (hu : ∀ s y,(V s y * τ s).trace=1)
    (hf : ∀ s,hsGram (column (K s) (r s) (R s) (V s)) ≤ G s)
    (hz : ∀ s y z,(pair (D s) (slice (G s) y z)).PosSemidef)
    (ha : ∀ s y,(avg (D s) (a s y)).PosDef)
    (hq : ∀ s y,(avg (D s) (q s y)).PosDef)
    (hna : ∀ s,∑ y,avg (D s) (a s y)=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ))
    (hnq : ∀ s,∑ y,avg (D s) (q s y)=(Fintype.card (Y s):ℂ) • (1 : Matrix (A s) (A s) ℂ))
    (h : ∀ s,Transition (D s) (G s) (a s) (q s))
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    ∃ f : Tuple Y → ℝ,(∀ y,0 < f y) ∧
      (∑ y,(tensor τ * measure V y).trace.re * (f y)⁻¹^2)=1 ∧
      hsSq (weighted (prodK K) (prodR r) ρ (avg (measure V) f)) ≤ 1 ∧
      (avg (measure V) f).PosDef ∧
      ∀ L : Matrix (Tuple A) (Tuple A) ℂ,L.IsHermitian → L*L=tensor τ →
        (L*(avg (measure V) f)⁻¹*L*(avg (measure V) f)⁻¹).trace.re ≤ 1 := by
  let c := coefficient D ρ
  let f := amplitude c a
  have pf (y) : 0 < f y := inv_pos.mpr (Real.sqrt_pos.mpr (Expect.positive hp ht ha y))
  have hf' (y) := (definite hv y).posSemidef
  have hn : (∑ y,(tensor τ * measure V y).trace.re * (f y)⁻¹^2)=1 := by
    have hy (y) : (f y)⁻¹^2=mass c a y := by
      unfold f amplitude c
      rw [inv_inv,Real.sq_sqrt (Expect.positive hp ht ha y).le]
    simp_rw [uniform hu,hy]
    rw [← Finset.mul_sum,normalized ht hna]
    exact inv_mul_cancel₀ size_pos.ne'
  refine ⟨f,pf,hn,?_,avg_strict hf' (total hV) pf,fun L hl he => ?_⟩
  · have hg (s) : (G s).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp ((hsGram_psd _).nonneg.trans (hf s))
    have hh := Hybrid.bound hD hp ht hg hz ha hq hnq h
    have hw := physical K r hR hv hf hh
    rw [reconstruct hc hd hD hp.isHermitian] at hw
    exact hw
  · apply (receiver_cost hf' (total hV) pf hl).trans
    rw [he,hn]

end UnitaryCapacity.Filters

