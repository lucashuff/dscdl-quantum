module

public import UnitaryCapacity.Bottleneck

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact fidelity for the dimension test above its threshold.
The same transmitting subspace gives the two distinct upper bounds. -/
namespace UnitaryCapacity.Noiseless
open Operators Channel Spectral Exchange Coding Completion Additivity Operational
open GenerationCapacity Filter Topology
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

theorem include_space {k : ℕ} (hk : Fintype.card A ≤ k) :
    ∃ J : Matrix (Fin k) A ℂ,Jᴴ*J=1 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (β := Fin k) (by simpa using hk :
    Fintype.card A ≤ Fintype.card (Fin k))
  let J : Matrix (Fin k) A ℂ := Matrix.of fun i a => if i=f a then 1 else 0
  refine ⟨J,?_⟩
  ext a b
  simp [J,Matrix.mul_apply,Matrix.one_apply,f.injective.eq_iff,eq_comm]

variable [Nonempty A] [Unique E] {K : E → Matrix A A ℂ}

theorem attain (ht : ∑ e,(K e)ᴴ*K e=1) {k : ℕ} (hk : Fintype.card A ≤ k) :
    feasible K k (((Fintype.card A:ℝ)/k)^2) ∧ generates K k ((Fintype.card A:ℝ)/k) := by
  have hk' : 0 < k := Fintype.card_pos.trans_le hk
  let : NeZero k := ⟨hk'.ne'⟩
  obtain ⟨J,hJ⟩ := include_space hk
  have hu : (K default)ᴴ*K default=1 := by simpa using ht
  have hv : K default*(K default)ᴴ=1 := mul_eq_one_comm.mp hu
  let D (_ : Fin 1) := J*(K default)ᴴ
  have hd : ∑ j,(D j)ᴴ*D j=1 := by
    simp only [D,conjTranspose_mul,conjTranspose_conjTranspose,Fintype.sum_unique]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,hJ,Matrix.one_mul,hv]
  have hD : D default*K default=J := by
    dsimp only [D]
    rw [Matrix.mul_assoc,hu,Matrix.mul_one]
  have he : (J*Jᴴ).trace=(Fintype.card A:ℂ) := by
    rw [Matrix.trace_mul_comm,hJ,Matrix.trace_one]
  constructor
  · have hc : (Jᴴ)ᴴ*Jᴴ ≤ 1 := Polar.flip (by rw [conjTranspose_conjTranspose,hJ])
    obtain ⟨C,hC,hc'⟩ := fill (C := fun _ : Unit => Jᴴ) (by simpa using hc)
    have h := retain K C D (.inl ()) (Function.injective_id (α := E))
      (Function.injective_id (α := Fin 1))
    refine reindex hc' hd ?_
    simp only [Fintype.sum_unique,id_eq,hD,hC,he,Fintype.card_fin] at h
    rw [← Complex.ofReal_natCast,Complex.normSq_ofReal,← sq] at h
    rwa [div_pow]
  let r := Real.sqrt (Fintype.card A:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr₀ : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr₂ : (r:ℂ)*(r:ℂ)=(Fintype.card A:ℂ) := by
    rw [← Complex.ofReal_mul,← sq,show r^2=(Fintype.card A:ℝ) from Real.sq_sqrt (by positivity)]
    simp
  let T := (r:ℂ)⁻¹ • Jᴴ
  have ht' : (T*Tᴴ).trace=1 := by
    simp only [T,conjTranspose_smul,conjTranspose_conjTranspose,star_inv₀,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,hJ,trace_smul,trace_one,smul_eq_mul]
    rw [← hr₂,inv_mul_cancel_left₀ hr₀,inv_mul_cancel₀ hr₀]
  refine ⟨1,D,column T*(column T)ᴴ,hd,Matrix.posSemidef_self_mul_conjTranspose _,
    (column_trace T).trans ht',?_⟩
  rw [Generation.overlap_formula,Fintype.sum_unique,Fintype.sum_unique,hD,
    show J*T=(r:ℂ)⁻¹ • (J*Jᴴ) by simp only [T,Matrix.mul_smul],trace_smul,he,smul_eq_mul,
    ← hr₂,inv_mul_cancel_left₀ hr₀,Complex.normSq_ofReal,← sq,
    show r^2=(Fintype.card A:ℝ) from Real.sq_sqrt (by positivity),Fintype.card_fin]

theorem powers (ht : ∑ e,(K e)ᴴ*K e=1) (n k : ℕ) (hk : Fintype.card A^n ≤ k) :
    feasible (power K n) k (((Fintype.card A:ℝ)^n/k)^2) ∧
    generates (power K n) k ((Fintype.card A:ℝ)^n/k) := by
  have hp : ∑ e,(power K n e)ᴴ*power K n e=1 := prodK_tp (fun _ => ht)
  have h := attain hp (k := k) (by simpa [Fintype.card_fun] using hk)
  simpa [Fintype.card_fun] using h

theorem capacity_eq (ht : ∑ e,(K e)ᴴ*K e=1) : capacity K=Real.log (Fintype.card A) := by
  have h : achievable K (Real.log (Fintype.card A)) := by
    refine ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)),fun ε hε =>
      Eventually.of_forall fun n => ?_⟩
    have hd : 0 < (Fintype.card A:ℝ)^n := by positivity
    refine ⟨Fintype.card A^n,by positivity,?_,?_⟩
    · rw [Nat.cast_pow,Real.log_pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hε.le) (Nat.cast_nonneg n)
    have he := (powers ht n _ le_rfl).1
    rw [Nat.cast_pow,div_self hd.ne',one_pow] at he
    obtain ⟨f,g,C,D,hc,hd',hu⟩ := he
    exact ⟨f,g,C,D,hc,hd',(sub_le_self _ hε.le).trans hu⟩
  refine le_antisymm (Bottleneck.capacity_le ht) (le_csSup ⟨Real.log (Fintype.card A),?_⟩ h)
  intro R hR
  exact achievable_le (fun g hg => ⟨2*g,by positivity,Eventually.of_forall
    fun n k hk hr => (Bottleneck.powers ht n k hk hr).1⟩) hR

end UnitaryCapacity.Noiseless

