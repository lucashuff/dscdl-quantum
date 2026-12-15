module

public import UnitaryCapacity.CombinedGain
public import UnitaryCapacity.PauliPadding
public import UnitaryCapacity.Mixed

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A numerical loss bound for all qualified products, allowing
every choice of Pauli center and mixed local dimensions. -/
namespace UnitaryCapacity.MixedGain
open Operators Channel Context Expect Site Stationary Spectral Transport
open Distance TraceNorm Mixed PauliData Pauli PauliReference
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem residual {p : Weights} {c : Label} (hp : ∀ i,0 ≤ p i)
    (hm : ∑ i,p i=1) (he : ∀ i,i ≠ c → p i ≤ 1/600) :
    0 ≤ 1-p c ∧ 1-p c ≤ 1/200 := by
  have hh : p c ≤ ∑ i,p i := Finset.single_le_sum (f := p) (fun i _ => hp i) (mem_univ c)
  have hu : (∑ i,p i) ≤ ∑ i : Label,(if i=c then p c else 1/600) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact (congrArg p h).le
    exact he i h
  have hv : (∑ i : Label,(if i=c then p c else 1/600))=p c+1/200 := by
    fin_cases c <;> norm_num [Label,Fin.sum_univ_succ] <;> ring
  rw [hv] at hu
  constructor <;> linarith

variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    {A E : S → Type} [∀ s,Fintype (A s)] [∀ s,Fintype (E s)]
    [∀ s,DecidableEq (A s)] [∀ s,DecidableEq (E s)]

set_option maxHeartbeats 1200000 in
theorem estimates {K : Family E A} {U : ∀ s,Matrix (A s) (A s) ℂ} {δ : S → ℝ}
    (hd : ∀ s,2 ≤ Fintype.card (A s)) (ht : ∀ s,∑ i,(K s i)ᴴ*K s i=1)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hv : ∀ s,U s*(U s)ᴴ=1)
    (hδ : ∀ s,0 ≤ δ s) (hb : ∀ s,δ s ≤ 1/(10^10*(Fintype.card (A s):ℝ)^14))
    (hn : ∀ s,diamondAtMost (K s) (U s) (δ s))
    {p : T → Weights} {c : T → Label} (hp : ∀ t i,0 ≤ p t i) (hm : ∀ t,∑ i,p t i=1)
    (he : ∀ t i,i ≠ c t → p t i ≤ 1/600) :
    let L := prodK (family K p)
    let d : S ⊕ T → ℝ := Sum.elim δ (fun t => 1-p t (c t))
    ∃ θ : Matrix (Tuple (Space A T)) (Tuple (Space A T)) ℂ,
      θ.PosDef ∧ θ.trace=1 ∧ coherent L θ=Q₁ L ∧
      Q₁ L=(∑ s,Q₁ (K s))+∑ t,hashing (p t) ∧
      ∀ ρ : Matrix (Tuple (Space A T)) (Tuple (Space A T)) ℂ,ρ.PosSemidef → ρ.trace=1 →
        traceNorm (recv L ρ-recv L θ)^2/24000 ≤ Q₁ L-coherent L ρ ∧
        (∏ i,(1-2*d i))^2*traceNorm (ρ-θ)^2/24000 ≤ Q₁ L-coherent L ρ := by
  intro L d
  let : ∀ s,Nonempty (A s) := fun s => Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by decide) (hd s))
  let V : ∀ i,Matrix (Space A T i) (Space A T i) ℂ :=
    fun i => Sum.rec (motive := fun j => Matrix (Space A T j) (Space A T j) ℂ)
      (fun s => U s) (fun t => P (c t)) i
  have hW (i) : ∃ W : Witness (family K p i) (rate K p i),
      ∀ y,(W.V y-((1/6000:ℝ):ℂ) • (1 : Matrix (Space A T i) (Space A T i) ℂ)).PosDef := by
    rcases i with s|t
    · obtain ⟨W,hW⟩ := BinaryPadding.supply (hd s) (ht s) (hu s) (hv s) (hδ s) (hb s) (hn s)
      exact ⟨W,fun y => CombinedGain.weaker (hW y) (by norm_num)⟩
    exact PauliPadding.witness (hp t) (hm t) (he t)
  have ht₁ : ∀ i,(V i)ᴴ*V i=1 := by
    rintro (s|t)
    · exact hu s
    exact (PauliDistance.unit (c t)).1
  have ht₂ : ∀ i,V i*(V i)ᴴ=1 := by
    rintro (s|t)
    · exact hv s
    exact (PauliDistance.unit (c t)).2
  have h₀ : ∀ i,0 ≤ d i := by
    rintro (s|t)
    · exact hδ s
    exact (residual (hp t) (hm t) (he t)).1
  have h₁ : ∀ i,d i ≤ 1/2 := by
    rintro (s|t)
    · exact CombinedGain.small (by exact_mod_cast hd s) (hb s)
    exact (residual (hp t) (hm t) (he t)).2.trans (by norm_num)
  have h₂ : ∀ i,diamondAtMost (family K p i) (V i) (d i) := by
    rintro (s|t)
    · exact hn s
    exact (PauliDistance.exact_test (hp t) (hm t) (c t) _).mpr le_rfl
  obtain ⟨θ,hθ,htr,hv',hq,hb'⟩ := CombinedGain.estimates (A := Space A T) (E := Errors E T)
    (K := family K p) (h := rate K p) (a := 1/6000) (by norm_num) (by norm_num)
    hW ht₁ ht₂ h₀ h₁ h₂
  rw [Fintype.sum_sum_type] at hq
  refine ⟨θ,hθ,htr,hv',hq,fun ρ hρ htrace => ?_⟩
  obtain ⟨hr,hi⟩ := hb' ρ hρ htrace
  exact ⟨le_trans (le_of_eq (by ring)) hr,le_trans (le_of_eq (by ring)) hi⟩

end UnitaryCapacity.MixedGain
