module

public import UnitaryCapacity.LocalCapacity
public import UnitaryCapacity.PauliSite
public import UnitaryCapacity.Pauli

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact capacity of a qubit Pauli channel throughout the entire
closed box of per-error probabilities. The signed path condition is
discharged by the checked rational certificate. -/
namespace UnitaryCapacity.PauliOperational
open Channel Stationary Transport Operators Coding Operational Additivity
open PauliData Pauli PauliChannel PauliReference Filter Topology
open scoped ComplexOrder

def bits (p : Weights) := -∑ i,p i*(Real.log (p i)/Real.log 2)

theorem in_bits (p : Weights) : hashing p / Real.log 2 = 1-bits p := by
  have hp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [hashing,bits,add_div,div_self hp,sub_neg_eq_add,Finset.sum_div]
  simp only [mul_div_assoc]

theorem witness {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ 1/600) :
    Nonempty (Site.Witness (K p) (hashing p)) :=
  PauliSite.supply (fun l _ hl hr => Pauli.theta_psd l hl hr) hp hm hb

theorem exact_capacity {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ 1/600) :
    capacity (K p)=Real.log 2+∑ i,p i*Real.log (p i) ∧
    Q₁ (K p)=capacity (K p) ∧ capacity (K p)/Real.log 2=1-bits p ∧
    (∀ R : ℝ,achievable (K p) R ↔ 0 ≤ R ∧ R ≤ hashing p) ∧
    ∀ n : ℕ, Q₁ (power (K p) n)=n*hashing p ∧
      (∀ ρ : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,ρ.PosSemidef → ρ.trace=1 →
        coherent (power (K p) n) ρ ≤ n*hashing p) ∧
      ∃! ρ : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,ρ.PosSemidef ∧ ρ.trace=1 ∧
        coherent (power (K p) n) ρ=Q₁ (power (K p) n) := by
  obtain ⟨W⟩ := witness hp hm hb
  obtain ⟨hc,hq,hr⟩ := LocalCapacity.identify W
  exact ⟨hc,hq.trans hc.symm,by rw [hc,in_bits],hr,SingleSite.powers W⟩

theorem exponential {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ 1/600) (g : ℝ) (hg : 0 < g) :
    ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(hashing p+g) ≤ Real.log k →
      ∀ (F G : Type) [Fintype F] [Fintype G]
        (C : F → Matrix (Fin n → Qubit) (Fin k) ℂ)
        (D : G → Matrix (Fin k) (Fin n → Qubit) ℂ),
        (∑ i,(C i)ᴴ*C i=1) → (∑ j,(D j)ᴴ*D j=1) →
        fidelity (power (K p) n) C D ≤ Real.exp (-((n:ℝ)*c)) := by
  obtain ⟨W⟩ := witness hp hm hb
  obtain ⟨c,hc,he⟩ := LocalCapacity.exponential W g hg
  refine ⟨c,hc,he.mono fun n h k hk hr F G _ _ C D hC hD => ?_⟩
  exact h k hk hr _ (Operational.reindex hC hD le_rfl)

theorem at_uniform {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) :
    coherent (K p) ((2:ℂ)⁻¹ • (1 : One))=hashing p := by
  rw [← PauliChannel.theta,coherent_eq_recv (same_output p) faithful.posSemidef,
    PauliReference.value hp hm]

theorem optimizer {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ 1/600) (n : ℕ)
    {ρ : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    coherent (power (K p) n) ρ=Q₁ (power (K p) n) ↔
      ρ=((2:ℂ)^n)⁻¹ • (1 : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) := by
  let X := fun _ : Fin n => R 0
  let Z := tensor (A := fun _ : Fin n => Qubit) (B := fun _ => Qubit) X
  have hpZ : Z.PosSemidef := tensor_psd (fun _ => faithful.posSemidef)
  have htZ : Z.trace=1 := by unfold Z;rw [tensor_trace];simp [X,tr_ref]
  have hZ : Z=((2:ℂ)^n)⁻¹ • (1 : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) := by
    unfold Z X
    simp_rw [PauliChannel.theta,tensor_smul,tensor_one,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,inv_pow]
  obtain ⟨hv,_,hu⟩ := (exact_capacity hp hm hb).2.2.2.2 n
  have hopt : coherent (power (K p) n) Z=Q₁ (power (K p) n) := by
    have he := SingleTensor.coherent_product (S := Fin n) (A := fun _ => Qubit)
      (E := fun _ => Label) (K := fun _ => K p) (X := X) (fun _ => preserves hp hm)
      (fun _ => faithful.posSemidef) (fun _ => tr_ref)
    have hi : coherent (K p) (R 0)=hashing p := by
      rw [PauliChannel.theta,at_uniform hp hm]
    simp only [X,hi,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at he
    exact he.trans hv.symm
  rw [← hZ]
  exact ⟨fun hx => hu.unique ⟨hρ,ht,hx⟩ ⟨hpZ,htZ,hopt⟩,fun hx => by rw [hx,hopt]⟩

end UnitaryCapacity.PauliOperational

