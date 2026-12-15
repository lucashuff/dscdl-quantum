module

public import UnitaryCapacity.LocalCapacity
public import UnitaryCapacity.PrivateComparison
public import UnitaryCapacity.Relabel

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact regularized information and Watanabe's criterion for
one qualifying site and for any fixed heterogeneous product.
The private side is expressed purely in terms of finite ensembles. -/
namespace UnitaryCapacity.PrivateSites
open Operators Channel Context Expect Site Stationary Spectral Products Transport
open UnitaryCapacity.Complement Regularized Additivity Operational
open scoped ComplexOrder

section One
variable {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype E] [DecidableEq E] [Nonempty E] {K : E → Matrix A A ℂ} {h : ℝ}

theorem single (W : Witness K h) :
    capacity K=h ∧ coherentRate K=h ∧ h ≤ privateRate K ∧
      (privateRate K=h ↔ coherentRate (other K)=0) := by
  refine ⟨(LocalCapacity.identify W).1,PrivateComparison.equivalence W.tpK _ ?_⟩
  intro n _
  obtain ⟨hp,ht,he,_⟩ := LocalProducts.optimal (S := Fin n) (A := fun _ => A)
    (E := fun _ => E) (K := fun _ => K) (h := fun _ => h) (fun _ => W)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact ⟨_,hp,ht,he,(SingleSite.powers W n).2.1⟩

end One

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)] [∀ s,Nonempty (A s)]
    [∀ s,Fintype (E s)] [∀ s,DecidableEq (E s)] {K : Family E A} {h : S → ℝ}

set_option maxHeartbeats 1200000 in
theorem repeated (W : ∀ s,Witness (K s) (h s)) (n : ℕ) :
    let θ := tensor (fun s => (W s).θ)
    let T := tensor (S := Fin n) (A := fun _ => Tuple A) (B := fun _ => Tuple A)
      (fun _ => θ)
    T.PosDef ∧ T.trace=1 ∧ coherent (power (prodK K) n) T=n*(∑ s,h s) ∧
    ∀ X : Matrix (Fin n → Tuple A) (Fin n → Tuple A) ℂ,X.PosSemidef → X.trace=1 →
      X ≠ T → coherent (power (prodK K) n) X < n*(∑ s,h s) := by
  intro θ T
  obtain ⟨hp,ht,he,hm⟩ := LocalProducts.optimal (S := Fin n × S)
    (A := fun s => A s.2) (E := fun s => E s.2)
    (K := fun s => K s.2) (h := fun s => h s.2) (fun s => W s.2)
  have hr := Relabel.optimum (Regroup.flatten (Fin n) A) (Regroup.flatten (Fin n) E)
    (Regroup.repeat_K K) hp ht he hm
  have hv : (∑ s : Fin n × S,h s.2)=n*(∑ s,h s) := by
    rw [Fintype.sum_prod_type]
    simp
  rw [hv,← Regroup.repeat_tensor (Fin n) (fun s => (W s).θ)] at hr
  exact hr

theorem power_value (W : ∀ s,Witness (K s) (h s)) (n : ℕ) :
    Q₁ (power (prodK K) n)=n*(∑ s,h s) ∧
    ∀ X : Matrix (Fin n → Tuple A) (Fin n → Tuple A) ℂ,X.PosSemidef → X.trace=1 →
      coherent (power (prodK K) n) X ≤ n*(∑ s,h s) := by
  obtain ⟨hp,ht,he,hm⟩ := repeated W n
  have hu : ∀ X : Matrix (Fin n → Tuple A) (Fin n → Tuple A) ℂ,
      X.PosSemidef → X.trace=1 → coherent (power (prodK K) n) X ≤ n*(∑ s,h s) := by
    intro X hx hx'
    by_cases hv : X=tensor (S := Fin n) (A := fun _ => Tuple A)
        (B := fun _ => Tuple A) (fun _ => tensor (fun s => (W s).θ))
    · rw [hv,he]
    exact (hm X hx hx' hv).le
  refine ⟨Eq.trans (Transport.value hp.posSemidef ht ?_) he,hu⟩
  exact fun X hx hx' => (hu X hx hx').trans_eq he.symm

theorem product [∀ s,Nonempty (E s)] (W : ∀ s,Witness (K s) (h s)) :
    capacity (prodK K)=(∑ s,h s) ∧ coherentRate (prodK K)=(∑ s,h s) ∧
    (∑ s,h s) ≤ privateRate (prodK K) ∧
    (privateRate (prodK K)=(∑ s,h s) ↔ coherentRate (other (prodK K))=0) := by
  refine ⟨(LocalCapacity.product W).1,PrivateComparison.equivalence
    (prodK_tp (K := K) (fun s => (W s).tpK)) _ ?_⟩
  intro n _
  obtain ⟨hp,ht,he,_⟩ := repeated W n
  exact ⟨_,hp,ht,he,(power_value W n).2⟩

end UnitaryCapacity.PrivateSites

