module

public import UnitaryCapacity.InformationBound

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The regularized private and coherent information expressions.
The latter is defined also for rectangular complementary channels.
Operational interpretations of the private expression use the
external private coding theorem. -/
namespace UnitaryCapacity.Regularized
open Operators Channel Stationary Spectral Ensemble UnitaryCapacity.Complement InformationBound
open scoped ComplexOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]

def coherentValues (K : E → Matrix B A ℂ) : Set ℝ :=
  {x | ∃ (n : ℕ) (ρ : Matrix (Fin n → A) (Fin n → A) ℂ),
    0 < n ∧ ρ.PosSemidef ∧ ρ.trace=1 ∧ coherent (block K n) ρ/n=x}

def privateValues (K : E → Matrix B A ℂ) : Set ℝ :=
  {x | ∃ (n : ℕ) (I : Type) (_f : Fintype I) (p : I → ℝ)
      (ρ : I → Matrix (Fin n → A) (Fin n → A) ℂ),
    0 < n ∧ (∀ i,0 ≤ p i) ∧ (∑ i,p i)=1 ∧
    (∀ i,(ρ i).PosSemidef) ∧ (∀ i,(ρ i).trace=1) ∧ information (block K n) p ρ/n=x}

def coherentRate (K : E → Matrix B A ℂ) := sSup (coherentValues K)
def privateRate (K : E → Matrix B A ℂ) := sSup (privateValues K)

theorem refinement (K : E → Matrix B A ℂ) :
    coherentValues K ⊆ privateValues K := by
  rintro x ⟨n,ρ,hn,hp,ht,rfl⟩
  obtain ⟨p,X,h₁,h₂,h₃,h₄,h₅,h₆⟩ := resolution (block K n) hp
  rw [ht,Complex.one_re] at h₂
  refine ⟨n,_,inferInstance,p,X,hn,h₁,h₂,h₃,h₄,?_⟩
  rw [Ensemble.identity,h₅]
  simp only [h₆,mul_zero,Finset.sum_const_zero,sub_zero]

theorem zero [Nonempty A] (K : E → Matrix B A ℂ) : 0 ∈ coherentValues K := by
  let i : Fin 1 → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let v : (Fin 1 → A) → ℂ := Pi.single i 1
  refine ⟨1,vecMulVec v (star v),by decide,posSemidef_vecMulVec_self_star _,?_,?_⟩
  · simp [v,Matrix.trace_vecMulVec,dotProduct,Pi.single_apply]
  rw [RankTest.pure,zero_div]

variable [Nonempty B] [Nonempty E] {K : E → Matrix B A ℂ}

theorem bounded (h : ∑ e,(K e)ᴴ*K e=1) : BddAbove (privateValues K) := by
  refine ⟨Real.log (Fintype.card B)+Real.log (Fintype.card E),?_⟩
  rintro x ⟨n,I,f,p,ρ,hn,hp,hm,hx,ht,rfl⟩
  have hb := information_upper (block_tp h n) hp hm hx ht
  rw [log_dim,log_dim] at hb
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
  exact hb.trans_eq (by ring)

theorem bounded_coherent (h : ∑ e,(K e)ᴴ*K e=1) : BddAbove (coherentValues K) :=
  (bounded h).mono (refinement K)

theorem private_dominates [Nonempty A] (h : ∑ e,(K e)ᴴ*K e=1) :
    coherentRate K ≤ privateRate K :=
  csSup_le_csSup (bounded h) ⟨_,zero K⟩ (refinement K)

theorem zero_iff [Nonempty A] (h : ∑ e,(K e)ᴴ*K e=1) :
    coherentRate (other K)=0 ↔
    ∀ n : ℕ,0 < n → ∀ X : Matrix (Fin n → A) (Fin n → A) ℂ,
      X.PosSemidef → X.trace=1 → 0 ≤ coherent (block K n) X := by
  have hb := bounded_coherent (tp h)
  constructor
  · intro he n hn X hx ht
    have hu := le_csSup hb (show coherent (block (other K) n) X/n ∈ coherentValues (other K) from
      ⟨n,X,hn,hx,ht,rfl⟩)
    change _ ≤ coherentRate (other K) at hu
    rw [powers,he,div_le_iff₀ (by positivity : (0:ℝ) < n),zero_mul,neg_nonpos] at hu
    exact hu
  intro hv
  refine le_antisymm (csSup_le ⟨_,zero _⟩ ?_) (le_csSup hb (zero _))
  rintro x ⟨n,X,hn,hx,ht,rfl⟩
  rw [powers]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hv n hn X hx ht)) (Nat.cast_nonneg _)

end UnitaryCapacity.Regularized

