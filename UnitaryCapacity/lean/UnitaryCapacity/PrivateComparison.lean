module

public import UnitaryCapacity.Regularized

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A Watanabe-type equivalence for full-support block optimizers.
The private coding and rectangular-channel coding interpretations
are separate from this statement about regularized information. -/
namespace UnitaryCapacity.PrivateComparison
open Operators Channel Stationary Spectral Ensemble UnitaryCapacity.Complement Regularized
open scoped ComplexOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] [Nonempty E] {K : E → Matrix B A ℂ}

theorem gap (h : ∑ e,(K e)ᴴ*K e=1)
    {n : ℕ} (hn : 0 < n) {θ ξ : Matrix (Fin n → A) (Fin n → A) ℂ}
    (hθ : θ.PosDef) (hs : θ.trace=1)
    (hx : ξ.PosSemidef) (ht : ξ.trace=1) (hv : coherent (block K n) ξ < 0) :
    coherent (block K n) θ/n < privateRate K := by
  obtain ⟨p,X,hp,hm,hX,htr,_,hgt⟩ := advantage hθ hs hx ht hv
  refine (div_lt_div_of_pos_right hgt (by positivity : (0:ℝ) < n)).trans_le ?_
  exact le_csSup (bounded h) ⟨n,_,inferInstance,p,X,hn,hp,hm,hX,htr,rfl⟩

theorem equivalence (h : ∑ e,(K e)ᴴ*K e=1) (q : ℝ)
    (ho : ∀ n : ℕ,0 < n → ∃ θ : Matrix (Fin n → A) (Fin n → A) ℂ,
      θ.PosDef ∧ θ.trace=1 ∧ coherent (block K n) θ=n*q ∧
      ∀ X : Matrix (Fin n → A) (Fin n → A) ℂ,
        X.PosSemidef → X.trace=1 → coherent (block K n) X ≤ n*q) :
    coherentRate K=q ∧ q ≤ privateRate K ∧
    (privateRate K=q ↔ coherentRate (other K)=0) := by
  have he : coherentRate K=q := by
    obtain ⟨θ,hθ,hs,hv,_⟩ := ho 1 (by decide)
    have hm : q ∈ coherentValues K :=
      ⟨1,θ,by decide,hθ.posSemidef,hs,by rw [hv];simp⟩
    refine le_antisymm (csSup_le ⟨q,hm⟩ ?_) (le_csSup (bounded_coherent h) hm)
    rintro y ⟨n,X,hn,hx,ht,rfl⟩
    obtain ⟨_,_,_,_,hu⟩ := ho n hn
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm q]
    exact hu X hx ht
  have hl : q ≤ privateRate K := he ▸ private_dominates h
  refine ⟨he,hl,?_⟩
  rw [zero_iff h]
  constructor
  · intro hq n hn X hx ht
    obtain ⟨θ,hθ,hs,hv,_⟩ := ho n hn
    by_contra hh
    have hgt := gap h hn hθ hs hx ht (lt_of_not_ge hh)
    rw [hv,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0),hq] at hgt
    exact lt_irrefl _ hgt
  intro hz
  refine le_antisymm (csSup_le ⟨_,refinement K (Regularized.zero K)⟩ ?_) hl
  rintro y ⟨n,I,f,p,X,hn,hp,hm,hx,ht,rfl⟩
  obtain ⟨_,_,_,_,hu⟩ := ho n hn
  obtain ⟨ha,hs⟩ := average hp hm hx ht
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm q,Ensemble.identity]
  exact le_trans (sub_le_self _ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i) (hz n hn _ (hx i) (ht i)))) (hu _ ha hs)

end UnitaryCapacity.PrivateComparison

