module

public import UnitaryCapacity.Ensemble
public import UnitaryCapacity.Complement
public import UnitaryCapacity.Interior

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Dimension bounds for regularized quantities. In particular all
suprema below have nonempty bounded domains on physical channels. -/
namespace UnitaryCapacity.InformationBound
open Operators Channel Stationary Spectral Interior Measurement
open Ensemble UnitaryCapacity.Complement
open scoped ComplexOrder

variable {A B E I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem entropy_upper [Nonempty A] {X : Matrix A A ℂ}
    (hx : X.PosSemidef) (ht : X.trace=1) :
    entropy X ≤ Real.log (Fintype.card A) := by
  let d := (Fintype.card A:ℝ)
  have hd : 0 < d := by unfold d;positivity
  have hx' : ∑ i,hx.1.eigenvalues i=1 := by rw [← spectrum_sum hx.1,ht];rfl
  have h := gibbs hx.eigenvalues_nonneg (fun _ => inv_pos.mpr hd)
  have hu : ∑ _ : A,d⁻¹=1 := by
    rw [Finset.sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hd.ne'
  simp only [hx',hu,sub_self,divergence,Real.log_inv,mul_add,sub_neg_eq_add,
    Finset.sum_add_distrib,← Finset.sum_mul,one_mul] at h
  rw [entropy_eigen hx.1]
  change _ ≤ Real.log d
  linarith

variable [Nonempty B] [Nonempty E]

theorem coherent_bounds {K : E → Matrix B A ℂ} (h : ∑ e,(K e)ᴴ*K e=1)
    {X : Matrix A A ℂ} (hx : X.PosSemidef) (ht : X.trace=1) :
    -Real.log (Fintype.card E) ≤ coherent K X ∧
    coherent K X ≤ Real.log (Fintype.card B) := by
  have hr := (recv_trace h X).trans ht
  have he := (env_trace h X).trans ht
  have hp := recv_pos K hx
  have hq := env_pos K hx
  rw [coherent]
  constructor
  · linarith [ent_nonneg hp hr,entropy_upper hq he]
  linarith [ent_nonneg hq he,entropy_upper hp hr]

theorem information_upper {K : E → Matrix B A ℂ} (h : ∑ e,(K e)ᴴ*K e=1)
    {p : I → ℝ} {X : I → Matrix A A ℂ}
    (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hx : ∀ i,(X i).PosSemidef) (ht : ∀ i,(X i).trace=1) :
    information K p X ≤ Real.log (Fintype.card B)+Real.log (Fintype.card E) := by
  obtain ⟨hy,hs⟩ := average hp hm hx ht
  have hi := Finset.sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (coherent_bounds h (hx i) (ht i)).1 (hp i)
  rw [← Finset.sum_mul,hm,one_mul] at hi
  rw [Ensemble.identity]
  linarith [(coherent_bounds h hy hs).2]

theorem log_dim (J : Type) [Fintype J] (n : ℕ) :
    Real.log (Fintype.card (Fin n → J))=(n:ℝ)*Real.log (Fintype.card J) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]

end UnitaryCapacity.InformationBound

