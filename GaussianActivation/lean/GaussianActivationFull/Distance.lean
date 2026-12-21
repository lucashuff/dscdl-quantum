module

public import GaussianActivationFull.Dilation

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Positive (ρ : Trace H) : Prop := ∃ (I : Type) (u : Tensor I H), ρ = dyad u u

def State (ρ : Trace H) : Prop := Positive ρ ∧ tr ρ = 1

def Contractive (B : Op H) : Prop := ∀ v, ‖B v‖ ≤ ‖v‖

def normTests (ρ : Trace H) : Set ℝ := {r | ∃ B, Contractive B ∧ r = (ρ.val B).re}

/-- Predual or trace norm, written in dual form. -/
def traceNorm (ρ : Trace H) : ℝ := sSup (normTests ρ)

lemma amp_contract {B : Op H} (h : Contractive B) : Contractive (amplify I B) := by
  intro v
  exact lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) fun i => h (v i)

lemma dyad_bound (u v : Tensor I H) {B : Op H} (h : Contractive B) :
    ‖(dyad u v).val B‖ ≤ ‖u‖ * ‖v‖ :=
  (norm_inner_le_norm (𝕜 := ℂ) u (amplify I B v)).trans
    (mul_le_mul_of_nonneg_left (amp_contract h v) (norm_nonneg u))

lemma zero_test (ρ : Trace H) : 0 ∈ normTests ρ :=
  ⟨0,fun v => by simp,by simp⟩

lemma normTests_bdd (ρ : Trace H) : BddAbove (normTests ρ) := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  refine ⟨‖u‖ * ‖v‖,?_⟩
  rintro _ ⟨B,h,rfl⟩
  exact (Complex.re_le_norm _).trans (dyad_bound u v h)

lemma eval_le_traceNorm (ρ : Trace H) {B : Op H} (h : Contractive B) :
    (ρ.val B).re ≤ traceNorm ρ := le_csSup (normTests_bdd ρ) ⟨B,h,rfl⟩

lemma traceNorm_nonneg (ρ : Trace H) : 0 ≤ traceNorm ρ :=
  le_csSup (normTests_bdd ρ) (zero_test ρ)

lemma traceNorm_le {ρ : Trace H} {r : ℝ}
    (h : ∀ B, Contractive B → (ρ.val B).re ≤ r) : traceNorm ρ ≤ r := by
  refine csSup_le ⟨0,zero_test ρ⟩ ?_
  rintro _ ⟨B,hB,rfl⟩
  exact h _ hB

lemma traceNorm_dyad (u v : Tensor I H) : traceNorm (dyad u v) ≤ ‖u‖ * ‖v‖ :=
  traceNorm_le fun _ h => (Complex.re_le_norm _).trans (dyad_bound u v h)

lemma Positive.traceNorm_eq {ρ : Trace H} (h : Positive ρ) :
    traceNorm ρ = (tr ρ).re := by
  refine le_antisymm ?_ (eval_le_traceNorm ρ (B := 1) (fun _ => le_rfl))
  obtain ⟨I,u,rfl⟩ := h
  rw [tr_dyad,ip_square,Complex.ofReal_re,pow_two]
  exact traceNorm_dyad u u

lemma abs_eval (ρ : Trace H) {B : Op H} (h : Contractive B) :
    ‖ρ.val B‖ ≤ traceNorm ρ := by
  set z := ρ.val B
  by_cases hz : z = 0
  · rw [hz,norm_zero]; exact traceNorm_nonneg ρ
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  let c := conj z / (‖z‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    rw [show c = conj z / (‖z‖ : ℂ) from rfl,norm_div,RCLike.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
  have he : c*z = (‖z‖ : ℂ) := by
    rw [show c = conj z / (‖z‖ : ℂ) from rfl,div_mul_eq_mul_div,mul_comm (conj z),
      Complex.mul_conj',div_eq_iff hn]
    ring
  have ht := eval_le_traceNorm ρ (B := c • B) (fun v => by
    rw [_root_.smul_apply,norm_smul,hc,one_mul]; exact h v)
  rw [map_smul,smul_eq_mul,he,Complex.ofReal_re] at ht
  exact ht

variable [CompleteSpace H]

def Hermitian (ρ : Trace H) : Prop := ∀ B, ρ.val B.adjoint = conj (ρ.val B)

lemma Positive.hermitian {ρ : Trace H} (h : Positive ρ) : Hermitian ρ := by
  obtain ⟨I,v,rfl⟩ := h
  intro B
  rw [dyad_swap v v B,Complex.conj_conj]

omit [CompleteSpace H] in
lemma Channel.positive {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : Channel H K) {ρ : Trace H} (h : Positive ρ) : Positive (T.T ρ) := by
  obtain ⟨I,v,rfl⟩ := h
  obtain ⟨J,w,hw⟩ := T.cp (fun _ _ : Unit => dyad v v) ⟨I,fun _ => v,fun _ _ => rfl⟩
  exact ⟨J,w (),hw () ()⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma effect_sq (P : Effect H) (x : H) : ‖P.val x‖^2 ≤ (⟪x,P.val x⟫_ℂ).re := by
  obtain ⟨K,n,k,m,S,hS⟩ := positive_factor P.property.1
  have hb (v : H) : ‖S v‖ ≤ ‖v‖ := by
    have he := ((effect_bounds P.val).mp P.property v).2
    rw [← hS,ip_square,ip_square] at he
    exact le_of_sq_le_sq he.1 (norm_nonneg _)
  have hh := norm_inner_le_norm (𝕜 := ℂ) (S (P.val x)) (S x)
  rw [hS,ip_square,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
  rw [← hS,ip_square,Complex.ofReal_re]
  have h : ‖P.val x‖ ≤ ‖S x‖ := by
    nlinarith [hh.trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)),
      norm_nonneg (S x)]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma reflection_contracts (P : Effect H) : Contractive (P.val + P.val - 1) := by
  intro x
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖P.val x + P.val x - x‖^2 ≤ _
  have he (u : H) : ‖u‖^2 = (⟪u,u⟫_ℂ).re := by rw [ip_square,Complex.ofReal_re]
  rw [he]
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    P.property.1.inner_left_eq_inner_right x x,Complex.sub_re,Complex.add_re]
  rw [← he,← he]
  linarith [effect_sq P x]

variable [CompleteSpace H]

def binaryOf (B : Op H) : Op H :=
  (1/2 : ℂ) • 1 + (1/4 : ℂ) • (B + B.adjoint)

lemma binary_form (B : Op H) (v : H) :
    ⟪v,binaryOf B v⟫_ℂ = (((‖v‖^2 + (⟪v,B v⟫_ℂ).re)/2 : ℝ) : ℂ) := by
  change ⟪v,(1/2 : ℂ) • v + (1/4 : ℂ) • (B v + B.adjoint v)⟫_ℂ = _
  rw [inner_add_right,inner_smul_right,inner_smul_right,inner_add_right,
    B.adjoint_inner_right,← inner_conj_symm (𝕜 := ℂ) (B v) v,ip_square]
  have he (z : ℂ) : z + conj z = 2*(z.re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [he]
  push_cast
  ring

lemma is_effect {B : Op H} (h : Contractive B) :
    (binaryOf B).IsPositive ∧ (1-binaryOf B).IsPositive := by
  rw [effect_bounds]
  intro v
  have he : |(⟪v,B v⟫_ℂ).re| ≤ ‖v‖^2 := by
    rw [pow_two]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)))
  rw [binary_form,ip_square]
  exact ⟨⟨show 0 ≤ (‖v‖^2 + (⟪v,B v⟫_ℂ).re)/2 by linarith [(abs_le.mp he).1],rfl⟩,
    ⟨show (‖v‖^2 + (⟪v,B v⟫_ℂ).re)/2 ≤ ‖v‖^2 by linarith [(abs_le.mp he).2],rfl⟩⟩

/-- Half the trace norm on a self-adjoint, trace-zero input, as a
supremum over binary experiments. No maximizing test is assumed. -/
theorem half_traceNorm_iff {ρ : Trace H} (h : Hermitian ρ) (ht : tr ρ = 0) (r : ℝ) :
    traceNorm ρ / 2 ≤ r ↔ ∀ P : Effect H, (ρ.val P.val).re ≤ r := by
  change ρ.val 1 = 0 at ht
  constructor
  · intro hr P
    have hp := eval_le_traceNorm ρ (reflection_contracts P)
    rw [map_sub,map_add,ht,sub_zero,Complex.add_re] at hp
    linarith
  · intro hr
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    apply traceNorm_le
    intro B hb
    have hr' : (ρ.val (binaryOf B)).re ≤ r := hr ⟨_,is_effect hb⟩
    have he : ρ.val (binaryOf B) = ((ρ.val B).re : ℂ) / 2 := by
      rw [binaryOf,map_add,map_smul,map_smul,map_add,ht,h,
        smul_eq_mul,smul_eq_mul,mul_zero,zero_add]
      have hh (z : ℂ) : z + conj z = 2*(z.re : ℂ) := by
        apply Complex.ext <;> simp
        ring
      rw [hh]
      ring
    rw [he,show ((ρ.val B).re : ℂ) / 2 = (((ρ.val B).re / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re] at hr'
    linarith

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma independent_tests {B : Type} [Nonempty B] (s : Finset I) (g : I → B → ℝ) (f : I → ℝ)
    (h : ∀ i t, f i ≤ t ↔ ∀ b, g i b ≤ t) (r : ℝ) :
    ∑ i ∈ s, f i ≤ r ↔ ∀ a : I → B, ∑ i ∈ s, g i (a i) ≤ r := by
  classical
  constructor
  · intro hr a
    exact (Finset.sum_le_sum (fun i _ => (h i _).mp le_rfl (a i))).trans hr
  · induction s using Finset.induction_on generalizing r with
    | empty =>
      intro hr
      exact hr (fun _ => Classical.arbitrary B)
    | @insert i s hi ih =>
      intro hr
      rw [Finset.sum_insert hi,← le_sub_iff_add_le,h]
      intro b
      rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
      apply (ih _)
      intro a
      have he := hr (Function.update a i b)
      rw [Finset.sum_insert hi,Function.update_self,add_comm] at he
      have hs : ∑ j ∈ s, g j (Function.update a i b j) = ∑ j ∈ s, g j (a j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      rw [hs] at he
      exact (le_sub_iff_add_le).mpr (by linarith)


def zeroEffect (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Effect H :=
  ⟨0,ContinuousLinearMap.isPositive_zero,by rw [sub_zero]; exact ContinuousLinearMap.isPositive_one⟩

lemma eval_sum {s : Finset I} (ρ : I → Trace H) (B : Op H) :
    (∑ i ∈ s, ρ i).val B = ∑ i ∈ s, (ρ i).val B := by
  rw [Submodule.coe_sum,LinearMap.sum_apply]

lemma eval_sub (ρ σ : Trace H) (B : Op H) :
    (ρ-σ).val B = ρ.val B - σ.val B := rfl

lemma eval_smul (ρ : Trace H) (c : ℂ) (B : Op H) :
    (c • ρ).val B = c * ρ.val B := rfl

variable {d : ℕ} (σ : Fin d → Trace H)

def average : Trace H := (↑d : ℂ)⁻¹ • ∑ i, σ i

def secrecyError : ℝ := (∑ i, traceNorm (σ i - average σ)/2) / d

lemma average_tr (hd : 0 < d) (h : ∀ i, tr (σ i) = 1) :
    tr (average σ) = 1 := by
  unfold tr at *
  rw [average,eval_smul,eval_sum]
  simp [h,show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne']

lemma average_hermitian [CompleteSpace H] (h : ∀ i, Positive (σ i)) (i : Fin d) :
    Hermitian (σ i - average σ) := by
  intro B
  simp only [average,eval_sub,eval_smul,eval_sum,map_sub,map_mul,map_inv₀,map_natCast,map_sum,
    show ∀ j, (σ j).val B.adjoint = conj ((σ j).val B) from fun j => (h j).hermitian B]

lemma average_sum (hd : 0 < d) (P : Fin d → Effect H) :
    (d:ℝ) * (∑ i, ((σ i - average σ).val (P i).val).re) =
      ∑ i, ∑ j, (((σ i).val (P i).val).re - ((σ j).val (P i).val).re) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_sub,average,eval_smul,eval_sum,Complex.sub_re,
    show ((d:ℂ)⁻¹) = ((↑d : ℝ)⁻¹ : ℝ) by simp,Complex.re_ofReal_mul,
    Complex.re_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_sub,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem security_tests [CompleteSpace H] (hd : 0 < d) (hσ : ∀ i, State (σ i)) (ε : ℝ) :
    secrecyError σ ≤ ε ↔ ∀ P : Fin d → Effect H,
      ∑ i, ∑ j, (((σ i).val (P i).val).re - ((σ j).val (P i).val).re) ≤ (d:ℝ)^2 * ε := by
  have ht (i) : tr (σ i - average σ) = 0 := by
    change tr (σ i) - tr (average σ) = 0
    rw [(hσ i).2,average_tr σ hd (fun i => (hσ i).2),sub_self]
  let : Nonempty (Effect H) := ⟨zeroEffect H⟩
  have hh (i t) := half_traceNorm_iff (average_hermitian σ (fun i => (hσ i).1) i) (ht i) t
  rw [secrecyError,div_le_iff₀ (by positivity : 0 < (d:ℝ)),independent_tests _ _ _ hh]
  refine forall_congr' (fun P => ?_)
  rw [← average_sum σ hd,show (d:ℝ)^2*ε = d*(ε*d) by ring]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (d:ℝ))).symm

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)
    {N : Wire X Y} {V : C.Space →ₗᵢ[ℂ] Tensor I D.Space}

/-- Exact finite-code secrecy equivalence for every dilation of the channel.
The state used for comparison is the actual average complementary output. -/
theorem secrecy_iff (b : HilbertBasis J ℂ D.Space) (hv : N.Valid)
    (hV : IsAction C D N (marginal V).T)
    {d : ℕ} (hd : 0 < d) (ρ : Fin d → Trace C.Space) (hρ : ∀ i, State (ρ i)) (ε : ℝ) :
    Secret N (fun i => C.symbol (ρ i)) ε ↔
      secrecyError (fun i => (complement b V).T (ρ i)) ≤ ε := by
  let T := complement b V
  have hs (i) : State (T.T (ρ i)) :=
    ⟨T.positive (hρ i).1,(T.tp _).trans (hρ i).2⟩
  rw [security_tests _ hd hs]
  constructor
  · intro h P
    choose U hU hE using fun i => environment_split C D b hV (P i)
    have he := h U hU
    simp_rw [hE] at he
    exact he
  · intro h U hU
    choose P _ hP using fun i => split_environment C D b hv hV (hU i)
    simp_rw [hP]
    exact h P

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B H K I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (C : Chart X A) (D : Chart Y B)
    {N : Wire X Y} {T : Channel C.Space D.Space}
    {V : C.Space →ₗᵢ[ℂ] Tensor I D.Space}

def Quantum (T : Channel H K) (d : ℕ) (A : (Fin d → Trace H) → Prop) (ε : ℝ) : Prop :=
  ∃ (E : Encoder H (Fin d)) (R : Readout K (Fin d)),
    A (fun i => units E.E i i) ∧
      1-ε ≤ entanglementFidelity (R.D.comp (T.T.comp E.E))

def Private (b : HilbertBasis J ℂ K) (V : H →ₗᵢ[ℂ] Tensor I K)
    (d : ℕ) (A : (Fin d → Trace H) → Prop) (ε : ℝ) : Prop :=
  ∃ (ρ : Fin d → Trace H) (R : Readout K (Fin d)),
    (∀ i, State (ρ i)) ∧ A ρ ∧
    (d:ℝ) * (1-ε) ≤ ∑ i, (R.D ((marginal V).T (ρ i)) i i).re ∧
    secrecyError (fun i => (complement b V).T (ρ i)) ≤ ε

def symbolBudget (d : ℕ) (c : Option ℝ) (ρ : Fin d → Trace C.Space) :=
  Budget X (fun i => C.symbol (ρ i)) c

theorem quantum_iff (ht : IsAction C D N T.T) (d : ℕ) (c : Option ℝ) (ε : ℝ) :
    QuantumCode N d c ε ↔ Quantum T d (symbolBudget C d c) ε := by
  constructor
  · rintro ⟨f,S,hp,htp,ha,hf⟩
    obtain ⟨E,rfl⟩ := (encoder_equivalence C f).mp ⟨hp,htp⟩
    refine ⟨E,readout D S,ha,?_⟩
    rwa [← fidelity_eq C D ht E _ S (readout_of_decoder D S)]
  · rintro ⟨E,R,ha,hf⟩
    obtain ⟨S,hs⟩ := decoder_of_readout D R
    obtain ⟨hp,htp⟩ := (encoder_equivalence C _).mpr ⟨E,rfl⟩
    exact ⟨_,S,hp,htp,ha,(fidelity_eq C D ht E R S hs).symm ▸ hf⟩

theorem state_iff (f : X.V → ℂ) :
    Normal X (fun _ _ : Unit => f) ∧ f 0 = 1 ↔
      ∃ ρ : Trace C.Space, State ρ ∧ C.symbol ρ = f := by
  constructor
  · rintro ⟨hp,ht⟩
    obtain ⟨σ,⟨⟨I,v,hv⟩,he⟩,_⟩ := (matrix_trace_bochner C _).mp hp
    have hh : C.symbol (σ () ()) = f := congrFun (congrFun he ()) ()
    exact ⟨σ () (),⟨⟨I,v (),hv () ()⟩,by rw [← C.symbol_zero,hh,ht]⟩,hh⟩
  · rintro ⟨ρ,⟨⟨I,v,rfl⟩,ht⟩,rfl⟩
    exact ⟨C.normal (ρ := fun _ _ : Unit => dyad v v)
      ⟨I,fun _ => v,fun _ _ => rfl⟩,(C.symbol_zero _).trans ht⟩

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma correct_iff (ht : IsAction C D N T.T) {d : ℕ}
    (ρ : Fin d → Trace C.Space) (R : Readout D.Space (Fin d))
    (S : Decoder Y (Fin d)) (hs : Agrees D R S.read) (ε : ℝ) :
    Correct N (fun i => C.symbol (ρ i)) S ε ↔
      (d:ℝ)*(1-ε) ≤ ∑ i, (R.D (T.T (ρ i)) i i).re := by
  have he (i) : S.read (N.act (C.symbol (ρ i))) i i = R.D (T.T (ρ i)) i i := by
    rw [← ht,hs]
  simp only [Correct,he]

theorem private_iff (b : HilbertBasis J ℂ D.Space) (hv : N.Valid)
    (hV : IsAction C D N (marginal V).T)
    {d : ℕ} (hd : 0 < d) (c : Option ℝ) (ε : ℝ) :
    PrivateCode N d c ε ↔ Private b V d (symbolBudget C d c) ε := by
  constructor
  · rintro ⟨f,S,hp,htp,ha,hc,hs⟩
    choose ρ hρ he using fun i => (state_iff C (f i)).mp ⟨hp i,htp i⟩
    have hh : f = fun i => C.symbol (ρ i) := (funext he).symm
    subst f
    exact ⟨ρ,readout D S,hρ,ha,
      (correct_iff C D hV ρ _ S (readout_of_decoder D S) ε).mp hc,
      (secrecy_iff C D b hv hV hd ρ hρ ε).mp hs⟩
  · rintro ⟨ρ,R,hρ,ha,hc,hs⟩
    obtain ⟨S,hS⟩ := decoder_of_readout D R
    have hp (i) := (state_iff C (C.symbol (ρ i))).mpr ⟨_,hρ i,rfl⟩
    exact ⟨_,S,fun i => (hp i).1,fun i => (hp i).2,ha,
      (correct_iff C D hV ρ R S hS ε).mpr hc,(secrecy_iff C D b hv hV hd ρ hρ ε).mpr hs⟩

end GaussianActivation.Oscillator

end
