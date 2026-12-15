module

public import UnitaryCapacity.Operational
public import UnitaryCapacity.Bins
public import UnitaryCapacity.Risk
public import UnitaryCapacity.Levels

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exponential entanglement-transmission converse. The code bound
uses a fixed number of spectral bins. It is uniform over message sizes
above threshold and both trace-preserving Kraus families. -/
namespace UnitaryCapacity.Strong
open Operators Spectral Channel Stationary Additivity Coding Operational Risk
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

set_option maxHeartbeats 1200000 in
theorem branch {K : E → Matrix A A ℂ} {U : Matrix A A ℂ}
    {θ : Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.trace=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : A → ℝ} {r : E → ℝ} (hp : ∀ i,0 < p i) (hr : ∀ e,0 < r e)
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=spec r)
    {H : ℝ} (hs : ∀ X,tangent K θ X=X.trace * (H:ℂ))
    {s ε : ℝ} (hε : 0 < ε) (hs' : 0 < s)
    (hm : ∀ e b, Real.exp (s*((Real.log (r e^4)-Real.log (p b)-H)-ε/2)) ≤
      1+s*(Real.log (r e^4)-Real.log (p b)-H))
    {n : ℕ} (hn : 0 < n)
    (hf : ∀ X : Matrix (Fin n → A) (Fin n → A) ℂ,X.PosSemidef → X.trace=1 →
      ∃ W : Matrix (Fin n → A) (Fin n → A) ℂ, W.PosDef ∧
        hsSq (weighted (power K n) (fun e => ∏ i,r (e i)) X W) ≤ 1 ∧
        ∀ L : Matrix (Fin n → A) (Fin n → A) ℂ,L.IsHermitian →
          L*L=tensor (S := Fin n) (A := fun _ => A) (B := fun _ => A)
            (fun _ => recv K θ) → (L*W⁻¹*L*W⁻¹).trace.re ≤ 1)
    {M G : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype G]
    {D : G → Matrix M (Fin n → A) ℂ}
    (hd : ∑ j,(D j)ᴴ*D j=1)
    (hage : (n:ℝ)*(H+4*ε) ≤ Real.log (Fintype.card M))
    (Z : Matrix (Fin n → A) M ℂ) (hZ : (Z*Zᴴ).trace=1) :
    (∑ e,∑ j,Complex.normSq (D j*power K n e*Z).trace) ≤ (Fintype.card M:ℝ)*
      (2*((Levels.count (fun e => r e^4) ε:ℝ)*Real.exp (-((n:ℝ)*ε)) +
        Real.exp (-((n:ℝ)*(s*ε/2))))) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let q := fun e => r e^4
  have hq (e) : 0 < q e := pow_pos (hr e) _
  have hz' : env K θ=diagR q := hz.trans (spec_diag r)
  have hq1 (e) : q e ≤ 1 := (Finset.single_le_sum (f := q) (fun _ _ => (hq _).le)
    (mem_univ e)).trans_eq (env_mass ht hθ hz')
  have hm' : 0 < (Fintype.card M:ℝ) := by positivity
  rw [← Fintype.card_fin n] at hage
  obtain ⟨l,b,c,T,hb,hc',he,hT,ha,hbad⟩ :=
    Levels.boundaries (S := Fin n) hq hq1 hp hε hm' hage
  obtain ⟨hv,hv'⟩ := Transport.unitary_tensor (S := Fin n) (B := fun _ => A)
    (U := fun _ => U) (fun _ => hu) (fun _ => hu')
  have hroot := Polar.spectral_sqrt hv (recv_spectrum (S := Fin n) hy)
    (fun x => (Finset.prod_pos fun i _ => hp (x i)).le)
  let R := fun e : Fin n → E => ∏ i,r (e i)
  have hR (e) : 0 < R e := Finset.prod_pos fun _ _ => hr _
  have hR' (e) : R e^4 ≤ b (l e) := by
    unfold R
    rw [← Finset.prod_pow]
    exact he _
  have hps := Matrix.posSemidef_self_mul_conjTranspose Z
  obtain ⟨W,hw,hf',hf''⟩ := hf _ hps hZ
  have hh := exceptional ht hu hu' hy hz' hs hs' hm _ hps hZ (fun e => T (l e)) hbad
  have h := Bins.pure hd hv hv' hR hw hf' (hf'' _ hroot.1.1 hroot.2)
    hb hc' hR' hT (Real.exp_pos _).le ha hh
  simpa only [Fintype.card_fin] using h

set_option maxHeartbeats 1200000 in
theorem finite {K : E → Matrix A A ℂ} {U : Matrix A A ℂ}
    {θ : Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.trace=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : A → ℝ} {r : E → ℝ} (hp : ∀ i,0 < p i) (hr : ∀ e,0 < r e)
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=spec r)
    {H : ℝ} (hs : ∀ X,tangent K θ X=X.trace * (H:ℂ))
    {s ε : ℝ} (hε : 0 < ε) (hs' : 0 < s)
    (hm : ∀ e b, Real.exp (s*((Real.log (r e^4)-Real.log (p b)-H)-ε/2)) ≤
      1+s*(Real.log (r e^4)-Real.log (p b)-H))
    {n : ℕ} (hn : 0 < n)
    (hf : ∀ X : Matrix (Fin n → A) (Fin n → A) ℂ,X.PosSemidef → X.trace=1 →
      ∃ W : Matrix (Fin n → A) (Fin n → A) ℂ, W.PosDef ∧
        hsSq (weighted (power K n) (fun e => ∏ i,r (e i)) X W) ≤ 1 ∧
        ∀ L : Matrix (Fin n → A) (Fin n → A) ℂ,L.IsHermitian →
          L*L=tensor (S := Fin n) (A := fun _ => A) (B := fun _ => A)
            (fun _ => recv K θ) → (L*W⁻¹*L*W⁻¹).trace.re ≤ 1)
    {M F G : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype F] [Fintype G]
    {C : F → Matrix (Fin n → A) M ℂ} {D : G → Matrix M (Fin n → A) ℂ}
    (hc : ∑ i,(C i)ᴴ*C i=1) (hd : ∑ j,(D j)ᴴ*D j=1)
    (hage : (n:ℝ)*(H+4*ε) ≤ Real.log (Fintype.card M)) :
    fidelity (power K n) C D ≤
      2*((Levels.count (fun e => r e^4) ε:ℝ)*Real.exp (-((n:ℝ)*ε)) +
        Real.exp (-((n:ℝ)*(s*ε/2)))) := by
  exact Bins.code hc (branch ht hθ hu hu' hp hr hy hz hs hε hs' hm hn hf hd hage)

theorem absorb (C : ℝ) (hC : 0 ≤ C) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      2*(C*Real.exp (-((n:ℝ)*a))+Real.exp (-((n:ℝ)*b))) ≤ Real.exp (-((n:ℝ)*c)) := by
  let c := min a b/2
  have hc : 0 < c := half_pos (lt_min ha hb)
  have he := (exp_decay hc).const_mul (2*(C+1))
  rw [mul_zero] at he
  refine ⟨c,hc,(he.eventually (gt_mem_nhds zero_lt_one)).mono ?_⟩
  intro n hn
  change 2*(C+1)*Real.exp (-((n:ℝ)*c)) < 1 at hn
  have h (x : ℝ) (hx : min a b ≤ x) :
      Real.exp (-((n:ℝ)*x)) ≤ Real.exp (-((n:ℝ)*c))*Real.exp (-((n:ℝ)*c)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold c
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)]
  have h1 := mul_le_mul_of_nonneg_left (h a (min_le_left a b)) hC
  have h2 := mul_le_mul_of_nonneg_right hn.le (Real.exp_pos (-((n:ℝ)*c))).le
  linarith [h b (min_le_right a b)]

set_option maxHeartbeats 1000000 in
theorem exponential {K : E → Matrix A A ℂ} {θ : Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.trace=1) (hy : (recv K θ).PosDef)
    {r : E → ℝ} (hr : ∀ e,0 < r e) (hz : env K θ=spec r)
    {H : ℝ} (hs : ∀ X,tangent K θ X=X.trace * (H:ℂ))
    (hf : ∀ n : ℕ, 0 < n → ∀ X : Matrix (Fin n → A) (Fin n → A) ℂ,
      X.PosSemidef → X.trace=1 →
      ∃ W : Matrix (Fin n → A) (Fin n → A) ℂ, W.PosDef ∧
        hsSq (weighted (power K n) (fun e => ∏ i,r (e i)) X W) ≤ 1 ∧
        ∀ L : Matrix (Fin n → A) (Fin n → A) ℂ,L.IsHermitian →
          L*L=tensor (S := Fin n) (A := fun _ => A) (B := fun _ => A)
            (fun _ => recv K θ) → (L*W⁻¹*L*W⁻¹).trace.re ≤ 1)
    (g : ℝ) (hg : 0 < g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  let p := hy.1.eigenvalues
  let U := hy.1.eigenvectorUnitary
  let ε := g/4
  have hε : 0 < ε := by unfold ε; positivity
  let t (x : E × A) := Real.log (r x.1^4)-Real.log (p x.2)-H
  obtain ⟨s,hs',hm⟩ := Tilt.choose_step t hε
  obtain ⟨c,hc,hb⟩ := absorb (Levels.count (fun e => r e^4) ε) (by positivity)
    hε (by positivity : 0 < s*ε/2)
  refine ⟨c,hc,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with n hn hn'
  rintro k hk hR u ⟨f,h,C,D,hC,hD,hF⟩
  let : NeZero k := ⟨hk.ne'⟩
  have hR' : (n:ℝ)*(H+4*ε) ≤ Real.log (Fintype.card (Fin k)) := by
    rw [Fintype.card_fin,show 4*ε=g by unfold ε;ring]
    exact hR
  exact hF.trans ((finite ht hθ (left_unitary U) (right_unitary U)
    hy.eigenvalues_pos hr (diagonalize hy.1) hz hs hε hs' (fun e b => hm (e,b))
    hn' (hf n hn') hC hD hR').trans hn)

end UnitaryCapacity.Strong

