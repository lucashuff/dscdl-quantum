module

public import UnitaryCapacity.Moments
public import UnitaryCapacity.Tilt

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The exceptional spectral weight of an arbitrary input. Stationarity
gives the entire tilted moment, even for an entangled state. -/
namespace UnitaryCapacity.Risk
open Operators Channel Spectral Stationary Moments
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E S : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype S]
    [DecidableEq S] [DecidableEq A] [DecidableEq B] [DecidableEq E]

set_option maxHeartbeats 800000 in
theorem exceptional {K : E → Matrix B A ℂ} {U : Matrix B B ℂ}
    {θ : Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {q : E → ℝ} (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=diagR q)
    {H : ℝ} (hs : ∀ X,tangent K θ X=X.trace * (H:ℂ))
    {s ε : ℝ} (hs' : 0 < s)
    (hm : ∀ e b, Real.exp (s*((Real.log (q e)-Real.log (p b)-H)-ε/2)) ≤
      1+s*(Real.log (q e)-Real.log (p b)-H))
    (X : Matrix (S → A) (S → A) ℂ) (hx : X.PosSemidef) (hn : X.trace=1)
    (T : (S → E) → Finset (S → B))
    (hbad : ∀ e b,b ∉ T e → (Fintype.card S:ℝ)*ε ≤
      ∑ j, (Real.log (q (e j))-Real.log (p (b j))-H)) :
    let L := prodK (S := S) (A := fun _ => A) (B := fun _ => B)
      (E := fun _ => E) (fun _ => K)
    let V := tensor (S := S) (A := fun _ => B) (B := fun _ => B) (fun _ => U)
    (∑ e, ∑ i, if i ∈ T e then 0 else (entry L V X e i).re) ≤
      Real.exp (-((Fintype.card S:ℝ)*(s*ε/2))) := by
  classical
  intro L V
  let t e b := Real.log (q e)-Real.log (p b)-H
  let w (x : (S → E) × (S → B)) := (entry L V X x.1 x.2).re
  have hw (x) : 0 ≤ w x := observed_nonneg _ _ hx _ _
  have hm' := moment_correlated (S := S) (A := fun _ => A) (B := fun _ => B)
    (E := fun _ => E) (K := fun _ => K) (U := fun _ => U)
    (w := fun _ e b => 1+s*t e b) (fun _ => neutral ht hu hu' hy hz hs s) X
  have hmass : (∑ x,w x*∏ j, (1+s*t (x.1 j) (x.2 j)))=1 := by
    rw [moment_apply,hn] at hm'
    have hh := congrArg Complex.re hm'
    rw [Fintype.sum_prod_type]
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.one_re,mul_zero,sub_zero] using hh
  have h := Tilt.tail (S := S) (I := (S → E) × (S → B))
    (t := fun j x => t (x.1 j) (x.2 j)) w hw (fun x => x.2 ∉ T x.1)
    hs' (fun _ _ => hm _ _) (fun _ => hbad _ _) hmass.le
  rw [Fintype.sum_prod_type] at h
  simpa only [w,ite_not] using h

omit [DecidableEq A] [DecidableEq E] in
theorem recv_spectrum {K : E → Matrix B A ℂ} {U : Matrix B B ℂ}
    {θ : Matrix A A ℂ} {p : B → ℝ} (hy : recv K θ=U*diagR p*Uᴴ) :
    let V := tensor (S := S) (A := fun _ => B) (B := fun _ => B) (fun _ => U)
    tensor (S := S) (A := fun _ => B) (B := fun _ => B) (fun _ => recv K θ)=
      V*diagR (fun x => ∏ i,p (x i))*Vᴴ := by
  intro V
  have he : diagR (fun x : S → B => ∏ i,p (x i)) =
      tensor (S := S) (A := fun _ => B) (B := fun _ => B) (fun _ => diagR p) := by
    simp only [diagR,tensor_diag,Complex.ofReal_prod]
  simp only [he,V,tensor_conj,tensor_mul,hy]

omit [Fintype E] [DecidableEq S] [DecidableEq A] in
theorem env_spectrum {K : E → Matrix B A ℂ} {θ : Matrix A A ℂ} {q : E → ℝ}
    (hz : env K θ = diagR q) :
    tensor (S := S) (A := fun _ => E) (B := fun _ => E) (fun _ => env K θ)=
      diagR (fun x => ∏ i,q (x i)) := by
  simp only [hz,diagR,tensor_diag,Complex.ofReal_prod]

theorem env_mass {K : E → Matrix B A ℂ} {θ : Matrix A A ℂ} {q : E → ℝ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.trace=1) (hz : env K θ=diagR q) :
    ∑ e,q e=1 := by
  have h := env_trace ht θ
  rw [hz,hθ,diagR,Matrix.trace_diagonal,← Complex.ofReal_sum] at h
  exact_mod_cast h

omit [Fintype E] in
theorem spec_diag (r : E → ℝ) :
    spec r=diagR (fun e => r e^4) := by
  simp [spec,diagR]

end UnitaryCapacity.Risk

