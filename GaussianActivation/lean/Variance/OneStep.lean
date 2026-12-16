module

public import Variance.Moments
public import Variance.Response

@[expose] public section

noncomputable section
namespace Variance.Phase

open Matrix Operator Channel Windows Response Frequency Expansion SpectralExpansion
open scoped Matrix.Norms.L2Operator
variable {A B I q l p : Type*} [Fintype A] [Fintype B] [Fintype I]
    [Fintype q] [Fintype l] [Fintype p]
    [DecidableEq A] [DecidableEq B] [DecidableEq q] [DecidableEq l] [DecidableEq p]
    {K : I → Matrix B A ℂ} {u : A → ℂ}
    {Q : q → Op A} {L : l → Op B} {P : p → Op B}
    {x : q → ℝ} {y : l → ℝ} {w : p → ℝ}
    {δ t S a z j k b' s' s b : ℝ}

lemma prod_small (ht : 0 ≤ t) (hs : 1 ≤ S) (h : |s| ≤ S^50) {r : ℝ} (hr : |r| ≤ S) :
    |t*s*r| ≤ t*S^51 := by
  have hp : 0 < S := by linarith
  rw [abs_mul,abs_mul,abs_of_nonneg ht,show t*S^51 = t*S^50*S by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h ht) hr (abs_nonneg _) (by positivity)

theorem one_step (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hQ : Resolution Q) (hL : Resolution L) (hP : Resolution P)
    (hm : Moments K u (multiplier Q (fun i => (x i : ℂ)))
      (multiplier L (fun i => (y i : ℂ))) (multiplier P (fun i => (w i : ℂ))) a z j)
    (hx : ∀ i, |x i| ≤ S) (hy : ∀ i, |y i| ≤ S) (hw : ∀ i, |w i| ≤ S)
    (ht : 0 ≤ t) (hS : 1 ≤ S) (hδ : t*S^51 ≤ 1)
    (hk : |k| ≤ S^2) (hb' : |b'| ≤ S^50) (hs' : |s'| ≤ S^50)
    (hs : |s| ≤ S^50) (hb : |b| ≤ S^50) :
    Second (t*S^51) 1562
      (physical K u Q L P x y w (t*k) (tone (t*b')) (tone (t*s')) (tone (t*s)) (tone (t*b)))
      0 (((t^2:ℝ):ℂ) * coefficient a z j k b' s' s b) := by
  have hsp : 0 < S := by linarith
  have hd : 0 ≤ t*S^51 := by positivity
  have hx' := unitary_expansion hQ x hd hδ (fun i => prod_small ht hS hb' (hx i))
  have hy' := unitary_expansion hL y hd hδ (fun i => prod_small ht hS hs' (hy i))
  have hk' := hk.trans (pow_le_pow_right₀ hS (by decide : 2 ≤ 50))
  have hu' := unitary_expansion hP w hd hδ (fun i => prod_small ht hS hk' (hw i))
  have hz' := unitary_expansion hL y hd hδ (fun i => prod_small ht hS hs (hy i))
  have hv' := unitary_expansion hQ x hd hδ (fun i => prod_small ht hS hb (hx i))
  have hr := Second.mul hd (by norm_num) (by norm_num) hy' hu'
  have ht' := Second.mul hd (by norm_num [combine]) (by norm_num) hr hz'
  have hp := Second.map (pull K) (pull_one K hK) (pull_norm hK) ht'
  have he := Second.mul hd (by norm_num) (by norm_num [combine]) hx' hp
  have h := Second.mul hd (by norm_num [combine]) (by norm_num) he hv'
  have he' := Second.map (expect u) (expect_one hu) (expect_norm hu) h
  rw [cancel hm t k b' s' s b, evaluate hm t k b' s' s b] at he'
  norm_num only [combine] at he'
  exact he'

end Variance.Phase
end
