module

public import Variance.Expansion
public import Variance.Operator
public import Variance.Frequency

@[expose] public section

noncomputable section
namespace Variance.SpectralExpansion

open Matrix Operator Channel Windows Frequency Expansion
open scoped Matrix.Norms.L2Operator
variable {A l : Type*} [Fintype A] [Fintype l] [DecidableEq A] [DecidableEq l]
    {δ C s : ℝ} {E : l → Op A}

lemma lift (hE : Resolution E) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    {x a b : l → ℂ} (h : ∀ i, Second δ C (x i) (a i) (b i)) :
    Second δ C (multiplier E x) (multiplier E a) (multiplier E b) := by
  constructor
  · exact multiplier_bound hE zero_le_one fun i => (h i).unit
  · exact multiplier_bound hE (by positivity) fun i => (h i).linear
  · exact multiplier_bound hE (by positivity) fun i => (h i).quadratic
  · rw [← hE.one,multiplier_sub]
    exact multiplier_bound hE (by positivity) fun i => (h i).first
  · rw [← hE.one,multiplier_sub,multiplier_sub]
    exact multiplier_bound hE (by positivity) fun i => (h i).second
  · rw [← hE.one,multiplier_sub,multiplier_sub,multiplier_sub]
    exact multiplier_bound hE (by positivity) fun i => (h i).third

def linear (s : ℝ) (T : Op A) := ((s:ℂ)*Complex.I) • T
def quadratic (s : ℝ) (T : Op A) := (-((s:ℂ)^2)/2) • (T*T)

theorem unitary_expansion (hE : Resolution E) (x : l → ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hs : ∀ i, |s*x i| ≤ δ) :
    let T := multiplier E (fun i => (x i : ℂ))
    Second δ 2 (multiplier E (fun i => tone s (x i))) (linear s T) (quadratic s T) := by
  dsimp only
  rw [linear,quadratic,hE.mul,multiplier_smul,multiplier_smul]
  apply lift hE hδ (by norm_num)
  intro i
  have he : ‖((s*x i:ℝ) : ℂ)*Complex.I‖ ≤ δ := by
    simpa [norm_mul] using hs i
  have hx := exp_small he hδ' (Complex.norm_exp_ofReal_mul_I _).le
  rw [show (s:ℂ)*Complex.I*x i = ((s*x i:ℝ):ℂ)*Complex.I by push_cast; ring,
    show (-((s:ℂ)^2)/2)*((x i:ℂ)*x i) = (((s*x i:ℝ) : ℂ)*Complex.I)^2/2 by
      rw [mul_pow,Complex.I_sq]
      push_cast
      ring]
  exact hx

end Variance.SpectralExpansion
end
