module

public import Variance.Endpoint
public import Variance.Phase

@[expose] public section

noncomputable section
namespace Variance.Block

open Channel Matrix Windows Operator Tensor Phase Coefficients Parameters Scales
open scoped Matrix.Norms.L2Operator
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq I]
    {K : I → Matrix B A ℂ} {u : A → ℂ} {Q : Op A} {L P : Op B}
    {M η a b z j r d v : ℝ}

/-- A word is a real scalar function of the normalized collective
input observable evaluated on the product input. -/
def word (m : ℕ) (hQ : Q.IsHermitian) (u : A → ℂ) (H : ℝ → ℝ) :=
  encode (family (Fin m) (proj hQ)) (spectrumSum (step m) hQ.eigenvalues) H (seed (Fin m) u)

lemma orthogonal (hQ : Q.IsHermitian) (u : A → ℂ) (m : ℕ) (M a : ℝ) :
    star (word m hQ u (Words.plus M a)) ⬝ᵥ word m hQ u (Words.minus M a) = 0 :=
  separate (Tensor.resolution (Windows.resolution hQ)) _ _ _ (Words.zero_product M a) _

omit [DecidableEq I] in
lemma frequencies (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hQ : Q.IsHermitian) (hL : L.IsHermitian) (hP : P.IsHermitian)
    (nQ : ‖Q‖ ≤ M) (nL : ‖L‖ ≤ M) (nP : ‖P‖ ≤ M)
    (hm : Moments K u Q L P b z j) (hz : 0 ≤ z) (h : 10000 ≤ M)
    (k : ℝ) (hk : |k| ≤ (size M)^2) :
    let m := copies M
    SpectralBound.tracks (size M) b z j k
      (Response.physical (family (Fin m) K) (seed (Fin m) u)
        (family (Fin m) (proj hQ)) (family (Fin m) (proj hL)) (family (Fin m) (proj hP))
        (spectrumSum (step m) hQ.eigenvalues) (spectrumSum (step m) hL.eigenvalues)
        (spectrumSum (step m) hP.eigenvalues) k) := by
  have hs : M ≤ size M := by nlinarith [SpectralBound.size_M h]
  apply tensor_estimate hK hu (Windows.resolution hQ) (Windows.resolution hL)
    (Windows.resolution hP) _ (fun i => (eigenvalue_le hQ i).trans (nQ.trans hs))
    (fun i => (eigenvalue_le hL i).trans (nL.trans hs))
    (fun i => (eigenvalue_le hP i).trans (nP.trans hs)) hz
    (Budget.size_large h) (copies_lower M) hk
  rwa [Windows.expansion, Windows.expansion, Windows.expansion]

/-- Coherent information on a specified finite tensor power.
The means, ordered moments and numerical budgets all belong to a
single slot. No assumption about coding or any larger power occurs. -/
theorem finite_information
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hu : star u ⬝ᵥ u = 1)
    (hQ : Q.IsHermitian) (hL : L.IsHermitian) (hP : P.IsHermitian)
    (nQ : ‖Q‖ ≤ M) (nL : ‖L‖ ≤ M) (nP : ‖P‖ ≤ M)
    (hm : Moments K u Q L P b z j)
    (h : Bounds M η a (η+b^2) z j r d v) :
    let m := copies M
    let X := output (family (Fin m) K) (word m hQ u (Words.plus M a))
    let Y := output (family (Fin m) K) (word m hQ u (Words.minus M a))
    ∃ hp : 0 < Entropy.weight X Y, 1/size M < Entropy.coherent X Y hp := by
  exact Endpoint.spectral_gap (Tensor.trace_preserving hK) (seed_one hu)
    (Tensor.resolution (Windows.resolution hQ))
    (Tensor.resolution (Windows.resolution hL))
    (Tensor.resolution (Windows.resolution hP)) h
    (frequencies hK hu hQ hL hP nQ nL nP hm h.momentum h.big)

end Variance.Block
end
