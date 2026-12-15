module

public import UnitaryCapacity.PauliSymmetry
public import UnitaryCapacity.PauliLower

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The same lower bound for all Pauli centers. The first result is
parametric in the path certificate. The last discharges it. -/
namespace UnitaryCapacity.PauliPadding
open Operators Channel Distance Site PauliData Pauli UnitaryCapacity.Path
open PauliChannel PauliReference Physical FourierBlocks
open scoped ComplexOrder

theorem supply (hTheta : ∀ l b,edge (initial l) ≤ b →
    b ≤ edge (terminal l) → ∀ y z,(Pauli.theta (G l b) y z).PosSemidef)
    {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ Corners.pMax) :
    ∃ W : Witness (K p) (hashing p), ∀ y,(W.V y-((1/6000:ℝ):ℂ) • (1 : One)).PosDef := by
  have hL : recv (rotate 1 (K p))=recv (L p) := by
    have hrot : rotate 1 (K p)=K p := by funext i; simp [Distance.rotate]
    rw [hrot,same_output]
  have h := PauliGram.majorant hp hm hb
  have hi : G 0 (edge 0)=PauliStep.scale 0 := PauliStep.initial_G 0
  rw [hi] at h
  refine ⟨{
    U := 1
    F := Support p
    L := L p
    θ := R 0
    r := r p
    I := Label
    Y := Mask
    D := P
    R := R
    V := V p
    G := PauliStep.first
    a := PauliStep.start
    q := PauliStep.finish
    tpK := preserves hp hm
    left := by simp
    right := by simp
    aligned := hL
    tp := reduced_tp hp hm
    faithful := faithful
    normalized := tr_ref
    receiver := by rw [fixed_ref hp hm]; exact faithful
    weights := r_pos p
    diagonal := spectrum hp
    stationarity := stationary hp hm
    at_ref := value hp hm
    surjective := PauliSite.recover hp hm hb
    dimension := by decide
    dual := orthogonal
    selfD := hermitian
    selfR := fixed
    definite := effect hp hm hb
    total := PauliReference.total p
    uniform := by rw [fixed_ref hp hm];exact uniform p
    majorant := h
    two_copy := PauliStep.first_pair hTheta
    start := PauliStep.start_pd
    finish := PauliStep.finish_pd
    start_total := PauliSite.total _
    finish_total := PauliSite.total _
    transition := fun _ _ _ hc hz _ hh => PauliStep.comparison hTheta hc hz hh
  },?_⟩
  exact PauliLower.floor hp hm hb

theorem transport {A E F : Type} [Fintype A] [DecidableEq A] [Fintype E] [Fintype F] {K : E → Matrix A A ℂ} {L : F → Matrix A A ℂ} {U : Matrix A A ℂ}
    {h : ℝ} (hk : ∑ i,(K i)ᴴ*K i=1) (hu : Uᴴ*U=1) (hv : U*Uᴴ=1)
    (he : recv (rotate U K)=recv L) (w : ∃ W : Witness L h,∀ y,(W.V y-((1/6000:ℝ):ℂ) • (1 : Matrix A A ℂ)).PosDef) :
    ∃ W : Witness K h,∀ y,(W.V y-((1/6000:ℝ):ℂ) • (1 : Matrix A A ℂ)).PosDef := by
  obtain ⟨W,hW⟩ := w
  have h₁ : (U*W.U)ᴴ*(U*W.U)=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,
      Matrix.mul_one,W.left]
  have h₂ : (U*W.U)*(U*W.U)ᴴ=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,W.right,Matrix.mul_one,hv]
  exact ⟨{ W with
    U := U*W.U
    tpK := hk
    left := h₁
    right := h₂
    aligned := (OutputUnitary.compose he W.U).trans W.aligned },hW⟩

theorem witness {p : Weights} {c : Label} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ c → p i ≤ 1/600) :
    ∃ W : Witness (K p) (hashing p),∀ y,(W.V y-((1/6000:ℝ):ℂ) • (1 : One)).PosDef := by
  obtain ⟨hp',hm',hb',he⟩ := PauliCorrection.data hp hm hb
  rw [← he]
  exact transport (preserves hp hm) (PauliDistance.unit c).1
    (PauliDistance.unit c).2 (PauliCorrection.aligned hp c)
    (supply (fun l _ hl hr => Pauli.theta_psd l hl hr) hp' hm' hb')

end UnitaryCapacity.PauliPadding
