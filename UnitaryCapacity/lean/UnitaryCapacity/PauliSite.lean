module

public import UnitaryCapacity.Site
public import UnitaryCapacity.PauliGram
public import UnitaryCapacity.PauliStep

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! At a Pauli site, every finite comparison hypothesis follows
from the probability bounds and the signed path positivity statement
that is proved by the exact certificate. -/
namespace UnitaryCapacity.PauliSite
open Operators Channel Distance Site PauliData Pauli UnitaryCapacity.Path
open PauliChannel PauliReference Physical FourierBlocks
open scoped ComplexOrder

theorem total (b : ℝ) :
    ∑ y,avg P (response b y)=(Fintype.card Mask:ℂ) • (1 : One) := by
  have hz (i : Label) : axis i=0 ↔ i=0 := by fin_cases i <;> decide
  unfold avg response
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,← Complex.ofReal_sum,← Finset.mul_sum,
    Walsh.half_sum,hz,mul_ite,mul_zero,apply_ite Complex.ofReal,Complex.ofReal_zero,
    ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [show Fintype.card Mask=8 from rfl]
  norm_num [Bloch.identity]

theorem recover {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ Corners.pMax) :
    Function.Surjective (dualL (L p)) := by
  intro X
  have h := Frames.reconstruct P R (by decide) orthogonal X
  refine ⟨∑ i,((P i * X).trace/(eta p i:ℂ)/2) • P i,?_⟩
  rw [map_sum]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,dual_pauli hp,smul_smul,R,smul_smul]
  congr 1
  have he : (eta p i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (eta_pos hp hm hb i).ne'
  field_simp

theorem supply (hTheta : ∀ l b,edge (initial l) ≤ b →
    b ≤ edge (terminal l) → ∀ y z,(Pauli.theta (G l b) y z).PosSemidef)
    {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ Corners.pMax) :
    Nonempty (Witness (K p) (hashing p)) := by
  have hL : recv (rotate 1 (K p))=recv (L p) := by
    have hrot : rotate 1 (K p)=K p := by funext i; simp [Distance.rotate]
    rw [hrot,same_output]
  have h := PauliGram.majorant hp hm hb
  have hi : G 0 (edge 0)=PauliStep.scale 0 := PauliStep.initial_G 0
  rw [hi] at h
  exact ⟨{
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
    surjective := recover hp hm hb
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
    start_total := total _
    finish_total := total _
    transition := fun _ _ _ hc hz _ hh => PauliStep.comparison hTheta hc hz hh
  }⟩

end UnitaryCapacity.PauliSite

