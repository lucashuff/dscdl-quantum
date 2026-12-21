module

public import GaussianActivationFull.SpectralEnergy

@[expose] public section
noncomputable section

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {X : System} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (C : Chart X F) (ax : Axes C)

variable {Y : System} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℝ G] (D : Chart Y G)
    {N : Wire X Y} {L : Oscillator.Channel C.Space D.Space}

open scoped Matrix in
def device {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E] [Nonempty A]
    (P : E → Matrix B A ℂ) (hP : ∑ i, (P i)ᴴ * P i = 1) : Device where
  A := A
  B := B
  I := E
  K := P
  tp := hP

open scoped Matrix

include ax in
theorem spectral_gate {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] (hL : IsAction C D N L.T)
    (u : A → C.Space) (hu : Orthonormal ℂ u) (he : ∀ i, bounded C (u i))
    (R : Oscillator.Readout D.Space B) :
    ∃ (P : A × B → Matrix B A ℂ) (hP : ∑ i, (P i)ᴴ * P i = 1) (c : ℝ),
      Gate N (device P hP) c ∧ ∀ i j b e, choi P (i,b) (j,e) =
        R.D (L.T (Oscillator.pure (u i) (u j))) e b := by
  let σ := fun i j => Oscillator.pure (u i) (u j)
  have hs : PositiveBlock σ := ⟨Unit,fun i => incl () (u i),fun _ _ => rfl⟩
  have hd (i j : A) : C.symbol (σ i j) 0 = (1 : Mat A) i j := by
    rw [C.symbol_zero,pure_tr,Matrix.one_apply]
    exact orthonormal_iff_ite.mp hu i j
  obtain ⟨S,hS⟩ := decoder_of_readout D R
  obtain ⟨P,hP⟩ := realize (R.array_pos _ (L.cp σ hs))
  have ht : ∑ i, (P i)ᴴ * P i = 1 := by
    ext i j
    rw [← choi_tp,hP]
    change ∑ b, R.D (L.T (σ i j)) b b = _
    rw [R.tp,L.tp,← C.symbol_zero,hd]
  choose m hm using fun i j => cross_energy C ax (he i) (he j)
  let M : Mat A := Matrix.of m
  refine ⟨P,ht,allowance M,⟨C.symbols σ,M,S,C.normal hs,hd,hm,ceiling_allowance M,?_⟩,?_⟩
  · change S.output (N.run (C.symbols σ)) = choi P
    rw [hP]
    ext ⟨i,b⟩ ⟨j,e⟩
    change S.read (N.act (C.symbol (σ i j))) b e = R.D (L.T (σ i j)) e b
    rw [← hL]
    exact hS _ _ _
  intro i j b e
  rw [hP]
  rfl

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {E : Type} [Fintype E] [DecidableEq E]
    {a : HilbertBasis I ℂ H} {b : HilbertBasis J ℂ K}
    {p : I → ℝ} {q : J → ℝ} {ρ : Trace H}
    {u : Finset I} {s : Finset J}
    {L : Oscillator.Channel H K} {P : E → Matrix (Option s) u ℂ}

open scoped Matrix

def Records (L : Oscillator.Channel H K) (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ K)
    (P : E → Matrix (Option s) u ℂ) :=
  ∀ i j : u, ∀ y w, choi P (i,y) (j,w) =
    (scan b s).D (L.T (Oscillator.pure (a i) (a j))) w y

omit [DecidableEq E] [CompleteSpace H] [CompleteSpace K] in
lemma records_push [DecidableEq I] (h : Records L a b P) (p : I → ℝ) :
    Variance.Local.push P (Variance.Entropy.diag (fun i : u => p i)) =
      (scan b s).D (L.T (portion a p u)) := by
  ext x y
  rw [push_entry,portion,map_sum,map_sum,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,Matrix.smul_apply,smul_eq_mul,h]

omit [DecidableEq E] in
theorem receiver_estimate [DecidableEq I] [DecidableEq J] (h : Records L a b P)
    (ht : ∑ i, (P i)ᴴ * P i = 1)
    (hρ : State ρ) (ha : Diagonal ρ a p) (hb : Diagonal (L.T ρ) b q)
    (hd : (Variance.Entropy.diag (fun i : u => p i)).PosSemidef)
    {δ ε : ℝ} (hs : ∀ {M : Mat (Option s)} (hM : M.PosSemidef),
      Variance.Entropy.tr M < δ → Variance.Entropy.entropy hM.1 < ε)
    (hm : 1 - ∑ i ∈ u, p i < δ) :
    (∑ j ∈ s, negMulLog (q j)) - ε < Variance.Entropy.entropy (Variance.States.push_psd P hd).1 := by
  have hr : State (L.T ρ) := ⟨L.positive hρ.1,(L.tp _).trans hρ.2⟩
  refine (sub_le_sub (measured_bound b s (q := q) hr) (le_refl ε)).trans_lt
    (receiver_lower hs (Variance.States.push_psd P hd) ?_ (measured_mass b s hr hb) ?_)
  · rw [← scan_diag b s hr hb,records_push h,← map_sub,← map_sub]
    exact scan_positive _ _ (L.positive (portion_remainder hρ ha u))
  rw [push_mass ht,Finset.sum_coe_sort]
  exact hm

end GaussianActivation.Truncation

end
