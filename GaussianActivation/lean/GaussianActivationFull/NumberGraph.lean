module

public import GaussianActivationFull.OccupationNumbers

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Occupations
open Boson.PositiveKernel GaussianActivation.Oscillator.Fock Williamson
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)

variable {b : HilbertBasis I ℂ C.Space} {r : I → ℕ}
    (hb : ∀ k j, C.level j (b k) = if r k = j then b k else 0)

include hb

lemma select_level (v : C.Space) (k : I) (j : ℕ) :
    ⟪b k,C.level j v⟫_ℂ = if r k = j then ⟪b k,v⟫_ℂ else 0 := by
  have hh : ⟪C.level j (b k),v⟫_ℂ = ⟪b k,C.level j v⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) (C.level j (b k)) v,C.level_pair,C.level_pair,inner_conj_symm]
  rw [← hh,hb]
  split <;> simp

theorem diagonal_observable (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ρ : Trace C.Space) (hρ : Positive ρ) (z : ℝ) :
    HasSum (fun j => w j * C.weightAt ρ j) z ↔
      HasSum (fun k => w (r k) * (⟪b k,operator ρ (b k)⟫_ℂ).re) z := by
  let p k := (⟪b k,operator ρ (b k)⟫_ℂ).re
  have hp (k) : 0 ≤ p k := (((positive_operator _).mp hρ).inner_nonneg_right (b k)).1
  let g (j : ℕ) k := if r k = j then w (r k) * p k else 0
  have hn (j k) : 0 ≤ g j k := by
    unfold g
    split
    · exact mul_nonneg (hw _) (hp _)
    exact le_rfl
  have he (j) : HasSum (g j) (w j * C.weightAt ρ j) := by
    convert (Complex.hasSum_re (basis_trace b ρ (C.level j))).mul_left (w j) using 1
    funext k
    rw [select_level C hb]
    unfold g p
    by_cases h : r k = j <;> simp [h]
    rfl
  have hs (k : I) : HasSum (fun j => g j k) (w (r k) * p k) := hasSum_ite_eq' _ _
  rw [nonnegative_fubini g _ _ hn he]
  constructor
  · rintro ⟨a,ha,ht⟩
    exact (funext fun i => (ha i).unique (hs i)) ▸ ht
  exact fun h => ⟨_,hs,h⟩

/-- Spectral expectation equals the sum of the occupation counts
in each mode, averaged in the diagonal of the actual density. -/
theorem total_count (ρ : Trace C.Space) (hρ : Positive ρ) (z : ℝ) :
    C.Mean ρ z ↔ HasSum (fun k => (r k:ℝ) * (⟪b k,operator ρ (b k)⟫_ℂ).re) z :=
  diagonal_observable C hb (fun j => j) (fun _ => Nat.cast_nonneg _) ρ hρ z

end Occupations

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Occupations
open Boson.PositiveKernel GaussianActivation.Oscillator.Fock Williamson
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)

lemma diagonal_applies (a : ℕ → ℝ) (v w : C.Space) :
    Applies a (C.fock v) (C.fock w) ↔
      ∀ j, C.level j w = (a j : ℂ) • C.level j v := by
  constructor
  · intro h j
    apply C.fock.injective
    rw [map_smul]
    apply lp.ext
    funext k
    change C.fock (C.level j w) k = (a j:ℂ) • C.fock (C.level j v) k
    rw [C.level_eval,C.level_eval]
    split
    · subst k; exact h j
    simp
  intro h j
  have he := congrArg (fun x => C.fock x j) (h j)
  simpa only [map_smul,lp.coeFn_smul,Pi.smul_apply,C.level_eval,ite_true] using he

theorem occupation_calculus {b : HilbertBasis I ℂ C.Space} {r : I → ℕ}
    (hb : ∀ k j, C.level j (b k) = if r k = j then b k else 0)
    (a : ℕ → ℝ) (v w : C.Space) :
    Applies a (C.fock v) (C.fock w) ↔
      ∀ k, ⟪b k,w⟫_ℂ = (a (r k):ℂ) * ⟪b k,v⟫_ℂ := by
  rw [diagonal_applies]
  constructor
  · intro h k
    have ht := congrArg (inner ℂ (b k)) (h (r k))
    simpa only [inner_smul_right,select_level C hb,ite_true] using ht
  intro h j
  apply Operation.basis_eq b
  intro k
  rw [inner_smul_right,select_level C hb,select_level C hb,h]
  by_cases hk : r k = j <;> simp [hk]

end Occupations

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Occupations
open Boson.PositiveKernel GaussianActivation.Oscillator.Fock Williamson
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)

/-- The number operator and the energy test in the conventional
multi-index coordinates, also for a zero-mode space. -/
theorem photon_number (a : Axes C) :
    let n := Fintype.card a.modes
    let e := a.basis.reindex (Fintype.equivFin _)
    ∃ b : HilbertBasis (Fin n → ℕ) ℂ C.Space,
      (∀ k x, ⟪b k,C.ket (C.test x)⟫_ℂ = gaussian x * ∏ i, mono (e.repr x i) (k i)) ∧
      (∀ v w, numberGraph (C.fock v) (C.fock w) ↔
        ∀ k, ⟪b k,w⟫_ℂ = ((∑ i, k i : ℕ):ℂ) * ⟪b k,v⟫_ℂ) ∧
      ∀ ρ : Trace C.Space, Positive ρ → ∀ z : ℂ,
        HasEnergy X (C.symbol ρ) z ↔
          HasSum (fun k => ((∑ i, k i : ℕ):ℝ) * (⟪b k,operator ρ (b k)⟫_ℂ).re) z.re ∧ z.im = 0 := by
  obtain ⟨b,hb,ht⟩ := occupation_basis C (a.basis.reindex (Fintype.equivFin _))
  refine ⟨b,hb,fun v w => ?_,fun ρ hp z => ?_⟩
  · simpa only [numberGraph,Complex.ofReal_natCast] using
      (occupation_calculus C (r := fun k : Fin (Fintype.card a.modes) → ℕ => ∑ i, k i) ht (fun j => j) v w)
  rw [C.photon_criterion a hp,total_count C (r := fun k : Fin (Fintype.card a.modes) → ℕ => ∑ i, k i) ht ρ hp]

end Occupations

end GaussianActivation.Oscillator

end
