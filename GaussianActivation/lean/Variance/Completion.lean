module

public import Variance.Padding
public import Variance.Overlap
public import Variance.Polar

@[expose] public section

noncomputable section
namespace Variance.Completion
open Matrix Channel Overlap Converse
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {D A B I J R : Type*} [Fintype D] [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype R] {K : I → Matrix B A ℂ}

/-- Turn a finite Kraus contraction into a trace-preserving list
by resetting the residual output to a fixed basis state. -/
theorem extend [DecidableEq A] [Nonempty B] (V : J → Matrix B A ℂ)
    (hv : (1 - ∑ j, (V j)ᴴ * V j).PosSemidef) :
    ∃ W : J ⊕ A → Matrix B A ℂ, (∑ k, (W k)ᴴ * W k = 1) ∧ ∀ j, W (.inl j) = V j := by
  classical
  obtain ⟨a⟩ := ‹Nonempty B›
  obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hv.nonneg
  rw [Matrix.star_eq_conjTranspose] at hT
  let L : A → Matrix B A ℂ := fun i => of fun b j => if b = a then T i j else 0
  have hL : ∑ i, (L i)ᴴ * L i = Tᴴ * T := by
    ext i j
    simp [L,Matrix.sum_apply,Matrix.mul_apply]
  refine ⟨Sum.elim V L,?_,fun j => rfl⟩
  rw [Fintype.sum_sum_type]
  change ∑ j, (V j)ᴴ * V j + ∑ i, (L i)ᴴ * L i = _
  rw [hL,← hT]
  abel

lemma pulled (K : I → Matrix B A ℂ) (T : Op B) (u : A → ℂ) :
    mean (pull K T) u = ∑ i, mean T (K i *ᵥ u) := by
  simp only [mean,pull_apply,Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec,star_mulVec]

lemma pure_entry (x y : D → ℂ) : mean (pure x) y = ‖star x ⬝ᵥ y‖^2 := by
  rw [mean,Converse.pure,Matrix.vecMulVec_mulVec,dotProduct_smul,op_smul_eq_mul,
    Matrix.star_dotProduct y x,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]

lemma branches (U : R → Matrix A D ℂ) (K : I → Matrix B A ℂ)
    (V : J → Matrix D B ℂ) (x : D → ℂ) :
    mean (pull U (pull K (pull V (pure x)))) x =
      ∑ a : R × I × J, ‖star x ⬝ᵥ ((V a.2.2 * K a.2.1 * U a.1) *ᵥ x)‖^2 := by
  simp only [pulled,pure_entry,Fintype.sum_prod_type,← Matrix.mulVec_mulVec]

variable [DecidableEq B] {d n : ℕ} {r ε : ℝ}

theorem sends_of_branches [Nonempty A] (hd : 1 ≤ d) (hr : r*n*Real.log 2 ≤ Real.log d)
    (X : Matrix A (Fin d) ℂ) (hX : (1 - Xᴴ * X).PosSemidef)
    (V : J → Matrix (Fin d) B ℂ) (hV : (1 - ∑ j, (V j)ᴴ * V j).PosSemidef)
    (g : J → I) (c : J → ℝ) (hc : ∑ j, c j ^ 2 ≤ 1)
    (he : ∀ u, star u ⬝ᵥ u = 1 → 1-ε ≤ mean (combine c V K g X) u ^ 2) :
    sends K n r ε := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨U,hU,hXU⟩ := extend (fun _ : Unit => X) (by simpa using hX)
  obtain ⟨W,hW,hVW⟩ := extend V hV
  let e := (Fintype.equivFin (Unit ⊕ Fin d)).symm
  let f := (Fintype.equivFin (J ⊕ B)).symm
  refine ⟨d,_,_,U ∘ e,W ∘ f,(e.sum_comp (fun k => (U k)ᴴ * U k)).trans hU,
    (f.sum_comp (fun k => (W k)ᴴ * W k)).trans hW,hd,hr,?_⟩
  intro x hx
  rw [Padding.change_labels e U,Padding.change_labels f W]
  change 1-ε ≤ mean _ _
  rw [branches]
  let a : J → (Unit ⊕ Fin d) × I × (J ⊕ B) := fun j => (.inl (),g j,.inl j)
  have ha : Function.Injective a := fun _ _ h =>
    Sum.inl.inj (congrArg (fun z => z.2.2) h)
  refine (he x hx).trans ((weighted hc (fun j => V j * K (g j) * X) x).trans ?_)
  simpa only [a,hXU,hVW] using subset_sum ha
    (fun z => ‖star x ⬝ᵥ ((W z.2.2 * K z.2.1 * U z.1) *ᵥ x)‖^2) (fun _ => sq_nonneg _)

end Variance.Completion
end
