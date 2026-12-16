module

public import GaussianActivation.ReadChannels

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder
variable {X Y Z : System} {B L : Type} [Fintype B]

/-- An unnormalized binary subchannel of the physical process. The
complementary outcome must also be completely positive. -/
def Split (N : Wire X Y) (U : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)) : Prop :=
  ∀ {L : Type} (f : Family X L), Normal X f →
    Normal Y (fun i j => U (f i j)) ∧
    Normal Y (fun i j => N.act (f i j) - U (f i j))

def observe (J : Wire X (Y.prod Z)) (R : Decoder Z B) (b : B) :
    (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ) where
  toFun f y := R.read (fun z => J.act f (y,z)) b b
  map_add' f g := by
    ext y
    have he : (fun z => J.act (f+g) (y,z)) =
        (fun z => J.act f (y,z)) + (fun z => J.act g (y,z)) := by
      ext z
      simp [Wire.act,mul_add]
    rw [he,map_add]
    rfl
  map_smul' c f := by
    ext y
    have he : (fun z => J.act (c • f) (y,z)) = c • (fun z => J.act f (y,z)) := by
      ext z
      simp [Wire.act,mul_left_comm]
    rw [he,map_smul]
    rfl

theorem observe_normal {J : Wire X (Y.prod Z)} (hj : J.Valid)
    (R : Decoder Z B) (b : B) {f : Family X L} (hf : Normal X f) :
    Normal Y (fun i j => observe J R b (f i j)) :=
  (R.cp _ (hj.apply hf)).restrict (fun i : L => (i,b))

theorem observe_split {N : Wire X Y} {J : Wire X (Y.prod Z)} (hj : J.Valid)
    (hl : ∀ y : Y.V, J.gain (y,0) = N.gain y ∧ J.amp (y,0) = N.amp y)
    (R : Decoder Z B) (b : B) : Split N (observe J R b) := by
  classical
  intro L f hf
  refine ⟨observe_normal hj R b hf,?_⟩
  let W := {i : B // i ≠ b}
  have hsum (i j : L) (y : Y.V) :
      N.act (f i j) y - observe J R b (f i j) y =
        ∑ c : W, observe J R c.val (f i j) y := by
    apply sub_eq_iff_eq_add.mpr
    have ht : ∑ c, observe J R c (f i j) y = N.act (f i j) y := by
      refine (R.tp (fun z => J.act (f i j) (y,z))).trans ?_
      exact congrArg₂ (fun c z => c * f i j z) (hl y).2 (hl y).1
    rw [← ht]
    refine (Fintype.sum_subtype_add_sum_subtype (fun c : B => c ≠ b)
      (fun c => observe J R c (f i j) y)).symm.trans (congrArg (_ + ·) ?_)
    rw [Finset.sum_eq_single (⟨b,not_not.mpr rfl⟩ : {c : B // ¬c ≠ b})]
    · intro c _ hc
      exact (hc (Subtype.ext (not_not.mp c.property))).elim
    · simp
  convert Normal.sum (fun c : W => observe_normal hj R c.val hf) using 1
  funext i j y
  exact hsum i j y

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder
variable {X Y : System} {B : Type} [Fintype B] {N : Wire X Y} {t : Bool}

theorem Twin.simulate (h : Twin N t) (R : Decoder Y B) (b : B) :
    ∃ U, Split N U ∧ ∀ f, U f 0 = R.read (N.act f) b b := by
  obtain ⟨J,hj,hl,hr⟩ := h
  refine ⟨_,observe_split hj hl (R.twist t) b,?_⟩
  intro f
  have h1 : (fun y : Y.V => J.act f (0,y)) = (fun y => N.act f (orient Y t y)) :=
    funext fun y => congrArg₂ (fun c z => c * f z) (hr y).2 (hr y).1
  refine (congrArg (fun g => (R.twist t).read g b b) h1).trans ?_
  have h2 := R.twisted t (fun _ _ : Unit => N.act f) () () b b
  rw [partner,ite_self] at h2
  exact h2

/-- Variational trace-distance secrecy against all physical binary
environment tests. Eve may choose a different test for every message. -/
def Secret (N : Wire X Y) {d : ℕ} (f : Fin d → X.V → ℂ) (ε : ℝ) : Prop :=
  ∀ U : Fin d → ((X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)), (∀ i, Split N (U i)) →
    ∑ i, ∑ j, ((U i (f i) 0).re - (U i (f j) 0).re) ≤ (d:ℝ)^2 * ε

def Correct (N : Wire X Y) {d : ℕ} (f : Fin d → X.V → ℂ)
    (R : Decoder Y (Fin d)) (ε : ℝ) : Prop :=
  (d:ℝ) * (1-ε) ≤ ∑ i, (R.read (N.act (f i)) i i).re

theorem Twin.privacy_bound (h : Twin N t) (hv : N.Valid)
    {d : ℕ} (f : Fin d → X.V → ℂ) (R : Decoder Y (Fin d))
    {ε : ℝ} (ht : ∀ i, f i 0 = 1) (hc : Correct N f R ε) (hs : Secret N f ε) :
    (d:ℝ) * (1-ε) ≤ 1 + d*ε ∨ d = 0 := by
  choose U hu he using h.simulate R
  have htest := hs U hu
  have hnorm (j : Fin d) : ∑ i, (R.read (N.act (f j)) i i).re = 1 := by
    rw [← Complex.re_sum,R.tp,hv.unital,ht,Complex.one_re]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at htest
  rw [Finset.sum_comm (f := fun i j => (R.read (N.act (f j)) i i).re)] at htest
  simp only [hnorm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at htest
  by_cases hd : d = 0
  · exact Or.inr hd
  left
  unfold Correct at hc
  apply hc.trans
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  linarith

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix Variance Variance.Channel
open scoped MatrixOrder ComplexOrder

variable {X Y : System} {D : Type} [Fintype D] [DecidableEq D]

def fidelity (M : Mat (D × D)) : ℝ :=
  (∑ i, ∑ j, (M (j,j) (i,i)).re) / (Fintype.card D : ℝ)^2

lemma fidelity_choi {I : Type} [Fintype I] (K : I → Mat D) :
    fidelity (choi K) = Fe (pull K) := by
  rw [← Private.map_choi]
  rfl

theorem implies_ppt {A : Device} (h : A.Extend true) : A.PPT := by
  obtain ⟨J,hp,_,hr⟩ := h
  unfold Device.PPT
  convert (Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    (hp.submatrix (fun x : A.A × A.B => (x.1,i,x.2))).nonneg)).posSemidef using 1
  ext x y
  simp only [of_apply,Matrix.sum_apply,Matrix.submatrix_apply,hr]
  rfl

theorem Twin.fidelity_bound {N : Wire X Y} {t : Bool} (h : Twin N t) (hv : N.Valid)
    {f : Family X D} (hf : Normal X f) (hu : ∀ i j, f i j 0 = (1 : Mat D) i j)
    (R : Decoder Y D) (hd : 2 ≤ Fintype.card D) :
    fidelity (R.output (N.run f)) ≤ 7/8 := by
  classical
  have : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨K,hk⟩ := realize (R.pos (hv.apply hf))
  have htp : ∑ i, (K i)ᴴ * K i = 1 := by
    ext i j
    rw [← choi_tp,hk,R.trace]
    exact (hv.unital (f i j)).trans (hu i j)
  let A : Device := { A := D, B := D, I := D × D, K := K, tp := htp }
  have hj : A.Extend t := by
    change Compatible (choi K) t
    rw [hk]
    exact h.compatible hf R
  have hh : Holds (pull K) := by
    cases t with
    | false => exact hj.holds
    | true => exact (implies_ppt hj).holds
  rw [← hk,fidelity_choi]
  exact GaussianActivation.fidelity_bound _ (pull_one _ htp) (fun _ => pull_positive _) hh hd

end GaussianActivation.Boson
end
