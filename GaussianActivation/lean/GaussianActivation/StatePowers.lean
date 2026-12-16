module

public import GaussianActivation.StateCharacteristics

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Matrix
variable {X Y : System}

def copies (X : System) (n : ℕ) : System where
  V := Fin n → X.V
  phase x y := ∏ i, X.phase (x i) (y i)
  diag x := by simp [X.diag]
  unit_phase x y := by rw [norm_prod]; simp [X.unit_phase]
  Axis := Fin n × X.Axis
  line j t := Pi.single j.1 (X.line j.2 t)

theorem copies_law (hx : Law X) (n : ℕ) : Law (copies X n) := by
  constructor
  · change Continuous (fun p : (Fin n → X.V) × (Fin n → X.V) => ∏ i, X.phase (p.1 i) (p.2 i))
    apply continuous_finsetProd
    intro i _
    exact hx.cont.comp (f := fun p : (Fin n → X.V) × (Fin n → X.V) => (p.1 i,p.2 i))
      (by fun_prop)
  · intro x y z
    change ∏ i, X.phase (x i + y i) (z i) = _
    simp only [hx.left,Finset.prod_mul_distrib]
    rfl
  · intro x y z
    change ∏ i, X.phase (x i) (y i + z i) = _
    simp only [hx.right,Finset.prod_mul_distrib]
    rfl
  intro x y
  change ∏ i, X.phase (y i) (x i) = conj (∏ i, X.phase (x i) (y i))
  rw [map_prod]
  exact Finset.prod_congr rfl (fun _ _ => hx.swap _ _)

def iid (X Y : System) (f : (X.prod Y).V → ℂ) (n : ℕ) :
    ((copies X n).prod (copies Y n)).V → ℂ :=
  fun p => ∏ i, f (p.1 i,p.2 i)

def iidJoint (X Y : System) (g : ((X.prod Y).prod Y.opp).V → ℂ) (n : ℕ) :
    (((copies X n).prod (copies Y n)).prod (copies Y n).opp).V → ℂ :=
  fun p => ∏ i, g ((p.1.1 i,p.1.2 i),p.2 i)

lemma psd_finite_prod {I L : Type} [Fintype L] (s : Finset I)
    (M : I → Mat L) (h : ∀ i, (M i).PosSemidef) :
    (Matrix.of fun x y => ∏ i ∈ s, M i x y).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psd_rank (fun _ : L => 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact psd_prod (h i) ih

/-- Tensor before either party reads its system. The registers are
regrouped by party, with no product assumption on subsequent operations. -/
theorem Extends.copies {f : (X.prod Y).V → ℂ} {g : ((X.prod Y).prod Y.opp).V → ℂ}
    (h : Extends X Y f g) (n : ℕ) :
    Extends (copies X n) (copies Y n) (iid X Y f n) (iidJoint X Y g n) := by
  refine ⟨⟨⟨fun _ _ => ?_,?_⟩,?_⟩,?_,?_⟩
  · exact continuous_finsetProd _ (fun i _ => (h.state.1.cont () ()).comp
      ((((continuous_apply i).comp continuous_fst.fst).prodMk
        ((continuous_apply i).comp continuous_fst.snd)).prodMk
          ((continuous_apply i).comp continuous_snd)))
  · intro L _ a z
    let w (i : Fin n) (l : L) : ((X.prod Y).prod Y.opp).V :=
      (((z l).1.1 i,(z l).1.2 i),(z l).2 i)
    let M (i : Fin n) := Matrix.of fun l m =>
      ((X.prod Y).prod Y.opp).phase (w i l) (w i m) * g (w i m - w i l)
    have hp (i) : (M i).PosSemidef := h.state.1.pos a (w i)
    convert psd_finite_prod Finset.univ M hp using 1
    ext l m
    simp only [M,of_apply,w,iidJoint,OneWay.copies,System.prod,System.opp,Finset.prod_mul_distrib]
    rfl
  · change ∏ _ : Fin n, g 0 = 1
    simp [h.state.2]
  · intro x y
    exact Finset.prod_congr rfl (fun _ _ => h.left _ _)
  · intro x y
    exact Finset.prod_congr rfl (fun _ _ => h.right _ _)

namespace PPTState

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (S : PPTState A B) {I J : Type} [Fintype I] [Fintype J] (e : I → A) (u : J → B)

/-- Block extension in either orientation, also for the empty block. -/
theorem block_extension (n : ℕ) :
    ∃ g, Extends (copies (modes e) n) (copies (modes u) n)
      (iid (modes e) (modes u) S.pair n) g := by
  obtain ⟨_,_,h⟩ := S.extension e u
  exact ⟨_,h.copies n⟩

theorem reverse_extension (n : ℕ) :
    ∃ g, Extends (copies (modes u) n) (copies (modes e) n)
      (iid (modes u) (modes e) (fun p => S.pair (p.2,p.1)) n) g :=
  S.swap.block_extension u e n

end PPTState

end GaussianActivation.OneWay
end
