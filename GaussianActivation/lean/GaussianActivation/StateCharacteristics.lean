module

public import GaussianActivation.StateExtension

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Matrix

/-- Scalar (possibly subnormalized) characteristic functions. -/
def PositiveState (X : System) (f : X.V → ℂ) : Prop :=
  Normal X (fun _ _ : Unit => f)

def State (X : System) (f : X.V → ℂ) : Prop :=
  PositiveState X f ∧ f 0 = 1

/-- The sign on the last variable implements the transpose in the
opposite Weyl convention. Both marginal identities keep the sender. -/
structure Extends (X Y : System) (f : (X.prod Y).V → ℂ)
    (g : ((X.prod Y).prod Y.opp).V → ℂ) : Prop where
  state : State ((X.prod Y).prod Y.opp) g
  left : ∀ x y, g ((x,y),0) = f (x,y)
  right : ∀ x y, g ((x,0),y) = f (x,-y)

theorem Extends.marginal {X Y : System} {f : (X.prod Y).V → ℂ}
    {g : ((X.prod Y).prod Y.opp).V → ℂ} (h : Extends X Y f g) :
    State (X.prod Y) f := by
  have he (x : (X.prod Y).V) : g (x,0) = f x := h.left _ _
  refine ⟨⟨fun _ _ => ?_,?_⟩,(he 0).symm.trans h.state.2⟩
  · rw [← funext he]
    exact (h.state.1.cont () ()).comp (continuous_id.prodMk continuous_const)
  intro I _ a x
  convert h.state.1.pos a (fun i => (x i,0)) using 1
  ext i j
  change _ = (X.prod Y).phase (x i) (x j) * Y.opp.phase 0 0 *
    g (x j-x i,(0:Y.opp.V)-0)
  rw [Y.opp.diag,mul_one,sub_self,he]
  rfl

/-- Normalization and positivity of the second marginal in the
opposite representation, without invoking a partial-transpose map
on arbitrary trace-class inputs. -/
theorem Extends.transposed {X Y : System} {f : (X.prod Y).V → ℂ}
    {g : ((X.prod Y).prod Y.opp).V → ℂ} (h : Extends X Y f g) :
    State (X.prod Y.opp) (fun z => f (z.1,-z.2)) := by
  let b : (X.prod Y.opp).V → ((X.prod Y).prod Y.opp).V := fun z => ((z.1,0),z.2)
  have he (x : (X.prod Y.opp).V) : g (b x) = f (x.1,-x.2) := h.right _ _
  refine ⟨⟨fun _ _ => ?_,?_⟩,(he 0).symm.trans h.state.2⟩
  · rw [← funext he]
    exact (h.state.1.cont () ()).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  intro I _ a x
  convert h.state.1.pos a (b ∘ x) using 1
  ext i j
  change X.phase (x i).1 (x j).1 * Y.opp.phase (x i).2 (x j).2 *
    f ((x j-x i).1,-(x j-x i).2) =
    (X.phase (x i).1 (x j).1 * Y.phase 0 0) * Y.opp.phase (x i).2 (x j).2 *
    g (((x j).1-(x i).1,(0:Y.V)-0),(x j).2-(x i).2)
  rw [Y.diag,mul_one,sub_self]
  exact congrArg (_ * ·) (he (x j-x i)).symm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def characteristic (F : Form V) (d : V →ₗ[ℝ] ℝ) (x : V) :=
  Complex.exp (-F x x / 2 + (d x : ℂ) * Complex.I)

theorem gaussian_state [FiniteDimensional ℝ V] (X : System) (g : X.V → V)
    (F : Form V) (d : V →ₗ[ℝ] ℝ) (hc : Continuous g)
    (hd : ∀ x y, g (x-y) = g x - g y)
    (hp : ∀ x y, X.phase x y = Complex.exp (skew F (g x) (g y)))
    (hf : F.Positive) : State X (fun x => characteristic F d (g x)) := by
  have h0 : g 0 = 0 := by simpa using hd 0 0
  refine ⟨⟨fun _ _ => ?_,?_⟩,by simp [h0,characteristic]⟩
  · exact Complex.continuous_exp.comp
      ((((form_ct F).comp (hc.prodMk hc)).neg.div_const 2).add
        ((Complex.continuous_ofReal.comp (d.continuous_of_finiteDimensional.comp hc)).mul
          (continuous_const (y := Complex.I))))
  intro I _ a x
  convert psd_weight (hf.corr_gram (g ∘ x))
    (fun i => Complex.exp ((d (g (x i)) : ℂ) * Complex.I)) using 1
  ext i j
  simp only [of_apply,hp,characteristic,hd,map_sub,Complex.ofReal_sub,Function.comp_apply,
    Form.corr,Form.delta_phase,skew_im,Complex.star_def,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  congr 1
  ring

namespace PPTState

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

variable (S : PPTState A B)

def pair (x : A × B) := characteristic S.H S.d x

lemma swap_pair (x : B × A) : S.swap.pair x = S.pair (x.2,x.1) := rfl

def triple (W : Cross B) (x : (A × B) × B) :=
  characteristic (S.joint W) (S.d.comp fold) (x.1.1,x.1.2,-x.2)

lemma triple_left (W : Cross B) (a : A) (x : B) :
    S.triple W ((a,x),0) = S.pair (a,x) := by
  simp [triple,pair,characteristic,joint_left,fold]

lemma triple_right (W : Cross B) (a : A) (y : B) :
    S.triple W ((a,0),y) = S.pair (a,-y) := by
  simp [triple,pair,characteristic,joint_right,fold]

variable {I J : Type} [Fintype I] [Fintype J] (e : I → A) (u : J → B)

lemma triple_phase (W : Cross B) (x y : (A × B) × B) :
    (((modes e).prod (modes u)).prod (modes u).opp).phase x y =
      Complex.exp (skew (S.joint W) (x.1.1,x.1.2,-x.2) (y.1.1,y.1.2,-y.2)) := by
  change (Complex.exp (skew (Form.vacuum A) x.1.1 y.1.1) *
    Complex.exp (skew (Form.vacuum B) x.1.2 y.1.2)) *
    Complex.exp (skew (Form.vacuum B) y.2 x.2) = _
  rw [← Complex.exp_add,← Complex.exp_add]
  simp only [skew_im,joint_im,inner_neg_left,inner_neg_right,neg_neg,Complex.ofReal_add,add_mul]
  rfl

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

/-- Gaussian extension with both exact marginals on all tests, including
independent first moments and any singularities of the covariance tests. -/
theorem extension :
    ∃ W, (S.joint W).Positive ∧ Extends (modes e) (modes u) S.pair (S.triple W) := by
  obtain ⟨W,h⟩ := S.joint_positive
  refine ⟨W,h,?_,S.triple_left W,S.triple_right W⟩
  refine gaussian_state (V := A × B × B) (((modes e).prod (modes u)).prod (modes u).opp)
    (fun x => (x.1.1,x.1.2,-x.2)) (S.joint W) (S.d.comp fold)
    ?_ ?_ (S.triple_phase e u W) h
  · change Continuous (fun x : (A × B) × B => (x.1.1,x.1.2,-x.2))
    exact continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd.neg)
  intro x y
  exact Prod.ext rfl (Prod.ext rfl ((neg_sub _ _).trans (neg_sub_neg _ _).symm))

theorem state : State ((modes e).prod (modes u)) S.pair := by
  obtain ⟨_,_,h⟩ := S.extension e u
  exact h.marginal

end PPTState

end GaussianActivation.OneWay
end
