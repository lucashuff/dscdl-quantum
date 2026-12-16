module

public import GaussianActivation.Operational

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {A V : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {I : Type} [Fintype I]

def skew (F : Form V) (x y : V) : ℂ := (F x y - F y x)/2

/-- Standard complex phase coordinates q+i p, one complex basis
vector for each position axis and its multiple by i for momentum. -/
def modes (e : I → A) : System where
  V := A
  phase x y := Complex.exp (skew (Form.vacuum A) x y)
  diag x := by simp [skew]
  unit_phase x y := by
    have hh : skew (Form.vacuum A) x y = ((Form.vacuum A) x y).im * Complex.I := by
      rw [skew,← (Form.vacuum A).herm x y]
      apply Complex.ext <;> simp
    simp [hh,Complex.norm_exp]
  Axis := I ⊕ I
  line := Sum.elim (fun i t => t • e i) (fun i t => t • (Complex.I • e i))

lemma skew_im (F : Form V) (x y : V) : skew F x y = (F x y).im * Complex.I := by
  rw [skew,← F.herm x y]
  apply Complex.ext <;> simp

lemma form_ct [FiniteDimensional ℝ V] (F : Form V) :
    Continuous (fun u : V × V => F u.1 u.2) := by
  let T : V →ₗ[ℝ] (V →L[ℝ] ℂ) := {
    toFun x := (F.formLin x).toContinuousLinearMap
    map_add' x y := by
      ext z
      exact F.add x y z
    map_smul' r x := by
      ext y
      exact F.smul r x y }
  exact ((T.continuous_of_finiteDimensional).comp continuous_fst).clm_apply continuous_snd

variable (e : I → A) (Y : System) (g : Y.V → V) (M : V →ₗ[ℝ] A)
  (C : Form V) (d : V →ₗ[ℝ] ℝ)

def make : Wire (modes e) Y where
  gain x := M (g x)
  amp x := Complex.exp ((((Form.vacuum A) (M (g x)) (M (g x))) - C (g x) (g x))/2 +
    (d (g x) : ℂ) * Complex.I)

lemma factor_identity (x y : V) :
    skew C x y + (((Form.vacuum A) (M (y-x)) (M (y-x)) - C (y-x) (y-x))/2 +
      (d (y-x) : ℂ)*Complex.I) =
      (-(d x : ℂ)*Complex.I + (d y : ℂ)*Complex.I +
      (C.minus ((Form.vacuum A).pull M)).delta x y) + skew (Form.vacuum A) (M x) (M y) := by
  simp only [skew,Form.delta,Form.minus_apply,Form.pull_apply,map_sub,Complex.ofReal_sub,
    Form.sub,Form.sub_right]
  ring

theorem make_valid [FiniteDimensional ℝ V] (hc : Continuous g)
    (hg : ∀ u v, g (u-v) = g u - g v)
    (hp : ∀ u v, Y.phase u v = Complex.exp (skew C (g u) (g v)))
    (h : (C.minus ((Form.vacuum A).pull M)).Positive) :
    (make e Y g M C d).Valid := by
  let H := C.minus ((Form.vacuum A).pull M)
  let w (u : Y.V) := Complex.exp ((d (g u) : ℂ) * Complex.I)
  have hz : g 0 = 0 := by simpa using hg 0 0
  have hm := M.continuous_of_finiteDimensional.comp hc
  refine ⟨fun u v => (congrArg M (hg u v)).trans (map_sub M _ _),hm,?_,?_,
    (fun u v => star (w u) * w v * H.corr (g u) (g v)),?_,?_⟩
  · have cc := (form_ct C).comp (hc.prodMk hc)
    have cv := hm.inner (𝕜 := ℂ) hm
    exact Complex.continuous_exp.comp (((cv.sub cc).div_const 2).add
      ((Complex.continuous_ofReal.comp (d.continuous_of_finiteDimensional.comp hc)).mul
        (continuous_const (y := Complex.I))))
  · simp [make,hz]
  · intro u v
    simp only [make,modes,hp,hg,w,H,Form.corr,Complex.star_def,← Complex.exp_conj,
      map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,← Complex.exp_add]
    exact congrArg Complex.exp (by simpa only [neg_mul] using factor_identity M C d (g u) (g v))
  · intro T _ x
    exact psd_weight (h.corr_gram (g ∘ x)) (w ∘ x)

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix
open scoped InnerProductSpace
variable {A B I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B)
  (e : I → A) (u : J → B)

/-- The bosonic channel, with its original output displacement. -/
def channel : Wire (modes e) (modes u) :=
  make (V := B) e (modes u) (@id B) N.M N.C N.d

theorem action (f : A → ℂ) (x : B) :
    (channel N e u).act f x =
      Complex.exp (-N.Y x x / 2 + (N.d x : ℂ)*Complex.I) * f (N.M x) := by
  change Complex.exp (((Form.vacuum A) (N.M x) (N.M x) - N.C x x)/2 +
      (N.d x : ℂ)*Complex.I) * f (N.M x) = _
  rw [N.C_diag]
  change Complex.exp ((N.V x x - (N.Y x x + N.V x x))/2 + _) * _ = _
  rw [show N.V x x - (N.Y x x + N.V x x) = - N.Y x x by abel]

lemma phase_eq (x y : B) :
    (modes u).phase x y = Complex.exp (skew N.C x y) := by
  change Complex.exp (skew (Form.vacuum B) x y) = _
  rw [skew_im,skew_im,N.C_im]
  rfl

theorem valid [FiniteDimensional ℝ B] (h : N.CP) : (channel N e u).Valid :=
  make_valid (V := B) e (modes u) (@id B) N.M N.C N.d continuous_id (fun _ _ => rfl) (phase_eq N u) h

def signedPair (t : Bool) : ((modes u).prod ((modes u).twist t)).V → B × B :=
  fun x => (x.1,orient (modes u) t x.2)

def paired (Z : Cross B) (t : Bool) :=
  make e ((modes u).prod ((modes u).twist t)) (signedPair u t) (jointGain N.M)
    (N.C.block (if t then N.C.flip else N.C) Z) (N.d.coprod N.d)

lemma skew_block (F G : Form B) (Z : Cross B) (x a y b : B) :
    skew (F.block G Z) (x,a) (y,b) = skew F x y + skew G a b := by
  simp only [skew,Form.block_apply]
  ring

lemma skew_rev (F : Form B) (a b : B) :
    skew F.flip (-a) (-b) = skew F b a := by
  simp [skew,Form.flip_apply]

lemma pair_left (Z : Cross B) (F : Form B) (y : B) :
    N.M y + N.M 0 = N.M y ∧
    Complex.exp (((Form.vacuum A) (jointGain N.M (y,0)) (jointGain N.M (y,0)) -
      N.C.block F Z (y,0) (y,0))/2 + ((N.d y + N.d 0 : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((Form.vacuum A) (N.M y) (N.M y) - N.C y y)/2 +
      (N.d y : ℂ) * Complex.I) := by
  simp [jointGain_apply,Form.block_apply]

lemma pair_right (Z : Cross B) (F : Form B) (h : ∀ y, F y y = N.C y y) (y : B) :
    N.M 0 + N.M y = N.M y ∧
    Complex.exp (((Form.vacuum A) (jointGain N.M (0,y)) (jointGain N.M (0,y)) -
      N.C.block F Z (0,y) (0,y))/2 + ((N.d 0 + N.d y : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((Form.vacuum A) (N.M y) (N.M y) - N.C y y)/2 +
      (N.d y : ℂ) * Complex.I) := by
  simp [jointGain_apply,Form.block_apply,h]

lemma paired_phase (Z : Cross B) (t : Bool)
    (x y : ((modes u).prod ((modes u).twist t)).V) :
    ((modes u).prod ((modes u).twist t)).phase x y =
      Complex.exp (skew (N.C.block (if t then N.C.flip else N.C) Z)
        (signedPair u t x) (signedPair u t y)) := by
  change ((modes u).phase x.1 y.1 *
    (if t then (modes u).phase y.2 x.2 else (modes u).phase x.2 y.2)) = _
  rw [phase_eq N u x.1 y.1,phase_eq N u y.2 x.2,phase_eq N u x.2 y.2]
  cases t
  · exact (Complex.exp_add _ _).symm.trans (congrArg Complex.exp
      (skew_block N.C N.C Z x.1 x.2 y.1 y.2).symm)
  · exact (Complex.exp_add _ _).symm.trans (congrArg Complex.exp
      ((congrArg (skew N.C x.1 y.1 + ·) (skew_rev N.C x.2 y.2).symm).trans
        (skew_block N.C N.C.flip Z x.1 (-x.2) y.1 (-y.2)).symm))

theorem coupled [FiniteDimensional ℝ B] {Z : Cross B} {t : Bool}
    (h : Coupled N.M N.C Z t) : Twin (channel N e u) t := by
  refine ⟨paired N e u Z t,make_valid e _ (signedPair u t) (jointGain N.M) _ (N.d.coprod N.d) ?_ ?_ (paired_phase N u Z t) h,?_,?_⟩
  · cases t
    · exact continuous_id
    · change Continuous (fun x : B × B => (x.1,-x.2))
      exact continuous_fst.prodMk continuous_snd.neg
  · intro x y
    cases t
    · rfl
    · exact Prod.ext rfl (neg_sub _ _ |>.trans (neg_sub_neg _ _).symm)
  · intro y
    have hz : orient (modes u) t 0 = 0 := by simp [orient]
    change jointGain N.M (y,orient (modes u) t 0) = N.M y ∧
      Complex.exp (((Form.vacuum A) (jointGain N.M (y,orient (modes u) t 0))
        (jointGain N.M (y,orient (modes u) t 0)) -
        N.C.block (if t then N.C.flip else N.C) Z (y,orient (modes u) t 0) (y,orient (modes u) t 0))/2 +
        ((N.d y + N.d (orient (modes u) t 0) : ℝ) : ℂ) * Complex.I) = _
    rw [hz]
    exact pair_left N Z (if t then N.C.flip else N.C) y
  · intro y
    exact pair_right N Z (if t then N.C.flip else N.C) (by cases t <;> intro z <;> rfl)
      (orient (modes u) t y)

theorem transpose_twin [FiniteDimensional ℝ B] (h : N.CP) (ht : N.PPT) :
    Twin (channel N e u) true := by
  obtain ⟨Z,hZ⟩ := N.transpose_coupling h ht
  exact coupled N e u hZ

end GaussianActivation.Boson
end
