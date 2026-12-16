module

public import GaussianActivation.ChannelSimulation

@[expose] public section
noncomputable section
/-! ## Bosonic systems in the characteristic-function picture

A scalar characteristic is the expectation of W(x). Finite reference
indices are kept throughout. The matrix convention is the one in choi.
In this convention F i j x is the i,j matrix entry of the pullback of W(x).
No finite-rank restriction is made on the encoded bosonic states.
-/
namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder

/-- Test space, Weyl multiplier and the physical orthogonal quadrature
axes. Products only regroup axes. The opposite space reverses the CCR. -/
structure System where
  V : Type
  [norm : NormedAddCommGroup V]
  phase : V → V → ℂ
  diag : ∀ x, phase x x = 1
  unit_phase : ∀ x y, ‖phase x y‖ = 1
  Axis : Type
  [finite : Fintype Axis]
  line : Axis → ℝ → V

attribute [instance] System.norm System.finite

namespace System
def prod (X Y : System) : System where
  V := X.V × Y.V
  phase x y := X.phase x.1 y.1 * Y.phase x.2 y.2
  diag _ := by simp only [X.diag,Y.diag,mul_one]
  unit_phase x y := by rw [norm_mul,X.unit_phase,Y.unit_phase,one_mul]
  Axis := X.Axis ⊕ Y.Axis
  line := Sum.elim (fun i t => (X.line i t,0)) (fun j t => (0,Y.line j t))

def opp (X : System) : System where
  V := X.V
  phase x y := X.phase y x
  diag := X.diag
  unit_phase x y := X.unit_phase y x
  Axis := X.Axis
  line := X.line

def unit : System where
  V := Unit
  phase _ _ := 1
  diag _ := rfl
  unit_phase _ _ := norm_one
  Axis := Empty
  line := fun _ _ => ()

def twist (Y : System) (t : Bool) : System where
  V := Y.V
  phase x y := if t then Y.phase y x else Y.phase x y
  diag _ := by simp [Y.diag]
  unit_phase x y := by cases t <;> simp [Y.unit_phase]
  Axis := Y.Axis
  line := Y.line

@[simp] lemma twist_true (Y : System) : Y.twist true = Y.opp := rfl
@[simp] lemma twist_false (Y : System) : Y.twist false = Y := rfl

end System

abbrev Family (X : System) (L : Type) := L → L → X.V → ℂ

/-- Matrix quantum Bochner positivity. Even a scalar input has infinitely
many tests. A finite reference can be entangled with all physical modes. -/
structure Normal (X : System) {L : Type} (f : Family X L) : Prop where
  cont : ∀ i j, Continuous (f i j)
  pos : ∀ {I : Type} [Fintype I] (a : I → L) (x : I → X.V),
    (Matrix.of fun i j => X.phase (x i) (x j) * f (a i) (a j) (x j-x i)).PosSemidef

namespace Normal
variable {X Y Z : System} {L B : Type} {f : Family X L}

theorem trace [Fintype L] (h : Normal X f) : (Matrix.of fun i j => f i j 0).PosSemidef := by
  simpa only [id_eq,sub_self,X.diag,one_mul] using h.pos id (fun _ => 0)

theorem restrict (h : Normal X f) (a : B → L) : Normal X (fun i j => f (a i) (a j)) :=
  ⟨fun _ _ => h.cont _ _,fun b x => h.pos (a ∘ b) x⟩

theorem reverse (h : Normal X f) : Normal X.opp (fun i j x => f j i (-x)) := by
  refine ⟨fun i j => (h.cont j i).comp continuous_neg,?_⟩
  intro I _ a x
  convert (h.pos a x).transpose using 1
  ext i j
  exact congrArg (fun z : X.V => X.phase (x j) (x i) * f (a j) (a i) z)
    (neg_sub (x j : X.V) (x i : X.V))

theorem tensor {g : Family Y B} (hf : Normal X f) (hg : Normal Y g) :
    Normal (X.prod Y) (fun i j : L × B => fun x =>
      f i.1 j.1 x.1 * g i.2 j.2 x.2) := by
  refine ⟨fun i j => ((hf.cont _ _).comp continuous_fst).mul
    ((hg.cont _ _).comp continuous_snd),?_⟩
  intro I _ a x
  convert psd_prod (hf.pos (fun i => (a i).1) (fun i => (x i).1))
    (hg.pos (fun i => (a i).2) (fun i => (x i).2)) using 1
  ext i j
  exact mul_mul_mul_comm _ _ _ _

end Normal
end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {X Y Z W : System} {L B I : Type}

def prepare [Fintype L] (A : Matrix L B ℂ) (f : Family X L) : Family X B :=
  fun i j x => ∑ l, ∑ m, star (A l i) * A m j * f l m x

theorem Normal.prepare [Fintype L] {f : Family X L} (h : Normal X f)
    (A : Matrix L B ℂ) : Normal X (Boson.prepare A f) := by
  refine ⟨fun i j => continuous_finsetSum _ (fun l _ => continuous_finsetSum _
    (fun m _ => continuous_const.mul (h.cont l m))),?_⟩
  intro T _ a x
  classical
  let M := Matrix.of fun (u : T × L) (i : T) => if u.1 = i then A u.2 (a i) else 0
  convert (h.pos Prod.snd (fun u : T × L => x u.1)).conjTranspose_mul_mul_same M using 1
  ext i j
  have hh (p : Prop) [Decidable p] (g : L → ℂ) :
      (∑ u, if p then g u else 0) = if p then ∑ u, g u else 0 := by
    by_cases hp : p <;> simp [hp]
  simp only [Boson.prepare,Matrix.mul_apply,Fintype.sum_prod_type,M,Matrix.of_apply,
    conjTranspose_apply,apply_ite,star_zero,ite_mul,zero_mul,mul_zero,hh,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma prepare_eval [Fintype L] (A : Matrix L B ℂ) (f : Family X L) (u : X.V) :
    Matrix.of (fun i j => prepare A f i j u) = Aᴴ * Matrix.of (fun i j => f i j u) * A := by
  ext i j
  simp only [Matrix.of_apply,prepare,Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem Normal.sum [Fintype I] {f : I → Family X L} (h : ∀ i, Normal X (f i)) :
    Normal X (fun i j x => ∑ k, f k i j x) := by
  refine ⟨fun i j => continuous_finsetSum _ (fun k _ => (h k).cont i j),?_⟩
  intro T _ a x
  convert (Finset.sum_nonneg (s := Finset.univ) (fun i _ => ((h i).pos a x).nonneg)).posSemidef using 1
  ext i j
  simp only [of_apply,Matrix.sum_apply,Finset.mul_sum]

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder

/-- An action on characteristic functions. Validity, in particular complete
positivity, is a separate theorem. -/
structure Wire (X Y : System) where
  gain : Y.V → X.V
  amp : Y.V → ℂ

namespace Wire
variable {X Y Z T : System} {L B : Type}

def act (N : Wire X Y) (f : X.V → ℂ) : Y.V → ℂ := fun y => N.amp y * f (N.gain y)

def run (N : Wire X Y) (f : Family X L) : Family Y L := fun i j => N.act (f i j)

def prod (N : Wire X Y) (H : Wire Z T) : Wire (X.prod Z) (Y.prod T) where
  gain y := (N.gain y.1,H.gain y.2)
  amp y := N.amp y.1 * H.amp y.2

def idle : Wire System.unit System.unit where
  gain := id
  amp _ := 1

def Factor (N : Wire X Y) (K : Y.V → Y.V → ℂ) : Prop :=
  (∀ u v, Y.phase u v * N.amp (v-u) = K u v * X.phase (N.gain u) (N.gain v)) ∧
  ∀ {I : Type} [Fintype I] (x : I → Y.V), (Matrix.of fun i j => K (x i) (x j)).PosSemidef

structure Valid (N : Wire X Y) : Prop where
  diff : ∀ u v, N.gain (u-v) = N.gain u - N.gain v
  gain_ct : Continuous N.gain
  amp_ct : Continuous N.amp
  tp : N.amp 0 = 1
  factor : ∃ K, N.Factor K

variable {N : Wire X Y} {H : Wire Z T}

theorem Valid.zero (h : N.Valid) : N.gain 0 = 0 := by simpa using h.diff 0 0

theorem Valid.unital (h : N.Valid) (f : X.V → ℂ) : N.act f 0 = f 0 := by
  rw [act,h.tp,h.zero,one_mul]

theorem Valid.apply (h : N.Valid) {f : Family X L} (hf : Normal X f) : Normal Y (N.run f) := by
  obtain ⟨K,he,hK⟩ := h.factor
  refine ⟨fun i j => h.amp_ct.mul ((hf.cont i j).comp h.gain_ct),?_⟩
  intro I _ a y
  convert psd_prod (hK y) (hf.pos a (N.gain ∘ y)) using 1
  ext i j
  simp only [Matrix.of_apply,Function.comp_apply,run,act,h.diff,← mul_assoc,he]

theorem Valid.prod (h : N.Valid) (k : H.Valid) : (N.prod H).Valid := by
  obtain ⟨K,hK,hKp⟩ := h.factor
  obtain ⟨M,hM,hMp⟩ := k.factor
  refine ⟨fun u v => Prod.ext (h.diff _ _) (k.diff _ _),
    (h.gain_ct.comp continuous_fst).prodMk (k.gain_ct.comp continuous_snd),
    (h.amp_ct.comp continuous_fst).mul (k.amp_ct.comp continuous_snd),
    (congrArg₂ (· * ·) h.tp k.tp).trans (one_mul _),
    fun u v => K u.1 v.1 * M u.2 v.2,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨z,w⟩
    change (Y.phase x z * T.phase y w) * (N.amp (z-x) * H.amp (w-y)) =
      (K x z * M y w) * (X.phase (N.gain x) (N.gain z) * Z.phase (H.gain y) (H.gain w))
    rw [mul_mul_mul_comm,hK,hM,mul_mul_mul_comm]
  · intro I _ x
    exact psd_prod (hKp (fun i => (x i).1)) (hMp (fun i => (x i).2))

theorem idle_valid : idle.Valid := by
  refine ⟨fun _ _ => rfl,continuous_id,continuous_const,rfl,fun _ _ => 1,fun _ _ => rfl,?_⟩
  intro I _ _
  simpa using psd_rank (fun _ : I => 1)

end Wire
end GaussianActivation.Boson
end
