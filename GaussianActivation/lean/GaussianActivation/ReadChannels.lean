module

public import GaussianActivation.Twin

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder

variable {X Y Z : System} {L B C D : Type}

def liftRead (Z X : System) (R : (X.V → ℂ) →ₗ[ℂ] Mat B) (f : Family (Z.prod X) L) :
    Family Z (L × B) :=
  fun i j z => R (fun x => f i.1 j.1 (z,x)) i.2 j.2

/-- A local decoder, with complete positivity tested in the presence
of an arbitrary retained bosonic system and a finite reference. -/
structure Decoder (X : System) (B : Type) [Fintype B] where
  read : (X.V → ℂ) →ₗ[ℂ] Mat B
  tp : ∀ f, ∑ i, read f i i = f 0
  cp : ∀ {Z : System} {L : Type} (f : Family (Z.prod X) L),
    Normal (Z.prod X) f → Normal Z (liftRead Z X read f)

variable [Fintype B] [Fintype C]

namespace Normal
theorem swap {f : Family (Y.prod X) L} (h : Normal (Y.prod X) f) :
    Normal (X.prod Y) (fun i j z => f i j (z.2,z.1)) := by
  refine ⟨fun i j => (h.cont i j).comp continuous_swap,?_⟩
  intro I _ a x
  convert h.pos a (fun i => ((x i).2,(x i).1)) using 1
  ext i j
  exact congrArg (· * f (a i) (a j) ((x j).2-(x i).2,(x j).1-(x i).1)) (mul_comm _ _)

theorem assoc {f : Family (Z.prod (X.prod Y)) L} (h : Normal (Z.prod (X.prod Y)) f) :
    Normal ((Z.prod X).prod Y) (fun i j z => f i j (z.1.1,z.1.2,z.2)) := by
  refine ⟨fun i j => (h.cont i j).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)),?_⟩
  intro I _ a x
  convert h.pos a (fun i => ((x i).1.1,(x i).1.2,(x i).2)) using 1
  ext i j
  exact congrArg (· * f (a i) (a j)
    ((x j).1.1-(x i).1.1,(x j).1.2-(x i).1.2,(x j).2-(x i).2)) (mul_assoc _ _ _)

theorem unit_left {f : Family X L} (h : Normal X f) :
    Normal (System.unit.prod X) (fun i j z => f i j z.2) := by
  refine ⟨fun i j => (h.cont i j).comp continuous_snd,?_⟩
  intro I _ a x
  convert h.pos a (fun i => (x i).2) using 1
  ext i j
  exact congrArg (· * f (a i) (a j) ((x j).2-(x i).2)) (one_mul _)
end Normal

namespace Decoder
variable (R : Decoder X B) (S : Decoder Y C)

def output (f : Family X L) : Mat (L × B) :=
  Matrix.of fun i j => R.read (f i.1 j.1) i.2 j.2

theorem pos [Fintype L] {f : Family X L} (h : Normal X f) :
    (R.output f).PosSemidef :=
  (R.cp _ h.unit_left).trace

theorem trace (f : Family X L) (a d : L) :
    ∑ i, R.output f (a,i) (d,i) = f a d 0 := R.tp (f a d)

def tensor : Decoder (X.prod Y) (B × C) where
  read := {
    toFun f := Matrix.of fun i j => R.read
      (fun x => S.read (fun y => f (x,y)) i.2 j.2) i.1 j.1
    map_add' f g := by
      ext i j
      have he (x : X.V) : S.read (fun y => (f+g) (x,y)) =
          S.read (fun y => f (x,y)) + S.read (fun y => g (x,y)) :=
        map_add S.read (fun y => f (x,y)) (fun y => g (x,y))
      simp only [Matrix.of_apply,he,Matrix.add_apply]
      exact congrArg (fun m : Mat B => m i.1 j.1) (map_add R.read
        (fun x => S.read (fun y => f (x,y)) i.2 j.2) (fun x => S.read (fun y => g (x,y)) i.2 j.2))
    map_smul' c f := by
      ext i j
      have he (x : X.V) : S.read (fun y => (c • f) (x,y)) = c • S.read (fun y => f (x,y)) :=
        map_smul S.read c (fun y => f (x,y))
      simp only [Matrix.of_apply,he,Matrix.smul_apply,RingHom.id_apply]
      exact congrArg (fun m : Mat B => m i.1 j.1) (map_smul R.read c
        (fun x => S.read (fun y => f (x,y)) i.2 j.2)) }
  tp f := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun j _ => R.tp (fun x =>
      S.read (fun y => f (x,y)) j j))).trans (S.tp (fun y => f (0,y)))
  cp {_} {L} f hf := (R.cp _ (S.cp _ hf.assoc)).restrict (fun i : L × B × C => ((i.1,i.2.2),i.2.1))

def transpose : Decoder X.opp B where
  read := {
    toFun f := (R.read (fun x => f (-x)))ᵀ
    map_add' f g := by
      change (R.read ((fun x : X.V => f (-x)) + fun x : X.V => g (-x)))ᵀ = _
      rw [map_add,Matrix.transpose_add]
    map_smul' c f := by
      change (R.read (c • (fun x : X.V => f (-x))))ᵀ = _
      rw [map_smul,Matrix.transpose_smul]; rfl }
  tp f := (R.tp (fun x => f (-x))).trans (congrArg f neg_zero)
  cp {Z} {L} f hf := by
    have hr : Normal (Z.opp.prod X) (fun i j x => f j i (-x.1,-x.2)) := hf.reverse
    have ht := (R.cp _ hr).reverse
    have ht' : Normal Z (fun i j : L × B => fun z => R.read
        (fun x : X.V => f i.1 j.1 (- -z,-x)) j.2 i.2) := ht
    simp only [neg_neg] at ht'
    exact ht'

end Decoder
end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder

namespace Decoder
variable {X Y : System} {B C L : Type} [Fintype B] [Fintype C]
    (R : Decoder X B) (S : Decoder Y C)

lemma first (f : Family (X.prod Y) L) (a d : L) (b e : B) :
    ∑ i, (R.tensor S).output f (a,b,i) (d,e,i) =
      R.output (fun i j x => f i j (x,0)) (a,b) (d,e) := by
  change ∑ i, R.read (fun x => S.read (fun y => f a d (x,y)) i i) b e =
    R.read (fun x => f a d (x,0)) b e
  rw [← Matrix.sum_apply,← map_sum]
  apply congrArg (fun g => R.read g b e)
  funext x
  rw [Finset.sum_apply]
  exact S.tp (fun y => f a d (x,y))

lemma second (f : Family (X.prod Y) L) (a d : L) (b e : C) :
    ∑ i, (R.tensor S).output f (a,i,b) (d,i,e) =
      S.output (fun i j y => f i j (0,y)) (a,b) (d,e) :=
  R.tp (fun x => S.read (fun y => f a d (x,y)) b e)

def twist (t : Bool) : Decoder (X.twist t) B := by
  cases t
  · exact R
  · exact R.transpose

lemma twisted (t : Bool) (g : Family X L) (a d : L) (b e : B) :
    (R.twist t).output (fun i j y => g i j (orient X t y)) (a,b) (d,e) =
      partner (R.output g) t a d b e := by
  cases t with
  | false => rfl
  | true =>
    change (R.read (fun x => g a d (- -x))) e b = (R.read (g a d)) e b
    simp only [neg_neg]

end Decoder

theorem Twin.compatible {X Y : System} {L B : Type} [Fintype L] [Fintype B]
    {N : Wire X Y} {t : Bool} (h : Twin N t) {f : Family X L}
    (hf : Normal X f) (R : Decoder Y B) : Compatible (R.output (N.run f)) t := by
  obtain ⟨J,hJ,hl,hr⟩ := h
  refine ⟨_,(R.tensor (R.twist t)).pos (hJ.apply hf),?_,?_⟩
  · intro a d b e
    rw [Decoder.first]
    have he (x : Y.V) : J.run f a d (x,0) = N.run f a d x := by
      exact congrArg₂ (fun c z => c * f a d z) (hl x).2 (hl x).1
    exact congrArg (fun g => R.read g b e) (funext he)
  · intro a d b e
    rw [Decoder.second,← R.twisted]
    have he (x : Y.V) : J.run f a d (0,x) = N.run f a d (orient Y t x) := by
      exact congrArg₂ (fun c z => c * f a d z) (hr x).2 (hr x).1
    exact congrArg (fun g => (R.twist t).read g b e) (funext he)

end GaussianActivation.Boson
end
