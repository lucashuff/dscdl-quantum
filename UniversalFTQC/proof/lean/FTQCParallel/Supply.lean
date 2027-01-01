module

public import FTQCParallel.RawPair
public import FTQCParallel.Installed

/-! # Scalar supply on every pair of positive depths

All choices in Setting, including the scalar axis embeddings and
the common coefficient field, are fixed before the two depths.
The read functionals live on one fixed residue space.
-/

@[expose] public section
noncomputable section
namespace FTQC.Walking
open Geometry Geometry.Walk JetWalk JetGroup Chambers
open scoped Classical BigOperators
section Descent
open JetWalk.Transport

/-- The parity-dependent normalization commutes with evaluation at
zero, simultaneously at every corner, as required for one fixed book. -/
theorem project_step {D R S L : Type} [Fintype D] [DecidableEq D] [CommRing R] [CommRing S]
    [CommRing L] (P : Alphabet D R) {r : R →+* S} {u : R →+* L} (f : S →+* L)
    (h : ∀ i, IsUnit (r (P.p i))) (b : ∀ i, IsUnit (u (P.p i)))
    (e : ∀ x, f (r x) = u x) {i : D} (t : D → Bool) (a : P.Letter i) :
    Matrix.SpecialLinearGroup.map f (Transport.step P r h t a) = Transport.step P u b t a := by
  let g := Units.map f.toMonoidHom
  let p := Transport.factors P r h
  let q := Transport.factors P u b
  have si (v j) : g (side p v j) = side q v j := by
    unfold side
    split
    · exact Units.ext (e _)
    exact map_one _
  have o (v) : g (origin p v) = origin q v := by
    rw [origin,origin,map_prod]
    exact Finset.prod_congr rfl fun j _ => si v j
  have fr (x : Sˣ) : f.mapMatrix (Transport.frame (x:S)) = Transport.frame (g x).val := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [Transport.frame,g,RingHom.mapMatrix_apply]
  have m : f.mapMatrix (r.mapMatrix a.val) = u.mapMatrix a.val :=
    Matrix.ext fun _ _ => e _
  apply Subtype.ext
  change f.mapMatrix (Transport.step P r h t a).val = _
  rw [formula,formula,map_mul,map_mul,Transport.smul,fr,fr,m]
  change Transport.frame (g (origin p t)).val *
    ((g (side p t i)⁻¹).val • u.mapMatrix a.val) *
    Transport.frame (g (origin p (Geometry.Point.toggle i t))⁻¹).val = _
  rw [map_inv,map_inv,si,o,o]

theorem tile_ext {D G : Type} [DecidableEq D] {A : D → Type} {T V : Tile G A}
    (back : ∀ i (a : A i), T.back a = V.back a)
    (move : ∀ i j (a : A i) (c : A j), T.move a c = V.move a c)
    (step : ∀ i t (a : A i) x, T.step t a x = V.step t a x) : T = V := by
  have b : @T.back = @V.back := funext fun i => funext (back i)
  have m : @T.move = @V.move := funext fun i => funext fun j =>
    funext fun a => funext (move i j a)
  have s : @T.step = @V.step := funext fun i => funext fun t =>
    funext fun a => funext (step i t a)
  cases T
  cases V
  cases b
  cases m
  cases s
  rfl

end Descent

open Lines Scalar
attribute [local instance] finite binary RawPair.kfin RawPair.kchar

variable {M ν : ℕ} {B : Base 5 2 M ν} (p : B.Stationary)
    {K : Type} [Field K] [CharP K 2]

section Descent
open JetWalk.Taylor

def lowStep {i : Fin 5} (t : Fin 5 → Bool) (a : B.model.Letter i) : Fixed p :=
  (Transport.step B.model p.x.red
    (fun j => isUnit_iff_ne_zero.mpr (p.x.apart _ (p.apart j false))) t a,
   Transport.step B.model p.y.red
    (fun j => isUnit_iff_ne_zero.mpr (p.y.apart _ (p.apart j true))) t a)

theorem fixed_step (e g : ℕ) [NeZero e] [NeZero g] {i : Fin 5}
    (t : Fin 5 → Bool) (a : B.model.Letter i) :
    reduce p e g (p.letter e g t a) = lowStep p t a := by
  apply Prod.ext
  · change JetWalk.Cover.residue p.x.k e
      (JetGroup.proj _ (Transport.step B.model (evalJet p.x.red e)
        (Faces.prime B.w B.unique p.s (Base.Stationary.depth e g) p.apart false) t a)) = _
    erw [JetWalk.Cover.residue_proj]
    exact project_step B.model (JetWalk.Cover.atZero p.x.k e) (r:=evalJet p.x.red e) (u:=p.x.red) _ _
      (fun v => (point_put (spread p.x.red v)).trans (below_X p.x.red v)) t a
  change JetWalk.Cover.residue p.y.k g
      (JetGroup.proj _ (Transport.step B.model (evalJet p.y.red g)
        (Faces.prime B.w B.unique p.s (Base.Stationary.depth e g) p.apart true) t a)) = _
  erw [JetWalk.Cover.residue_proj]
  exact project_step B.model (JetWalk.Cover.atZero p.y.k g) (r:=evalJet p.y.red g) (u:=p.y.red) _ _
    (fun v => (point_put (spread p.y.red v)).trans (below_X p.y.red v)) t a

theorem same_residue (e g : ℕ) [NeZero e] [NeZero g] :
    residue p e g = residue p 1 1 := by
  refine tile_ext ?_ ?_ ?_
  · exact fun _ _ => rfl
  · exact fun _ _ _ _ => rfl
  intro i t a x
  change x * reduce p e g (1 * p.letter e g (Tile.Select.bits keep t) (i:=keep i) a) =
    x * reduce p 1 1 (1 * p.letter 1 1 (Tile.Select.bits keep t) (i:=keep i) a)
  rw [one_mul,one_mul,fixed_step,fixed_step]

end Descent

structure Setting (p : B.Stationary) (K : Type) [Field K] [CharP K 2] where
  odd : Odd M
  aux : ∀ i, WalkField B i →+* K
  embed : ∀ j, (p.s j).k →+* K
  ι : Coef →+* K
  r : Panel.Rows B.model keep K
  profile : WalkingFlags.Profile (w:=B.w) (h:=B.unique) (ρ:=keep) ι r
  grades : ∀ i, (r i).grade = Grid.Jets.unitDegree B (keep i)

namespace Setting
theorem of_field (o : Odd M) (a : ∀ i, WalkField B i →+* K)
    (emb : ∀ j, (p.s j).k →+* K) : Nonempty (Setting p K) := by
  let ι := WalkingFlags.ground (p.s false) (emb false)
  obtain ⟨r,h,⟨s⟩⟩ := WalkingFlags.Profile.choose (w:=B.w) (h:=B.unique) (ρ:=keep)
    (rows B o a) ι (q:=2^ν) (by positivity)
    (fun i => Grid.Jets.progression B o (keep i)) (fun i => Grid.Jets.index B o (keep i))
    (fun _ => rfl)
  exact ⟨o,a,emb,ι,r,s,h⟩

theorem possible (o : Odd M) (limit : ℕ) :
    ∃ (a : ℕ) (_ : NeZero a), limit < Nat.card (GaloisField 2 a) ∧
      Nonempty (Setting p (GaloisField 2 a)) := by
  obtain ⟨a,h,n,⟨x⟩,⟨y⟩⟩ := finiteField p limit
  exact ⟨a,h,n,of_field p o x y⟩

variable {p} (s : Setting p K) (e g : ℕ)

def first :
    RawPair.Prime (w:=B.w) (h:=B.unique) (ρ:=keep) s.ι p.x e (right p (e+1) (g+1)) (split p (e+1) (g+1)) Prod.fst :=
  RawPair.atPrime (w:=B.w) (h:=B.unique) (ρ:=keep)
    s.ι p.x e (right p (e+1) (g+1)) (split p (e+1) (g+1)) Prod.fst
    (s.embed false) (fun i => p.apart i false)
    (Faces.prime B.w B.unique p.s (Base.Stationary.depth (e+1) (g+1)) p.apart false)
    Prod.fst Prod.fst
    (fun a => ((JetWalk.Cover.chart p.x.k (e+1)).symm_apply_apply a.1).symm)
    (fun _ _ _ _ => rfl)

def second :
    RawPair.Prime (w:=B.w) (h:=B.unique) (ρ:=keep) s.ι p.y g (right p (e+1) (g+1)) (split p (e+1) (g+1)) Prod.snd :=
  RawPair.atPrime (w:=B.w) (h:=B.unique) (ρ:=keep)
    s.ι p.y g (right p (e+1) (g+1)) (split p (e+1) (g+1)) Prod.snd
    (s.embed true) (fun i => p.apart i true)
    (Faces.prime B.w B.unique p.s (Base.Stationary.depth (e+1) (g+1)) p.apart true)
    Prod.snd Prod.snd
    (fun a => ((JetWalk.Cover.chart p.y.k (g+1)).symm_apply_apply a.2).symm)
    (fun _ _ _ _ => rfl)

abbrev marks := Panel.marks s.r

def columns (z : Tops p) := s.profile.letters z.2

variable [∀ i, Fintype (Letters B i)] [∀ i, Nonempty (Letters B i)]
  [Fintype (p.Labels (e+1) (g+1))]

abbrev book := top p (e+1) (g+1) s.marks
abbrev ground := base p 1 1 s.marks

theorem pair :
    Jets.Pair ((s.first e g).station s.profile) ((s.second e g).station s.profile)
      (s.book e g).sheet (fun z => z.1.1) (fun z => z.1.2) s.columns := by
  letI : ∀ i, Fintype (Decor.Letters (alphabet B.w B.unique) keep i) :=
    fun i => inferInstanceAs (Fintype (Letters B i))
  letI : ∀ i, Nonempty (Decor.Letters (alphabet B.w B.unique) keep i) :=
    fun i => inferInstanceAs (Nonempty (Letters B i))
  exact RawPair.pair s.profile (matchRight p _ _) (s.first e g) (s.second e g)

theorem anchor :
    (fun z : Tops p × H p (e+1) (g+1) => JetFlags.paired (s.columns z.1)) ∈
        (s.book e g).sheet.space 1 ∧
      ∃ z, JetFlags.paired (s.columns z) ≠ 0 := by
  letI : ∀ i, Fintype (Decor.Letters (alphabet B.w B.unique) keep i) :=
    fun i => inferInstanceAs (Fintype (Letters B i))
  letI : ∀ i, Nonempty (Decor.Letters (alphabet B.w B.unique) keep i) :=
    fun i => inferInstanceAs (Nonempty (Letters B i))
  exact RawPair.anchor s.profile (matchRight p _ _) (split p _ _)

omit [∀ i, Nonempty (Letters B i)] in
theorem scale (large : 18 ≤ ν) : s.ground.Scale (2^ν) :=
  Walking.scale p 1 1 _ large s.grades

variable [Fintype K] [Fintype (Fixed p)]
    [Fintype (Jets.Deck p.x.k e)] [Fintype (Jets.Deck p.y.k g)]

omit [Fintype (Fixed p)] in
theorem transfer :
    ∃ E ∈ (s.book e g).sheet.space 8,
      (∀ z, ∑ a, E (z,a) = JetFlags.paired (s.columns z)^8) ∧
      ∀ z, JetFlags.paired (s.columns z) ≠ 0 → ∀ v : H p (e+1) (g+1) → K,
        ∃ f ∈ (s.book e g).sheet.space 8, ∀ i, f (z,i) = v i :=
  (s.pair e g).prescribe (fun f hf a => acts p _ _ s.marks 8 f hf a)

variable [Algebra Bit K]

/-- Both maps are dual surjections for the supplied list, with its actual read. -/
def Dual {Z H I : Type} [Fintype Z] [Fintype H]
    (u : JetFlags.Sheet K (Z × H)) (L : Scalar.Test.ListOf K Z I) (cut : K →ₗ[Bit] Bit) :=
  ∃ P : Probe u L.Pairs, P.read = L.read cut ∧
    Function.Surjective P.erase ∧ Function.Surjective P.cap

theorem array (large : 18 ≤ ν) (I : Finset (Fin 4)) (cut : K →ₗ[Bit] Bit)
    (one : cut 1 = 1) :
    Dual (s.book e g).sheet ((s.scale large).list I) cut := by
  have h := above p (e+1) (g+1) s.marks
  have l := down p (e+1) (g+1) s.marks large 0
  have eq : base p (e+1) (g+1) s.marks = s.ground := by
    unfold base ground
    rw [same_residue p (e+1) (g+1)]
  rw [eq] at h l
  exact h.probe (s.scale large) l (up p (e+1) (g+1) s.marks large 0) I cut one
    (fun z => JetFlags.paired (s.columns z)) (s.anchor e g).1 (s.anchor e g).2
    (s.transfer e g).choose_spec.2.2

end Setting

end FTQC.Walking
end
end
