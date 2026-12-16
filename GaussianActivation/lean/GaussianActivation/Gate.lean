module

public import GaussianActivation.Budget

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped InnerProductSpace ComplexConjugate Kronecker

variable {X Y Z T : System} {N : Wire X Y} {H : Wire Z T}
  {A B C D : Type} [Fintype B] [Fintype D]

lemma Decoder.tensor_read (R : Decoder X B) (S : Decoder Z D) (f : X.V → ℂ) (g : Z.V → ℂ)
    (i j : B) (l m : D) :
    (R.tensor S).read (fun p => f p.1 * g p.2) (i,l) (j,m) =
      R.read f i j * S.read g l m := by
  have he (x : X.V) : S.read (fun y => f x*g y) l m = f x * S.read g l m :=
    congrArg (fun M : Mat D => M l m) (map_smul S.read (f x) g)
  have hh : (fun x => S.read (fun y => f x*g y) l m) = S.read g l m • f := by
    ext x
    rw [he,Pi.smul_apply,smul_eq_mul,mul_comm]
  change R.read (fun x => S.read (fun y => f x*g y) l m) i j = _
  rw [hh,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

def jointInput (f : Family X A) (g : Family Z C) : Family (X.prod Z) (A × C) :=
  fun i j p => f i.1 j.1 p.1 * g i.2 j.2 p.2

lemma product_read (R : Decoder Y B) (S : Decoder T D)
    (f : Family X A) (g : Family Z C) (a d : A × C) (b e : B × D) :
    (R.tensor S).output ((N.prod H).run (jointInput f g)) (a,b) (d,e) =
    R.output (N.run f) (a.1,b.1) (d.1,e.1) * S.output (H.run g) (a.2,b.2) (d.2,e.2) := by
  have he : (N.prod H).run (jointInput f g) a d =
      (fun p => N.run f a.1 d.1 p.1 * H.run g a.2 d.2 p.2) := by
    funext p
    exact mul_mul_mul_comm _ _ _ _
  rw [Decoder.output,of_apply,he]
  exact R.tensor_read S _ _ _ _ _ _

/-- A physical implementation of an individual finite channel. It gives
the entire finite encoder, all energy matrix elements and the entire
local decoder. Equality is imposed only on the resulting Choi entries. -/
def Gate (N : Wire X Y) (D : Device) (c : ℝ) : Prop :=
  ∃ (f : Family X D.A) (M : Mat D.A) (R : Decoder Y D.B),
    Normal X f ∧ (∀ i j, f i j 0 = (1 : Mat D.A) i j) ∧
    (∀ i j, HasEnergy X (f i j) (M i j)) ∧ Ceiling M c ∧
    R.output (N.run f) = choi D.K

namespace Gate
variable {D E : Device} {c e : ℝ}

theorem tensor (h : Gate N D c) (k : Gate H E e) :
    Gate (N.prod H) (D.prod E) (c+e) := by
  obtain ⟨f,M,R,hf,ht,hm,hc,hr⟩ := h
  obtain ⟨g,U,S,hg,hu,hn,he,hs⟩ := k
  refine ⟨jointInput f g,_,R.tensor S,hf.tensor hg,?_,?_,hc.prod he,?_⟩
  · rintro ⟨a,b⟩ ⟨i,j⟩
    have h1 := congrArg (fun x : Mat (D.A × E.A) => x (a,b) (i,j))
      (one_kronecker_one (α := ℂ) (m := D.A) (n := E.A))
    exact (congrArg₂ (· * ·) (ht a i) (hu b j)).trans h1
  · rintro ⟨a,b⟩ ⟨i,j⟩
    have h2 := (hm a i).prod (hn b j)
    rw [hu,ht] at h2
    exact h2
  · ext x y
    rw [product_read R S f g x.1 y.1 x.2 y.2,hr,hs]
    exact (Device.choi_prod D E x.1 y.1 x.2 y.2).symm

end Gate
end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y : System} {V W : Type} [Fintype V] [Fintype W]

def Decoder.relabel (R : Decoder Y V) (p : W ≃ V) : Decoder Y W where
  read := {
    toFun f := (R.read f).submatrix p p
    map_add' f g := by rw [map_add]; rfl
    map_smul' c f := by rw [map_smul]; rfl }
  tp f := (p.sum_comp (fun i => R.read f i i)).trans (R.tp f)
  cp {_} {L} f hf := (R.cp _ hf).restrict (fun i : L × W => (i.1,p i.2))

lemma Ceiling.submatrix {M : Mat V} {c : ℝ} (h : Ceiling M c) (p : W ≃ V) :
    Ceiling (M.submatrix p p) c := by
  intro v
  have h1 : star v ⬝ᵥ ((M.submatrix p p) *ᵥ v) =
      star (v ∘ p.symm) ⬝ᵥ (M *ᵥ (v ∘ p.symm)) := by
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Matrix.submatrix_apply,Function.comp_apply]
    rw [← p.sum_comp]
    simp only [Equiv.symm_apply_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← p.sum_comp]
    simp
  have h2 : star v ⬝ᵥ v = star (v ∘ p.symm) ⬝ᵥ (v ∘ p.symm) := by
    unfold dotProduct
    rw [← p.sum_comp]
    simp
  rw [h1,h2]
  exact h _

theorem Gate.reindex {N : Wire X Y} {A B : Device} {c : ℝ} (h : Gate N A c)
    (i : B.A ≃ A.A) (j : B.B ≃ A.B)
    (he : ∀ a d b e, choi B.K (a,b) (d,e) = choi A.K (i a,j b) (i d,j e)) :
    Gate N B c := by
  obtain ⟨f,M,R,hf,ht,hm,hc,hr⟩ := h
  refine ⟨_,_,R.relabel j,hf.restrict i,?_,fun a b => hm (i a) (i b),hc.submatrix i,?_⟩
  · intro a b
    simp [ht,Matrix.one_apply]
  · ext ⟨a,b⟩ ⟨d,e⟩
    rw [he,← hr]
    rfl

end GaussianActivation.Boson
end
