module

public import GaussianActivation.Placement

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder MatrixOrder
variable {I B C L : Type} [Fintype I] [Fintype B]

/-- Coherent superposition within each row, for instance on a receiver
with a reference carried through unchanged. -/
def assemble {X : System} (f : Family X L) (p : C → B → L) (u : C → B → ℂ) :
    Family X C :=
  fun i j x => ∑ b, ∑ e, star (u i b) * u j e * f (p i b) (p j e) x

lemma sum_blocks {M : Mat (I × B)} (h : M.PosSemidef) (u : I → B → ℂ) :
    (Matrix.of fun i j => ∑ b, ∑ e, star (u i b) * u j e * M (i,b) (j,e)).PosSemidef := by
  classical
  let A := Matrix.of fun (v : I × B) (j : I) => if v.1 = j then u j v.2 else 0
  have hh (p : Prop) [Decidable p] (g : B → ℂ) :
      (∑ b, if p then g b else 0) = if p then ∑ b, g b else 0 := by
    by_cases hp : p <;> simp [hp]
  convert h.conjTranspose_mul_mul_same A using 1
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,A,Matrix.of_apply,
    conjTranspose_apply,apply_ite,star_zero,ite_mul,zero_mul,mul_zero,hh,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem Normal.assemble {X : System} {f : Family X L} (h : Normal X f)
    (p : C → B → L) (u : C → B → ℂ) : Normal X (Boson.assemble f p u) := by
  refine ⟨fun i j => continuous_finsetSum _ (fun b _ => continuous_finsetSum _
    (fun e _ => continuous_const.mul (h.cont _ _))),?_⟩
  intro T _ a x
  have hp := sum_blocks (h.pos (fun v : T × B => p (a v.1) v.2)
    (fun v => x v.1)) (fun i => u (a i))
  convert hp using 1
  ext i j
  simp only [Boson.assemble,Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro e _
  ring

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix Variance Variance.Channel Private
open scoped ComplexOrder

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
  {X Y : System}

variable [DecidableEq C]

def dualAction (Φ : Heis B C) : Mat B →ₗ[ℂ] Mat C where
  toFun M := Matrix.of fun i j => ∑ b, ∑ e, Φ (single i j 1) b e * M b e
  map_add' M N := by
    ext i j
    simp only [of_apply,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c M := by
    ext i j
    simp only [of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro e _
    ring

omit [Fintype C] in
lemma dual_apply (Φ : Heis B C) (M : Mat B) (i j : C) :
    dualAction Φ M i j = ∑ b, ∑ e, Φ (single i j 1) b e * M b e := rfl

lemma dual_kraus (V : I → Matrix C B ℂ) (M : Mat B) (i j : C) :
    dualAction (pull V) M i j =
    ∑ k, ∑ b, ∑ e, star (V k i b) * V k j e * M b e := by
  have hm (b e : B) : pull V (single i j 1) b e = choi V (b,i) (e,j) :=
    congrArg (fun T : Mat (B × C) => T (b,i) (e,j)) (map_choi V)
  rw [dual_apply]
  simp only [hm,choi,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k b => ∑ e, star (V k i b) * V k j e * M b e)]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_comm

lemma dual_trace (V : I → Matrix C B ℂ) [DecidableEq B]
    (hv : ∑ i, (V i)ᴴ * V i = 1) (M : Mat B) :
    ∑ i, dualAction (pull V) M i i = ∑ b, M b b := by
  have hm (b e : B) (i : C) : pull V (single i i 1) b e = choi V (b,i) (e,i) :=
    congrArg (fun T : Mat (B × C) => T (b,i) (e,i)) (map_choi V)
  simp only [dual_apply,hm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,choi_tp,hv,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def Decoder.post (R : Decoder Y B) [DecidableEq B] (V : I → Matrix C B ℂ)
    (hv : ∑ i, (V i)ᴴ * V i = 1) : Decoder Y C where
  read := (dualAction (pull V)).comp R.read
  tp f := (dual_trace _ hv _).trans (R.tp _)
  cp {Z} {L} f hf := by
    let p : L × C → B → L × B := fun i b => (i.1,b)
    let u (k : I) (i : L × C) (b : B) := V k i.2 b
    have hz := Normal.sum (fun k => (R.cp _ hf).assemble p (u k))
    convert hz using 1
    funext i j x
    exact dual_kraus V (R.read (fun y => f i.1 j.1 (x,y))) i.2 j.2

omit [Fintype A] in
theorem Decoder.after [DecidableEq B] (R : Decoder Y B)
    {g : Family Y A} {Φ : Heis A B} (h : Kraus Φ) (he : R.output g = ofMap Φ)
    (V : I → Matrix C B ℂ) (hv : ∑ i, (V i)ᴴ * V i = 1) :
    (R.post V hv).output g = ofMap (Φ.comp (pull V)) := by
  obtain ⟨J,_,K,rfl⟩ := h
  rw [map_choi] at he
  ext ⟨a,i⟩ ⟨d,j⟩
  change dualAction (pull V) (R.read (g a d)) i j = pull K (pull V (single i j 1)) a d
  rw [dual_apply,pull_choi K,← he]
  rfl

omit [Fintype B] in
/-- Entrywise evaluation of any linear observable after a finite
Stinespring encoder. -/
lemma eval_encode (f : Family X A) (U : I → Matrix A B ℂ)
    (L : (X.V → ℂ) →ₗ[ℂ] ℂ) (a d : B) :
    L (encode U f a d) = pull U (Matrix.of (fun i j => L (f i j))) a d := by
  have hh : encode U f a d =
      ∑ k, ∑ i, ∑ j, (star (U k i a) * U k j d) • f i j := by
    funext x
    simp only [encode,prepare,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hh,pull_apply]
  simp only [map_sum,map_smul,smul_eq_mul,Matrix.sum_apply,Matrix.mul_apply,
    of_apply,conjTranspose_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

def evalRead (N : Wire X Y) (R : Decoder Y C) (b e : C) : (X.V → ℂ) →ₗ[ℂ] ℂ where
  toFun f := R.read (N.act f) b e
  map_add' f g := by
    have hh : N.act (f+g) = N.act f + N.act g := by ext; simp [Wire.act,mul_add]
    rw [hh,map_add]
    rfl
  map_smul' c f := by
    have hh : N.act (c • f) = c • N.act f := by ext; simp [Wire.act,mul_left_comm]
    rw [hh,map_smul]
    rfl

omit [Fintype B] in
theorem Decoder.before (R : Decoder Y C) (N : Wire X Y)
    {f : Family X A} {Φ : Heis A C} (he : R.output (N.run f) = ofMap Φ)
    (U : I → Matrix A B ℂ) :
    R.output (N.run (encode U f)) = ofMap ((pull U).comp Φ) := by
  ext ⟨a,i⟩ ⟨d,j⟩
  change evalRead N R i j (encode U f a d) = pull U (Φ (single i j 1)) a d
  rw [eval_encode]
  have hh : Matrix.of (fun l m => evalRead N R i j (f l m)) = Φ (single i j 1) := by
    ext l m
    exact congrArg (fun T : Mat (A × C) => T (l,i) (m,j)) he
  rw [hh]

end GaussianActivation.Boson
end
