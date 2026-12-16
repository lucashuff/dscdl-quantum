module

public import GaussianActivation.Obstruction

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix
open scoped InnerProductSpace ComplexOrder ComplexConjugate Kronecker

/- Finite frames, quotienting all linear dependencies in the Gram data. -/
section Vectors
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def column (X : Matrix B A ℂ) (j : A) : Ket B := WithLp.toLp 2 (X.col j)

omit [Fintype A] [Fintype C] in
lemma column_inner (X : Matrix B A ℂ) (Y : Matrix B C ℂ) (i : A) (j : C) :
    ⟪column X i,column Y j⟫_ℂ = (Xᴴ * Y) i j := by
  rw [ip_eq]
  rfl

def mv (X : Matrix B A ℂ) (u : Ket A) : Ket B := WithLp.toLp 2 (X *ᵥ u.ofLp)

omit [Fintype C] in
lemma mv_col (X : Matrix B A ℂ) (Y : Matrix A C ℂ) (i : C) :
    mv X (column Y i) = column (X*Y) i := rfl

lemma mv_assoc (X : Matrix C B ℂ) (Y : Matrix B A ℂ) (u : Ket A) :
    mv (X*Y) u = mv X (mv Y u) := by
  unfold mv
  rw [← mulVec_mulVec]

lemma mv_adjoint (X : Matrix B A ℂ) (u : Ket B) (v : Ket A) :
    ⟪mv Xᴴ u,v⟫_ℂ = ⟪u,mv X v⟫_ℂ := by
  simp only [ip_eq,mv,star_mulVec,conjTranspose_conjTranspose,
    dotProduct_mulVec]

lemma mv_inner (X : Matrix B A ℂ) (Y : Matrix B C ℂ) (u : Ket A) (v : Ket C) :
    ⟪mv X u,mv Y v⟫_ℂ = ⟪u,mv (Xᴴ*Y) v⟫_ℂ := by
  rw [mv_assoc,← mv_adjoint Xᴴ,conjTranspose_conjTranspose]

lemma mv_unit [DecidableEq A] (X : Matrix B A ℂ) (h : Xᴴ * X = 1) (u v : Ket A) :
    ⟪mv X u,mv X v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [mv_inner,h]
  simp [mv]

lemma mv_smul (X : Matrix B A ℂ) (c : ℂ) (u : Ket A) :
    mv X (c • u) = c • mv X u := by
  change WithLp.toLp 2 (X *ᵥ (c • u.ofLp)) = _
  rw [Matrix.mulVec_smul]
  rfl

lemma mv_add (X : Matrix B A ℂ) (u v : Ket A) :
    mv X (u+v) = mv X u + mv X v := by
  change WithLp.toLp 2 (X *ᵥ (u.ofLp+v.ofLp)) = _
  rw [Matrix.mulVec_add]
  rfl

lemma mv_sum {I : Type} [Fintype I] (X : Matrix B A ℂ) (u : I → Ket A) :
    mv X (∑ i, u i) = ∑ i, mv X (u i) := by
  classical
  suffices ∀ s : Finset I, mv X (∑ i ∈ s, u i) = ∑ i ∈ s, mv X (u i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [mv]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,mv_add,ih]

def dyad (u : Ket A) (v : Ket B) := vecMulVec u.ofLp (star v.ofLp)

lemma dyad_star (u : Ket A) (v : Ket B) : (dyad u v)ᴴ = dyad v u := by
  ext i j
  simp [dyad,vecMulVec_apply,mul_comm]

lemma dyad_mv (u : Ket A) (v w : Ket B) :
    mv (dyad u v) w = ⟪v,w⟫_ℂ • u := by
  rw [ip_eq,mv,dyad,vecMulVec_mulVec]
  ext i
  exact mul_comm (u i) _

omit [Fintype B] in
lemma mv_inner_zero (X : Matrix A B ℂ) (h : Xᴴ * X = 0) : X = 0 := by
  ext a b
  have ht := column_inner X X b b
  rw [h,Matrix.zero_apply,inner_self_eq_zero] at ht
  exact congrArg (fun v : Ket A => v a) ht

/-- Vectors with identical Gram data obey all the same linear relations. -/
lemma gram_relations {X : Matrix A B ℂ} {Y : Matrix C B ℂ} (h : Xᴴ*X = Yᴴ*Y)
    {R : Mat B} (hr : Y * R = Y) : X * R = X := by
  apply sub_eq_zero.mp
  apply mv_inner_zero
  have he : Xᴴ * (X*R-X) = 0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,h,Matrix.mul_assoc,hr,sub_self]
  rw [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_assoc,he,
    Matrix.mul_zero,sub_zero]

/-- Uniform upper bound for a quadratic form on the unit sphere. -/
def allowance (N : Mat A) := ∑ i, ∑ j, ‖N i j‖

lemma allowance_nonneg (N : Mat A) : 0 ≤ allowance N := by
  unfold allowance
  positivity

lemma allowance_bound (N : Mat A) {u : Ket A} (hu : ‖u‖ = 1) :
    (⟪u,mv N u⟫_ℂ).re ≤ allowance N := by
  have hv (i : A) : ‖u i‖ ≤ 1 := (PiLp.norm_apply_le u i).trans_eq hu
  refine (Complex.re_le_norm _).trans ?_
  rw [ip_eq]
  change ‖∑ i, star (u i) * ∑ j, N i j * u j‖ ≤ _
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul,norm_star,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hv i)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hv j))
end Vectors

/-- Coordinates of a finite list in an orthonormal basis of its span.
The right inverse chooses coefficients for every input. -/
structure Frame {L : Type} [Fintype L] (G : Mat L) where
  n : ℕ
  X : Matrix (Fin n) L ℂ
  Y : Matrix L (Fin n) ℂ
  gram : Xᴴ * X = G
  full : X * Y = 1

namespace Frame
variable {L : Type} [Fintype L] {G : Mat L}
abbrev Idx (F : Frame G) := Fin F.n
abbrev vec (F : Frame G) : L → Ket F.Idx := column F.X

theorem exists_of_positive (h : G.PosSemidef) : Nonempty (Frame G) := by
  classical
  obtain ⟨Z,hZ⟩ := factor h
  let f : (L → ℂ) →ₗ[ℂ] Ket L :=
    (WithLp.linearEquiv 2 ℂ (L → ℂ)).symm.toLinearMap.comp Z.mulVecLin
  let V := LinearMap.range f
  let n := Module.finrank ℂ V
  let e : V ≃ₗᵢ[ℂ] Ket (Fin n) := (stdOrthonormalBasis ℂ V).repr
  let g : (L → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap.comp
      (e.toLinearEquiv.toLinearMap.comp f.rangeRestrict)
  let X := LinearMap.toMatrix' g
  have hs (w : Fin n → ℂ) : ∃ u, X *ᵥ u = w := by
    let v := e.symm (WithLp.toLp 2 w)
    obtain ⟨u,hu⟩ := v.property
    have hv : f.rangeRestrict u = v := Subtype.ext hu
    refine ⟨u,?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    change (e (f.rangeRestrict u)).ofLp = _
    rw [hv]
    simp [v]
  choose y hy using fun i : Fin n => hs (Pi.single i 1)
  refine ⟨n,X,Matrix.of (fun a i => y i a),?_,?_⟩
  · ext i j
    rw [← column_inner,hZ,← column_inner]
    have hc (k : L) : column X k = e (f.rangeRestrict (Pi.single k 1)) := rfl
    have hd (k : L) : f (Pi.single k 1) = column Z k := by
      change WithLp.toLp 2 (Z *ᵥ Pi.single k 1) = _
      rw [mulVec_single_one]
      rfl
    rw [hc,hc,LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := V) (E' := Ket (Fin n)) e]
    change ⟪f (Pi.single i 1),f (Pi.single j 1)⟫_ℂ = _
    rw [hd,hd]
  · ext i j
    change (X *ᵥ y j) i = _
    rw [hy]
    simp [Pi.single_apply,Matrix.one_apply]

lemma inner (F : Frame G) (i j : L) : ⟪F.vec i,F.vec j⟫_ℂ = G i j := by
  unfold vec
  rw [column_inner,F.gram]

lemma unit (F : Frame G) (i : L) (h : G i i = 1) : ‖F.vec i‖ = 1 := ip_norm ((F.inner i i).trans h)

lemma nonempty (F : Frame G) (i : L) (h : G i i = 1) : Nonempty F.Idx := by
  by_contra! he
  have hz : F.vec i = 0 := by ext j; exact isEmptyElim j
  have hu := F.unit i h
  rw [hz,norm_zero] at hu
  exact zero_ne_one hu

lemma norm_Y (F : Frame G) : F.Yᴴ * G * F.Y = 1 := by
  conv_lhs => lhs; rhs; rw [← F.gram]
  rw [← Matrix.mul_assoc,← conjTranspose_mul,F.full,conjTranspose_one,Matrix.one_mul,F.full]

lemma preserve (F : Frame G) {A : Type} [Fintype A] {Z : Matrix A L ℂ}
    (hz : Zᴴ * Z = G) : Z * F.Y * F.X = Z := by
  rw [Matrix.mul_assoc]
  exact gram_relations (hz.trans F.gram.symm) (by rw [← Matrix.mul_assoc,F.full,Matrix.one_mul])

lemma ext_inner (F : Frame G) {v w : Ket F.Idx}
    (h : ∀ i, ⟪F.vec i,v⟫_ℂ = ⟪F.vec i,w⟫_ℂ) : v = w := by
  have hv : F.Xᴴ *ᵥ v.ofLp = F.Xᴴ *ᵥ w.ofLp := by
    funext i
    have hi := h i
    rw [ip_eq,ip_eq] at hi
    exact hi
  have hs := congrArg (fun x => F.Yᴴ *ᵥ x) hv
  simp only [mulVec_mulVec,← conjTranspose_mul,F.full,conjTranspose_one,one_mulVec] at hs
  ext i
  exact congrFun hs i

def cost (F : Frame G) (H : Mat L) : ℝ := allowance (F.Yᴴ * H * F.Y)

theorem energy_bound (F : Frame G) (H : Mat L) {v : Ket F.Idx} (h : ‖v‖ = 1) :
    (⟪mv F.Y v,mv H (mv F.Y v)⟫_ℂ).re ≤ F.cost H := by
  rw [← mv_assoc,mv_inner,← Matrix.mul_assoc]
  exact allowance_bound _ h

end Frame
end GaussianActivation

namespace GaussianActivation
open Matrix Variance
open scoped ComplexOrder Kronecker InnerProductSpace ComplexConjugate

section
variable {A B I L : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype L]

/-- Change from the list of input probes to an orthonormal basis. -/
def prep (Y : Matrix L A ℂ) (M : Mat (L × B)) : Mat (A × B) :=
  Matrix.of fun x y => ∑ i, ∑ j, star (Y i x.1) * M (i,x.2) (j,y.2) * Y j y.1

omit [Fintype A] [Fintype B] in
theorem prep_apply (Y : Matrix L A ℂ) (M : Mat (L × B)) (a d : A) (b e : B) :
    prep Y M (a,b) (d,e) = ∑ i, ∑ j, star (Y i a) * M (i,b) (j,e) * Y j d := rfl

lemma prep_psd (Y : Matrix L A ℂ) {M : Mat (L × B)} (h : M.PosSemidef) :
    (prep Y M).PosSemidef := by
  classical
  convert h.conjTranspose_mul_mul_same (Y ⊗ₖ (1:Mat B)) using 1
  ext ⟨a,b⟩ ⟨d,e⟩
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,conjTranspose_apply,
    Matrix.one_apply,prep_apply,apply_ite (starRingEnd ℂ)]
  simp [Finset.mul_sum,mul_assoc]

theorem Compatible.prep {M : Mat (L × B)} {t : Bool} (h : Compatible M t)
    (Y : Matrix L A ℂ) : Compatible (GaussianActivation.prep Y M) t := by
  obtain ⟨J,hJ,hl,hr⟩ := h
  refine ⟨_,prep_psd Y hJ,?_,?_⟩
  · intro a d b e
    simp only [prep_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← Finset.mul_sum,hl]
  · intro a d b e
    simp only [prep_apply]
    rw [Finset.sum_comm]
    unfold partner
    split
    all_goals
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,← Finset.mul_sum,hr]
    all_goals cases t <;> simp_all only [partner,Bool.false_eq_true,not_true_eq_false,
      ite_true,ite_false]

omit [Fintype A] [Fintype B] in
theorem prep_choi (K : I → Matrix B L ℂ) (Y : Matrix L A ℂ) :
    choi (fun i => K i * Y) = prep Y (choi K) := by
  ext ⟨a,b⟩ ⟨d,e⟩
  simp only [choi,prep,of_apply,Matrix.mul_apply,star_sum,star_mul,Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

def stack (K : I → Matrix B A ℂ) := Matrix.of fun (x : B × I) a => K x.2 x.1 a

omit [Fintype A] in
lemma stack_tp (K : I → Matrix B A ℂ) :
    (stack K)ᴴ * stack K = ∑ i, (K i)ᴴ * K i := by
  ext a d
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,stack,
    conjTranspose_apply,Matrix.of_apply]
  exact Finset.sum_comm

omit [Fintype A] [Fintype I] [Fintype B] in
lemma stack_pre (K : I → Matrix B L ℂ) (Y : Matrix L A ℂ) :
    stack (fun i => K i * Y) = stack K * Y := rfl

lemma stack_inner (K : I → Matrix B A ℂ) (u : Ket A) (b : B) (i : I) :
    mv (stack K) u (b,i) = (K i *ᵥ u.ofLp) b := rfl

/-- Row vectors in the discarded space. -/
def rowVec (K : I → Matrix B A ℂ) (u : Ket A) (b : B) : Ket I :=
  WithLp.toLp 2 (fun i => (K i *ᵥ u.ofLp) b)

omit [Fintype B] [Fintype L] in
lemma row_on_column (K : I → Matrix B A ℂ) (X : Matrix A L ℂ) (b : B) (l : L) (i : I) :
    rowVec K (column X l) b i = (K i * X) b l := rfl

omit [Fintype B] [Fintype L] in
lemma rowPair (K : I → Matrix B A ℂ) (X : Matrix A L ℂ) (l m : L) (b e : B) :
    ⟪rowVec K (column X l) b,rowVec K (column X m) e⟫_ℂ =
      choi (fun i => K i * X) (l,b) (m,e) := by
  rw [ip_eq]
  rfl

end

namespace Device
def row (D : Device) (u : D.In) : D.B → Ket D.I := rowVec D.K u

lemma ev_row (D : Device) (u : D.In) (b : D.B) (i : D.I) :
    D.ev 1 u (b,i) = D.row u b i := by
  rw [ev_apply,one_mulVec]; rfl

lemma ev_entry (D : Device) (T : D.Obs) (u : D.In) (b : D.B) (i : D.I) :
    D.ev T u (b,i) = (∑ e, T b e • D.row u e) i := by
  rw [ev_apply,WithLp.ofLp_sum,Finset.sum_apply]
  rfl

def slice (D : Device) (x : D.Out) (b : D.B) : Ket D.I :=
  WithLp.toLp 2 (fun i => x (b,i))

lemma slice_ev (D : Device) (T : D.Obs) (u : D.In) (b : D.B) :
    D.slice (D.ev T u) b = ∑ e, T b e • D.row u e := by
  ext i
  exact ev_entry _ _ _ _ _

lemma slice_id (D : Device) (u : D.In) (b : D.B) :
    D.slice (D.ev 1 u) b = D.row u b := by
  ext i
  exact ev_row _ _ _ _

lemma slice_inner (D : Device) (x y : D.Out) :
    ⟪x,y⟫_ℂ = ∑ b, ⟪D.slice x b,D.slice y b⟫_ℂ := by
  simp only [ip_eq,dotProduct,Fintype.sum_prod_type]; rfl

lemma slice_mv (D : Device) (u v : D.In) (T : D.Obs) :
    ⟪D.ev 1 u,D.ev T v⟫_ℂ = ∑ b, ∑ e, T b e * ⟪D.row u b,D.row v e⟫_ℂ := by
  rw [slice_inner]
  apply Finset.sum_congr rfl
  intro b _
  rw [slice_id,slice_ev,inner_sum]
  simp only [inner_smul_right]

end Device

/-- Every finite positive Choi kernel can be realized on the span of
its inputs, including when the listed input probes are dependent. -/
structure Readout {L B : Type} [Fintype L] [Fintype B] {G : Mat L} (F : Frame G)
    (M : Mat (L × B)) where
  R : L × B → Matrix B L ℂ
  spec : choi R = M
  trace : ∑ i, (R i)ᴴ * R i = G

namespace Readout
variable {L B : Type} [Fintype L] [Fintype B] {G : Mat L} {F : Frame G}
  {M : Mat (L × B)} (W : Readout F M)

theorem exists_of_kernel (F : Frame G) (h : M.PosSemidef)
    (ht : ∀ l m, ∑ b, M (l,b) (m,b) = G l m) :
    Nonempty (Readout F M) := by
  obtain ⟨R,hR⟩ := realize h
  refine ⟨R,hR,?_⟩
  ext l m
  rw [← choi_tp,hR,ht]

abbrev K (i : L × B) := W.R i * F.Y

theorem tp : ∑ i, (W.K i)ᴴ * W.K i = 1 := by
  rw [← stack_tp,stack_pre,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (stack W.R)ᴴ,stack_tp,W.trace,← Matrix.mul_assoc,F.norm_Y]

theorem exact_action (i : L × B) : W.K i * F.X = W.R i := by
  have h := F.preserve (Z := stack W.R) ((stack_tp W.R).trans W.trace)
  ext b l
  exact congrArg (fun X => X (b,i) l) h

theorem choi_spec : choi W.K = prep F.Y M := by
  rw [prep_choi,W.spec]

theorem gram (l m : L) (b e : B) :
    ⟪rowVec W.K (F.vec l) b,rowVec W.K (F.vec m) e⟫_ℂ = M (l,b) (m,e) := by
  unfold Frame.vec
  rw [rowPair]
  simp_rw [W.exact_action,W.spec]

variable [DecidableEq L] [DecidableEq B] [Nonempty F.Idx]

abbrev device : Device where
  A := F.Idx
  B := B
  I := L × B
  K := W.K
  tp := W.tp

theorem ppt (h : (Matrix.of fun x y : L × B => M (x.1,y.2) (y.1,x.2)).PosSemidef) :
    W.device.PPT := by
  change (Matrix.of fun x y : F.Idx × B => choi W.K (x.1,y.2) (y.1,x.2)).PosSemidef
  rw [W.choi_spec]
  have ht := prep_psd (M := Matrix.of fun x y : L × B => M (x.1,y.2) (y.1,x.2)) F.Y h
  convert ht using 1
  ext ⟨a,b⟩ ⟨d,e⟩
  rfl

theorem extend {t : Bool} (h : Compatible M t) : W.device.Extend t := by
  change Compatible (choi W.K) _
  rw [W.choi_spec]
  exact h.prep _

end Readout
end GaussianActivation
end
