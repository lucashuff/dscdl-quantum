module

public import GaussianActivation.Flag

@[expose] public section
noncomputable section
namespace GaussianActivation.Fixed
open Matrix
open scoped ComplexOrder ComplexConjugate InnerProductSpace Kronecker

section Transpose

/-- Partial transposition of the retained block replaces D by its real
transpose. The equality here includes the within-label terms. -/
lemma transpose_exponent (z : ℝ) (D r s x y : Point) (h : 2*z*D.1 = 1+z^2) :
    q0 z * sq (y-r) + q0 z * sq (x-s) + sq (env z D r y - env z D s x) =
      q0 z * sq (x-r) + q0 z * sq (y-s) +
        sq (env z (dual D) r x - env z (dual D) s y) := by
  simp [q0,sq,env,act_fst,act_snd,dual]
  linear_combination -2*((x.1-y.1)*(r.1-s.1)+(x.2-y.2)*(r.2-s.2))*h

theorem transpose_kernel (z : ℝ) (D r s x y : Point) (h : 2*z*D.1 = 1+z^2) :
    amp z r y * amp z s x * coherent (env z D r y) (env z D s x) =
      amp z r x * amp z s y * coherent (env z (dual D) r x) (env z (dual D) s y) := by
  unfold amp coherent
  rw [mul_mul_mul_comm,mul_mul_mul_comm (q0 z) _ (q0 z),mul_assoc (q0 z*q0 z),
    mul_assoc (q0 z*q0 z),
    ← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 2
  linear_combination (-1/2) * transpose_exponent z D r s x y h

end Transpose

variable {L J : Type} [Fintype L] [Fintype J] {w : ℝ}

def envList (w : ℝ) (r : L → Point) (p : J → Point) (i : L × J) :=
  env (ratio w) (shiftD w) (r i.1) (p i.2)

abbrev Labels (L J : Type) := L ⊕ (J × (L × J))

def packetList (hw : 0 < w) (r : L → Point) (p : J → Point) : Labels L J → Packet
  | .inl i => outputPacket w hw (r i)
  | .inr (j,k) => dyadPacket (p j) (envList w r p k)

def jointGram (hw : 0 < w) (r : L → Point) (p : J → Point) : Mat (Labels L J) :=
  Matrix.of fun i j => (packetGram (packetList hw r p i) (packetList hw r p j) : ℂ)

/-- Four finite spans are taken in the input, retained receiver, retained
environment and ambient joint space. Only the indicated Gram matrices
are used, so no choice of coordinates has operational significance. -/
structure Setup (hw : 0 < w) (r : L → Point) (p : J → Point) where
  A : Frame (input w r)
  B : Frame (probes p)
  E : Frame (probes (envList w r p))
  X : Frame (jointGram hw r p)

namespace Setup
variable {hw : 0 < w} {r : L → Point} {p : J → Point} (S : Setup hw r p)

theorem make (hw : 0 < w) (r : L → Point) (p : J → Point) :
    Nonempty (Setup hw r p) := by
  obtain ⟨A⟩ := Frame.exists_of_positive (input_pos hw r)
  obtain ⟨B⟩ := Frame.exists_of_positive (probes_pos p)
  obtain ⟨E⟩ := Frame.exists_of_positive (probes_pos (envList w r p))
  obtain ⟨X⟩ := Frame.exists_of_positive (G := jointGram hw r p) (packet_psd (packetList hw r p))
  exact ⟨A,B,E,X⟩

def states : Matrix S.X.Idx L ℂ := S.X.X.submatrix id Sum.inl
def tags : Matrix S.X.Idx (J × (L × J)) ℂ := S.X.X.submatrix id Sum.inr
def V : Matrix S.X.Idx S.A.Idx ℂ := S.states * S.A.Y
def U : Matrix S.X.Idx (S.B.Idx × S.E.Idx) ℂ := S.tags * (S.B.Y ⊗ₖ S.E.Y)

lemma state_gram : S.statesᴴ * S.states = S.A.Xᴴ * S.A.X := by
  rw [S.A.gram]
  ext i j
  change (S.X.Xᴴ * S.X.X) (Sum.inl i) (Sum.inl j) = _
  rw [S.X.gram]
  exact congrArg Complex.ofReal (output_gram hw (r i) (r j))

lemma tag_gram :
    S.tagsᴴ * S.tags = (S.B.X ⊗ₖ S.E.X)ᴴ * (S.B.X ⊗ₖ S.E.X) := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,S.B.gram,S.E.gram]
  ext ⟨i,j⟩ ⟨k,l⟩
  change (S.X.Xᴴ * S.X.X) (Sum.inr (i,j)) (Sum.inr (k,l)) = _
  rw [S.X.gram]
  simp only [jointGram,of_apply,packetList,dyad_gram,Complex.ofReal_mul,kronecker_apply,probes]

lemma U_eq : S.Uᴴ * S.U = 1 ∧ S.U * (S.B.X ⊗ₖ S.E.X) = S.tags :=
  lift_gram (by rw [← mul_kronecker_mul,S.B.full,S.E.full,one_kronecker_one]) S.tag_gram

lemma V_eq : S.Vᴴ * S.V = 1 ∧ S.V * S.A.X = S.states := lift_gram S.A.full S.state_gram

def cut : Flag S.A.Idx S.B.Idx S.E.Idx S.X.Idx where
  S := S.Uᴴ * S.V
  R := residual S.U S.V
  tp := (residual_identity S.U_eq.1 S.V).trans S.V_eq.1

lemma cut_gram (i : L) (j : J) (k : L × J) :
    ⟪pairKet (S.B.vec j) (S.E.vec k),mv S.cut.S (S.A.vec i)⟫_ℂ =
      (amp (ratio w) (r i) (p j) : ℂ) * (coherent (envList w r p k) (envList w r p (i,j)) : ℂ) := by
  change ⟪column (S.B.X ⊗ₖ S.E.X) (j,k), mv (S.Uᴴ * S.V) (column S.A.X i)⟫_ℂ = _
  rw [mv_assoc,← mv_adjoint S.Uᴴ,conjTranspose_conjTranspose,
    mv_col,mv_col,S.U_eq.2,S.V_eq.2,column_inner]
  change (S.X.Xᴴ * S.X.X) (Sum.inr (j,k)) (Sum.inl i) = _
  rw [S.X.gram,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (contracted hw (p j) (envList w r p k) (r i))

variable [Nonempty S.A.Idx]

abbrev trial := S.cut.device

abbrev probe (j : J) : Ket S.trial.B := Flag.keep (S.B.vec j)
abbrev image (ij : L × J) : Ket S.trial.I := Flag.success (S.E.vec ij)

lemma image_ip (i j : L × J) :
    ⟪S.image i,S.image j⟫_ℂ = (coherent (envList w r p i) (envList w r p j) : ℂ) := by
  unfold image
  rw [Flag.success_ip,S.E.inner]; rfl

lemma probe_ip (j k : J) : ⟪S.probe j,S.probe k⟫_ℂ = (coherent (p j) (p k) : ℂ) := by
  unfold probe
  rw [Flag.keep_ip,S.B.inner]; rfl

lemma action (i : L) (j : J) :
    S.trial.contract (S.A.vec i) (S.probe j) =
      (amp (ratio w) (r i) (p j) : ℂ) • S.image (i,j) := by
  have h := Flag.contraction S.E S.cut (S.A.vec i) (S.B.vec j)
    ((amp (ratio w) (r i) (p j) : ℂ) • S.E.vec (i,j)) (fun k => by
      rw [S.cut_gram,inner_smul_right,S.E.inner]; rfl)
  refine h.trans ?_
  ext k
  cases k <;> simp [image,Flag.success]

theorem ppt : S.trial.PPT := by
  apply Flag.contracted_pt S.A S.B S.cut
  let z := ratio w
  let D := shiftD w
  let v (x : L × J) := env z (dual D) (r x.1) (p x.2)
  let a (x : L × J) := (amp z (r x.1) (p x.2) : ℂ)
  have ha : 2*z*D.1 = 1+z^2 := az (ratio_range hw).1
  convert psd_weight (probes_pos v) a using 1
  ext ⟨i,j⟩ ⟨k,l⟩
  change ⟪S.trial.contract (S.A.vec i) (S.probe l),
    S.trial.contract (S.A.vec k) (S.probe j)⟫_ℂ = _
  rw [S.action,S.action,inner_smul_left,inner_smul_right,S.image_ip]
  simp only [Complex.conj_ofReal,of_apply,Complex.star_def,a,probes,v,
    ← Complex.ofReal_mul,← mul_assoc]
  exact congrArg Complex.ofReal (transpose_kernel z D (r i) (r k) (p j) (p l) ha)

end Setup

/-- Finite receiver experiments on the one fixed physical helper. Besides
its controlled Weyl readouts we allow the local real coherent-span
compression, retaining the orthogonal discard outcome. -/
inductive alphabet : Alphabet where
  | ordinary {D c} : H.alphabet D c → alphabet D c
  | compressed {L J : Type} [Fintype L] [Fintype J] {w : ℝ} {hw : 0 < w}
      {r : L → Point} {p : J → Point} (S : Setup hw r p) [Nonempty S.A.Idx] :
      alphabet S.trial (S.A.cost (energy w r))

theorem all_ppt : ∀ D c, alphabet D c → D.PPT := by
  intro D c h
  cases h with
  | ordinary h => exact H.ppt_all ppt _ _ h
  | compressed S => exact S.ppt

theorem zero : ¬Unrestricted alphabet := ppt_zero all_ppt

end GaussianActivation.Fixed
end
