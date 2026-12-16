module

public import GaussianActivation.WaveGram

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed Matrix
open scoped ComplexOrder ComplexConjugate InnerProductSpace Kronecker
variable {κ w : ℝ} {L J : Type} [Fintype L] [Fintype J]

def envList (κ w : ℝ) (r : L → Point) (p : J → Point) (i : L × J) :=
  env (z κ w) (D κ w) (r i.1) (p i.2)

def packetList (hk : 0 < κ) (hw : 0 < w) (r : L → Point) (p : J → Point) : Labels L J → Packet
  | .inl i => outputPacket hk hw (r i)
  | .inr (j,k) => dyadPacket (p j) (envList κ w r p k)

def jointGram (hk : 0 < κ) (hw : 0 < w) (r : L → Point) (p : J → Point) : Mat (Labels L J) :=
  Matrix.of fun i j => (packetGram (packetList hk hw r p i) (packetList hk hw r p j) : ℂ)

/-- Four finite spans are taken in the input, retained receiver, retained
environment and ambient joint space. Only the indicated Gram matrices
are used, so no choice of coordinates has operational significance. -/
structure Setup (hk : 0 < κ) (hw : 0 < w) (r : L → Point) (p : J → Point) where
  A : Frame (input w (label κ w ∘ r))
  B : Frame (probes p)
  E : Frame (probes (envList κ w r p))
  X : Frame (jointGram hk hw r p)

namespace Setup
variable {hk : 0 < κ} {hw : 0 < w} {r : L → Point} {p : J → Point} (S : Setup hk hw r p)

theorem make (hk : 0 < κ) (hw : 0 < w) (r : L → Point) (p : J → Point) :
    Nonempty (Setup hk hw r p) := by
  obtain ⟨A⟩ := Frame.exists_of_positive (input_pos hw (label κ w ∘ r))
  obtain ⟨B⟩ := Frame.exists_of_positive (probes_pos p)
  obtain ⟨E⟩ := Frame.exists_of_positive (probes_pos (envList κ w r p))
  obtain ⟨X⟩ := Frame.exists_of_positive (G := jointGram hk hw r p) (packet_psd (packetList hk hw r p))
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
  exact congrArg Complex.ofReal ((output_gram hk hw (r i) (r j)).trans
    (scaled_overlap hk hw (r i) (r j)).symm)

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
      (amp (z κ w) (r i) (p j) : ℂ) * (coherent (envList κ w r p k) (envList κ w r p (i,j)) : ℂ) := by
  change ⟪column (S.B.X ⊗ₖ S.E.X) (j,k), mv (S.Uᴴ * S.V) (column S.A.X i)⟫_ℂ = _
  rw [mv_assoc,← mv_adjoint S.Uᴴ,conjTranspose_conjTranspose,
    mv_col,mv_col,S.U_eq.2,S.V_eq.2,column_inner]
  change (S.X.Xᴴ * S.X.X) (Sum.inr (j,k)) (Sum.inl i) = _
  rw [S.X.gram,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (contracted hk hw (p j) (envList κ w r p k) (r i))

variable [Nonempty S.A.Idx]

abbrev trial := S.cut.device

abbrev probe (j : J) : Ket S.trial.B := Flag.keep (S.B.vec j)
abbrev image (ij : L × J) : Ket S.trial.I := Flag.success (S.E.vec ij)

lemma image_ip (i j : L × J) :
    ⟪S.image i,S.image j⟫_ℂ = (coherent (envList κ w r p i) (envList κ w r p j) : ℂ) := by
  unfold image
  rw [Flag.success_ip,S.E.inner]; rfl

lemma probe_ip (j k : J) : ⟪S.probe j,S.probe k⟫_ℂ = (coherent (p j) (p k) : ℂ) := by
  unfold probe
  rw [Flag.keep_ip,S.B.inner]; rfl

lemma action (i : L) (j : J) :
    S.trial.contract (S.A.vec i) (S.probe j) =
      (amp (z κ w) (r i) (p j) : ℂ) • S.image (i,j) := by
  have h := Flag.contraction S.E S.cut (S.A.vec i) (S.B.vec j)
    ((amp (z κ w) (r i) (p j) : ℂ) • S.E.vec (i,j)) (fun k => by
      rw [S.cut_gram,inner_smul_right,S.E.inner]; rfl)
  refine h.trans ?_
  ext k
  cases k <;> simp [image,Flag.success]

lemma physical_ip (a d : L) (i j : J) :
    ⟪S.trial.contract (S.A.vec a) (S.probe i),
      S.trial.contract (S.A.vec d) (S.probe j)⟫_ℂ =
      ((amp (z κ w) (r a) (p i) * amp (z κ w) (r d) (p j) *
        coherent (env (z κ w) (D κ w) (r a) (p i))
          (env (z κ w) (D κ w) (r d) (p j)) : ℝ) : ℂ) := by
  rw [S.action,S.action,inner_smul_left,inner_smul_right,S.image_ip]
  simp only [Complex.conj_ofReal,envList,Complex.ofReal_mul,mul_assoc]

end Setup
end GaussianActivation.Strength
end
