module

public import GaussianActivation.Physical

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix
open scoped ComplexOrder ComplexConjugate InnerProductSpace Kronecker

namespace Device

/-- Partial bra on the retained receiver factor. -/
def contract (D : Device) (v : D.In) (x : Ket D.B) : Ket D.I :=
  WithLp.toLp 2 (fun i => star x.ofLp ⬝ᵥ (D.K i *ᵥ v.ofLp))

lemma dyad_ev (D : Device) (v : D.In) (x y : Ket D.B) :
    D.ev (dyad x y) v = pairKet x (D.contract v y) := by
  ext ⟨b,i⟩
  rw [ev_apply,dyad,vecMulVec_mulVec]
  rfl

lemma contract_ip (D : Device) (v : D.In) (x : Ket D.B) (y : Ket D.I) :
    ⟪pairKet x y,D.ev 1 v⟫_ℂ = ⟪y,D.contract v x⟫_ℂ := by
  simp only [ip_eq,dotProduct,Fintype.sum_prod_type,pairKet,Pi.star_apply,star_mul,
    contract,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  rw [D.ev_apply,one_mulVec,mul_assoc]
end Device

/-- Success and discard have disjoint Kraus indices. -/
structure Flag (A B E X : Type) [Fintype A] [Fintype B] [Fintype E] [Fintype X] [DecidableEq A] where
  S : Matrix (B × E) A ℂ
  R : Matrix X A ℂ
  tp : Sᴴ * S + Rᴴ * R = 1

namespace Flag
variable {A B E X : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype X] [DecidableEq A]
  (W : Flag A B E X)

def K : E ⊕ X → Matrix (Option B) A ℂ
  | .inl e => Matrix.of fun b a => match b with
    | .some j => W.S (j,e) a
    | .none => 0
  | .inr x => Matrix.of fun b a => match b with
    | .some _ => 0
    | .none => W.R x a

theorem tp_K : ∑ i, (W.K i)ᴴ * W.K i = 1 := by
  rw [← W.tp]
  ext a d
  simp only [Fintype.sum_sum_type,Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,
    conjTranspose_apply,Fintype.sum_option,Fintype.sum_prod_type,K,Matrix.of_apply,
    star_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
  rw [Finset.sum_comm]

variable [DecidableEq B] [DecidableEq E] [DecidableEq X] [Nonempty A]

abbrev device : Device where
  A := A
  B := Option B
  I := E ⊕ X
  K := W.K
  tp := W.tp_K

def keep (x : Ket B) : Ket (Option B) :=
  WithLp.toLp 2 (fun b => match b with | .some j => x j | .none => 0)
def success (y : Ket E) : Ket (E ⊕ X) :=
  WithLp.toLp 2 (fun b => match b with | .inl j => y j | .inr _ => 0)

omit [DecidableEq B] in
lemma keep_ip (x y : Ket B) : ⟪keep x,keep y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simp [ip_eq,dotProduct,Fintype.sum_option,keep]

omit [DecidableEq E] [DecidableEq X] in
lemma success_ip (x y : Ket E) :
    ⟪success (X := X) x,success y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simp [ip_eq,dotProduct,Fintype.sum_sum_type,success]

lemma discard_zero (v : Ket A) (x : Ket B) (i : X) :
    W.device.contract v (keep x) (.inr i) = 0 := by
  change ∑ b, star (keep x b) * (W.K (.inr i) *ᵥ v.ofLp) b = 0
  simp [keep,K,Matrix.mulVec,dotProduct,Fintype.sum_option]

lemma success_value (v : Ket A) (x : Ket B) (i : E) :
    W.device.contract v (keep x) (.inl i) =
      ∑ b, star (x b) * mv W.S v (b,i) := by
  change ∑ b, star (keep x b) * (W.K (.inl i) *ᵥ v.ofLp) b = _
  simp [keep,K,Matrix.mulVec,dotProduct,Fintype.sum_option,mv]

lemma project_ip (v : Ket A) (x : Ket B) (y : Ket E) :
    ⟪success y,W.device.contract v (keep x)⟫_ℂ = ⟪pairKet x y,mv W.S v⟫_ℂ := by
  simp only [ip_eq,dotProduct,Fintype.sum_sum_type,success,Pi.star_apply,star_zero,zero_mul,
    Finset.sum_const_zero,add_zero,pairKet,Fintype.sum_prod_type,star_mul]
  simp only [success_value,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

lemma contraction {L : Type} [Fintype L] {G : Mat L} (F : Frame G)
    (D : Flag A B F.Idx X) (v : Ket A) (x : Ket B) (y : Ket F.Idx)
    (h : ∀ j, ⟪pairKet x (F.vec j),mv D.S v⟫_ℂ = ⟪F.vec j,y⟫_ℂ) :
    D.device.contract v (keep x) = success y := by
  let w : Ket F.Idx := WithLp.toLp 2 (fun i => D.device.contract v (keep x) (.inl i))
  have he : w = y := by
    apply F.ext_inner
    intro j
    rw [← h,← project_ip,ip_eq,ip_eq]
    simp [success,w,dotProduct,Fintype.sum_sum_type]
  ext i
  cases i with
  | inl i => exact congrArg (fun t : Ket F.Idx => t i) he
  | inr i => exact D.discard_zero v x i

end Flag
end GaussianActivation

namespace GaussianActivation
open Matrix
open scoped ComplexOrder ComplexConjugate InnerProductSpace Kronecker

section
variable {A B I L J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype L] [Fintype J]

/-- Choi matrix with the receiver indices interchanged. -/
def pt (K : I → Matrix B A ℂ) : Mat (A × B) :=
  Matrix.of fun x y => choi K (x.1,y.2) (y.1,x.2)

lemma pt_left {K : I → Matrix B A ℂ} (h : (pt K).PosSemidef)
    (X : Matrix A L ℂ) : (pt (fun i => K i * X)).PosSemidef := by
  classical
  unfold pt
  rw [prep_choi]
  convert prep_psd X h using 1
  ext
  rfl

lemma pt_right {K : I → Matrix B A ℂ} (h : (pt K).PosSemidef)
    (Y : Matrix B J ℂ) : (pt (fun i => Yᴴ * K i)).PosSemidef := by
  convert (prep_psd Y (h.submatrix (@Prod.swap B A))).submatrix (@Prod.swap A J) using 1
  ext ⟨a,b⟩ ⟨d,e⟩
  simp only [pt,choi,prep,of_apply,Matrix.mul_apply,conjTranspose_apply,star_sum,star_mul,
    star_star,submatrix_apply,Prod.swap_prod_mk,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma pt_from_bases [DecidableEq A] [DecidableEq B] (K : I → Matrix B A ℂ)
    (X : Matrix A L ℂ) (Y : Matrix B J ℂ) {U : Matrix L A ℂ} {V : Matrix J B ℂ}
    (hX : X*U = 1) (hY : Y*V = 1)
    (hp : (pt (fun i => Yᴴ * (K i * X))).PosSemidef) : (pt K).PosSemidef := by
  have ht := pt_left (pt_right hp V) U
  have hu (i : I) : Vᴴ * (Yᴴ * (K i * X)) * U = K i := by
    rw [← Matrix.mul_assoc,← conjTranspose_mul,hY,conjTranspose_one,Matrix.one_mul,
      Matrix.mul_assoc,hX,Matrix.mul_one]
  simpa only [hu] using ht

lemma pt_option {K : I → Matrix B A ℂ} (h : (pt K).PosSemidef) [DecidableEq B] :
    (pt (fun i => Matrix.of (fun b : Option B => fun a =>
      match b with | some j => K i j a | none => 0))).PosSemidef := by
  let Y : Matrix B (Option B) ℂ := Matrix.of fun b j => match j with
    | some t => (1:Mat B) b t | none => 0
  have hh := pt_right h Y
  convert hh using 2
  funext i
  ext b a
  cases b <;> simp [Y,Matrix.mul_apply,Matrix.one_apply]

end

namespace Flag
variable {A B E X : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype X] [DecidableEq A]
  [DecidableEq B] [DecidableEq E] [DecidableEq X] [Nonempty A] (W : Flag A B E X)

def Slices (i : E) := Matrix.of (fun b a => W.S (b,i) a)

theorem ppt_of_success (h : (pt W.Slices).PosSemidef) : W.device.PPT := by
  let Z : Matrix X (A × Option B) ℂ := Matrix.of fun x v => match v.2 with
    | none => W.R x v.1
    | some _ => 0
  change (pt W.K).PosSemidef
  convert (pt_option h).add (posSemidef_conjTranspose_mul_self Z) using 1
  ext ⟨a,b⟩ ⟨d,e⟩
  cases b <;> cases e <;>
    simp [pt,choi,Fintype.sum_sum_type,Z,K,Slices,Matrix.mul_apply]

theorem contracted_pt {L J : Type} [Fintype L] [Fintype J]
    {G : Mat L} {P : Mat J} (F : Frame G) (U : Frame P)
    (W : Flag F.Idx U.Idx E X) [Nonempty F.Idx]
    (h : (Matrix.of (fun s t : L × J =>
      ⟪W.device.contract (F.vec s.1) (keep (U.vec t.2)),
        W.device.contract (F.vec t.1) (keep (U.vec s.2))⟫_ℂ)).PosSemidef) :
    W.device.PPT := by
  apply W.ppt_of_success
  apply pt_from_bases _ _ _ F.full U.full
  convert h using 1
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [of_apply,ip_eq,dotProduct,Pi.star_apply,Fintype.sum_sum_type,
    discard_zero,star_zero,zero_mul,Finset.sum_const_zero,add_zero,success_value]
  rfl

end Flag
end GaussianActivation
end
