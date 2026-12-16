module

public import GaussianActivation.WaveProjection

@[expose] public section
noncomputable section
namespace GaussianActivation.WaveSpace
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {A B F : Type} [Fintype A] [Fintype B] [DecidableEq B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def branchGram (f : A → F) : Mat A := Matrix.of fun i j => ⟪f i,f j⟫_ℂ

omit [CompleteSpace F] in
lemma branch_pos (f : A → F) : (branchGram f).PosSemidef := (Form.vacuum_positive F).gram f

variable (b c : B → Scalar) (W : A → Vec (Vec F))

def both : A × Option B × Option B → F
  | (a,some i,some j) => select (c j) (select (b i) (W a))
  | _ => 0

def left : A × Option B × Option B → Vec F
  | (a,some i,none) => discard c (select (b i) (W a))
  | _ => 0

def right : A × Option B × Option B → Vec F
  | (a,none,some j) => (select (c j)).compLp (discard b (W a))
  | _ => 0

def neither : A × Option B × Option B → Vec (Vec F)
  | (a,none,none) => (discard c).compLp (discard b (W a))
  | _ => 0

def joint : Mat (A × Option B × Option B) :=
  branchGram (both b c W) + branchGram (left b c W) +
    branchGram (right b c W) + branchGram (neither b c W)

omit [DecidableEq B] in
theorem joint_pos : (joint b c W).PosSemidef :=
  (((branch_pos _).add (branch_pos _)).add (branch_pos _)).add (branch_pos _)

def marginal (v w : Vec F) : Option B → Option B → ℂ
  | some i,some j => ⟪select (b i) v,select (b j) w⟫_ℂ
  | none,none => ⟪discard b v,discard b w⟫_ℂ
  | _,_ => 0

def lifted (v w : Vec (Vec F)) : Option B → Option B → ℂ
  | some i,some j => ⟪(select (b i)).compLp v,(select (b j)).compLp w⟫_ℂ
  | none,none => ⟪(discard b).compLp v,(discard b).compLp w⟫_ℂ
  | _,_ => 0

omit [Fintype A] in
theorem joint_first (hc : ON c) (a d : A) (i j : Option B) :
    ∑ k, joint b c W (a,i,k) (d,j,k) = marginal b (W a) (W d) i j := by
  cases i <;> cases j <;>
    simp only [Fintype.sum_option,joint,Matrix.add_apply,branchGram,of_apply,
      both,left,right,neither,marginal,inner_zero_right,inner_zero_left,
      Finset.sum_const_zero,zero_add,add_zero]
  · exact split_lift hc _ _
  · exact split_ip hc _ _

omit [Fintype A] in
theorem joint_second (hb : ON b) (a d : A) (i j : Option B) :
    ∑ k, joint b c W (a,k,i) (d,k,j) = lifted c (W a) (W d) i j := by
  cases i <;> cases j <;>
    simp only [Fintype.sum_option,joint,Matrix.add_apply,branchGram,of_apply,
      both,left,right,neither,lifted,inner_zero_right,inner_zero_left,
      Finset.sum_const_zero,zero_add,add_zero,← discard_lift,← select_lift]
  · exact split_ip hb _ _
  · exact split_ip hb _ _

/-- Compatibility from a single purification, including both complete
discard sectors. No assumption on the rank of either success projection. -/
theorem compatible (hb : ON b) (hc : ON c) (M : Mat (A × Option B))
    (htr : ∀ a d, ∑ i, M (a,i) (d,i) = ⟪W a,W d⟫_ℂ)
    (h0 : ∀ a d i, M (a,some i) (d,none) = 0 ∧ M (a,none) (d,some i) = 0)
    (h1 : ∀ a d i j, M (a,some i) (d,some j) =
      ⟪select (b i) (W a),select (b j) (W d)⟫_ℂ)
    (h2 : ∀ a d i j, M (a,some j) (d,some i) =
      ⟪(select (c i)).compLp (W a),(select (c j)).compLp (W d)⟫_ℂ) :
    Compatible M true := by
  refine ⟨joint b c W,joint_pos _ _ _,?_,?_⟩
  · intro a d i j
    rw [joint_first _ _ _ hc]
    cases i <;> cases j
    · have h := htr a d
      rw [Fintype.sum_option] at h
      simp only [h1] at h
      exact add_right_cancel ((split_ip hb (W a) (W d)).trans h.symm)
    · exact (h0 _ _ _).2.symm
    · exact (h0 _ _ _).1.symm
    · exact (h1 _ _ _ _).symm
  · intro a d i j
    rw [joint_second _ _ _ hb]
    change _ = M (a,j) (d,i)
    cases i <;> cases j
    · have h := htr a d
      rw [Fintype.sum_option] at h
      simp only [h2] at h
      exact add_right_cancel ((split_lift hc (W a) (W d)).trans h.symm)
    · exact (h0 _ _ _).1.symm
    · exact (h0 _ _ _).2.symm
    · exact (h2 _ _ _ _).symm

end GaussianActivation.WaveSpace
end
