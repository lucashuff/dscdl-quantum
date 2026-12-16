module

public import GaussianActivation.Photon

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped InnerProductSpace ComplexConjugate Kronecker

variable {L B : Type} [Fintype L] [Fintype B]

def Ceiling (M : Mat L) (c : ℝ) : Prop :=
  ∀ v : L → ℂ, (star v ⬝ᵥ (M *ᵥ v)).re ≤ c * (star v ⬝ᵥ v).re

theorem ceiling_allowance (M : Mat L) : Ceiling M (allowance M) := by
  intro v
  let w : Ket L := WithLp.toLp 2 v
  have hv (i : L) : ‖v i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
  have hw : (star v ⬝ᵥ v).re = ‖w‖^2 := by
    rw [norm_sq_ip w,ip_eq]
  rw [hw]
  refine (Complex.re_le_norm _).trans ?_
  change ‖∑ i, star (v i) * ∑ j, M i j * v j‖ ≤ _
  simp only [allowance,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul,norm_star,norm_mul,show ‖M i j‖ * ‖w‖^2 =
    ‖w‖*(‖M i j‖ * ‖w‖) by ring]
  gcongr <;> apply hv

lemma tensor_left [DecidableEq B] (M : Mat L) (v : L × B → ℂ) :
    star v ⬝ᵥ ((M ⊗ₖ (1 : Mat B)) *ᵥ v) =
      ∑ b, star (fun i => v (i,b)) ⬝ᵥ (M *ᵥ (fun i => v (i,b))) := by
  simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type,Matrix.mulVec,kronecker_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact Finset.sum_comm

lemma tensor_right [DecidableEq L] (M : Mat B) (v : L × B → ℂ) :
    star v ⬝ᵥ (((1 : Mat L) ⊗ₖ M) *ᵥ v) =
      ∑ a, star (fun i => v (a,i)) ⬝ᵥ (M *ᵥ (fun i => v (a,i))) := by
  simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type,Matrix.mulVec,kronecker_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem Ceiling.prod [DecidableEq L] [DecidableEq B] {M : Mat L} {N : Mat B} {c e : ℝ}
    (h : Ceiling M c) (k : Ceiling N e) :
    Ceiling ((M ⊗ₖ (1 : Mat B)) + ((1 : Mat L) ⊗ₖ N)) (c+e) := by
  intro v
  rw [add_mulVec,dotProduct_add,Complex.add_re,add_mul,tensor_left,tensor_right]
  apply add_le_add
  · have hv := tensor_left (1 : Mat L) v
    rw [one_kronecker_one,one_mulVec] at hv
    simp only [one_mulVec] at hv
    rw [hv,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun _ _ => h _)
  · have hv := tensor_right (1 : Mat B) v
    rw [one_kronecker_one,one_mulVec] at hv
    simp only [one_mulVec] at hv
    rw [hv,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun _ _ => k _)

section Cost
variable {I : Type} [Fintype I] {X : System} {f : Family X L} {M : Mat L}
  {c : ℝ}

omit [Fintype B] in
lemma prep_energy (h : ∀ i j, HasEnergy X (f i j) (M i j))
    (U : Matrix L B ℂ) (a b : B) :
    HasEnergy X (prepare U f a b) ((Uᴴ * M * U) a b) := by
  have ht : HasEnergy X (prepare U f a b)
      (∑ i, ∑ j, star (U i a) * U j b * M i j) :=
    HasEnergy.sum (fun i => HasEnergy.sum (fun j => (h i j).scale _))
  have he := congrArg (fun N : Mat B => N a b)
    (prepare_eval U (fun i j _ => M i j : Family X L) (0 : X.V))
  exact Eq.mp (congrArg (HasEnergy X (prepare U f a b)) he) ht

def encode (U : I → Matrix L B ℂ) (f : Family X L) : Family X B :=
  fun i j x => ∑ a, prepare (U a) f i j x

omit [Fintype B] in
theorem encode_normal (h : Normal X f) (U : I → Matrix L B ℂ) :
    Normal X (encode U f) := Normal.sum (fun i => h.prepare (U i))

omit [Fintype B] in
lemma encode_energy (h : ∀ i j, HasEnergy X (f i j) (M i j))
    (U : I → Matrix L B ℂ) (a b : B) :
    HasEnergy X (encode U f a b) (∑ i, ((U i)ᴴ * M * U i) a b) :=
  HasEnergy.sum (fun i => prep_energy h (U i) a b)

omit [Fintype B] in
lemma encode_zero [DecidableEq L] [DecidableEq B] (h : ∀ i j, f i j 0 = (1 : Mat L) i j)
    {U : I → Matrix L B ℂ} (hu : ∑ i, (U i)ᴴ * U i = 1) (a b : B) :
    encode U f a b 0 = (1 : Mat B) a b := by
  rw [← hu,Matrix.sum_apply,encode]
  apply Finset.sum_congr rfl
  intro i _
  have he : Matrix.of (fun a b => f a b 0) = (1 : Mat L) := Matrix.ext h
  have hs := prepare_eval (U i) f 0
  rw [he,Matrix.mul_one] at hs
  exact congrArg (fun m : Mat B => m a b) hs

theorem Ceiling.encode [DecidableEq B] (h : Ceiling M c)
    {U : I → Matrix L B ℂ} (hu : ∑ i, (U i)ᴴ * U i = 1) :
    Ceiling (∑ i, (U i)ᴴ * M * U i) c := by
  intro v
  have ht : star v ⬝ᵥ v = ∑ i, star (U i *ᵥ v) ⬝ᵥ (U i *ᵥ v) := by
    calc
      _ = star v ⬝ᵥ ((∑ i, (U i)ᴴ * U i) *ᵥ v) := by rw [hu,one_mulVec]
      _ = _ := by
        simp only [sum_mulVec,dotProduct_sum,← mulVec_mulVec,star_mulVec,
          dotProduct_mulVec]
  rw [sum_mulVec,dotProduct_sum,ht,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [star_mulVec,← mulVec_mulVec,dotProduct_mulVec] using h (U i *ᵥ v)

theorem Ceiling.diagonal [DecidableEq L] (h : Ceiling M c) (i : L) : (M i i).re ≤ c := by
  simpa using h (Pi.single i 1)

lemma encode_budget {d : ℕ} (hm : ∀ i j, HasEnergy X (f i j) (M i j))
    (h : Ceiling M c) {U : I → Matrix L (Fin d) ℂ}
    (hu : ∑ i, (U i)ᴴ * U i = 1) {e : ℝ} (he : c ≤ e) :
    Within X (fun i => encode U f i i) e := by
  refine ⟨_,HasEnergy.sum (fun i => encode_energy hm U i i),?_⟩
  rw [Complex.re_sum]
  have hv (i : Fin d) : (∑ j, ((U j)ᴴ * M * U j) i i).re ≤ e := by
    rw [← Matrix.sum_apply]
    exact ((h.encode hu).diagonal i).trans he
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i))

end Cost
end GaussianActivation.Boson
end
