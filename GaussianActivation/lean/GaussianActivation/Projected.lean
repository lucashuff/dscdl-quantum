module

public import GaussianActivation.MatrixUnit

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Receiver
open MeasureTheory Fixed
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {L F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Input (f : L → L → Phase → ℂ) : Prop where
  cont : ∀ i j, Continuous (f i j)
  pos : PositiveKernel (fun p q : L × Phase => cocycle p.2 q.2 * f p.1 q.1 (q.2-p.2))

def IsGram (f : L → L → Phase → ℂ) (v : L → Phase → F) :=
  ∀ i j x y, ⟪v i x,v j y⟫_ℂ = cocycle x y * f i j (y-x)

variable {f : L → L → Phase → ℂ} {v : L → Phase → F}

theorem Input.gram (h : Input f) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
      (_ : CompleteSpace F) (v : L → Phase → F), IsGram f v := by
  obtain ⟨G,m,n,e,w,hw⟩ := PositiveKernel.features
    (g := fun p q : L × Phase => cocycle p.2 q.2 * f p.1 q.1 (q.2-p.2)) h.pos
  exact ⟨G,m,n,e,fun i x => w (i,x),fun i j x y => hw (i,x) (j,y)⟩

lemma IsGram.const_norm (h : IsGram f v) (i : L) (x : Phase) : ‖v i x‖ = ‖v i 0‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [ip_square,Complex.ofReal_inj] using
    (show ⟪v i x,v i x⟫_ℂ = ⟪v i 0,v i 0⟫_ℂ from by
      simp only [h i i,cocycle_self,sub_self])

lemma IsGram.cont (h : IsGram f v) (hp : Input f) (i : L) : Continuous (v i) := by
  apply Schmidt.continuous_of_kernel
  simp only [h i i]
  exact cocycle_cont.mul ((hp.cont i i).comp (continuous_snd.sub continuous_fst))

theorem Input.bounded (h : Input f) (i j : L) : ∃ C, ∀ x, ‖f i j x‖ ≤ C := by
  obtain ⟨G,_,_,_,w,hw⟩ := h.gram
  refine ⟨‖w i 0‖ * ‖w j 0‖, fun x => ?_⟩
  simpa only [hw i j,sub_zero,norm_mul,cocycle_norm,one_mul,hw.const_norm j] using
    norm_inner_le_norm (𝕜 := ℂ) (w i 0) (w j x)

def projected (v : L → Phase → F) (i : L) (a b : Point) : F :=
  normalizer • ∫ x, weight a b x • v i (x+move a b)

lemma IsGram.integrable (h : IsGram f v) (hp : Input f) (i : L) (a b : Point) :
    Integrable (fun x => weight a b x • v i (x+move a b)) := by
  refine (base_integrable.mul_const ‖v i 0‖).mono'
    ((weight_cont a b).smul ((h.cont hp i).comp (continuous_id.add continuous_const))).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [norm_smul,weight_norm,h.const_norm]

variable [CompleteSpace F]

lemma integral_first {g : Phase → F} (hg : Integrable g) (v : F) :
    (∫ x, ⟪g x,v⟫_ℂ) = ⟪∫ x, g x,v⟫_ℂ := by
  simp_rw [← inner_conj_symm (𝕜 := ℂ) (g _) v]
  rw [integral_conj,integral_inner hg,inner_conj_symm]

lemma IsGram.mixed (h : IsGram f v) (hp : Input f) (i j : L) (a b : Point) :
    ⟪v i 0,projected v j a b⟫_ℂ = unitValue a b (f i j) := by
  rw [projected,inner_smul_right,← integral_inner (h.integrable hp j a b)]
  simp only [inner_smul_right,h i j,cocycle_zero,sub_zero,one_mul,unitValue]

lemma IsGram.project (h : IsGram f v) (hp : Input f) (i j : L) (a b c d : Point) :
    ⟪projected v i a b,projected v j c d⟫_ℂ = (coherent a c:ℂ) * unitValue b d (f i j) := by
  rw [projected,projected,inner_smul_left,inner_smul_right,normalizer_conj,
    ← mul_assoc,← integral_first (h.integrable hp i a b)]
  rw [← matrix_unit a b c d (hp.cont i j) (hp.bounded i j)]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [← integral_inner (h.integrable hp j c d)]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  dsimp only
  rw [inner_smul_left,inner_smul_right,h i j,sandwich]
  ring

end GaussianActivation.Boson.Receiver
end
