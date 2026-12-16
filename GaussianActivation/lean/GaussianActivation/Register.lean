module

public import GaussianActivation.CoherentInput

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

variable {A B I J L R : Type} [Fintype I] [Fintype J] [Fintype R]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

def phaseWeight (d : B →ₗ[ℝ] ℝ) (x : R → B) (c : R → ℂ) (i : R) :=
  c i * Complex.exp (-(d (x i) : ℂ)*Complex.I)

omit [Fintype R] in
lemma weight_gram (d : B →ₗ[ℝ] ℝ) (x : R → B) (c : R → ℂ) (i j : R) :
    star (phaseWeight d x c i) * phaseWeight d x c j =
      star (c i)*c j * Complex.exp (-(d (x j-x i) : ℂ)*Complex.I) := by
  simp only [phaseWeight,Complex.star_def,map_mul,← Complex.exp_conj,map_neg,Complex.conj_I,
    Complex.conj_ofReal,map_sub,Complex.ofReal_sub]
  rw [mul_mul_mul_comm,← Complex.exp_add]
  congr 2
  ring

def controlRead (Y : System) (x : R → Y.V) (c : R → ℂ) :
    (Y.V → ℂ) →ₗ[ℂ] Mat R where
  toFun f := Matrix.of fun i j => star (c i)*c j * (Y.phase (x i) (x j) * f (x j-x i))
  map_add' f g := by
    ext
    simp [mul_add]
  map_smul' r f := by
    ext
    simp [mul_left_comm]

def register (Y : System) (x : R → Y.V) (c : R → ℂ) (hc : ∑ k, star (c k)*c k = 1) :
    Decoder Y R where
  read := controlRead Y x c
  tp f := by
    change (∑ i, star (c i)*c i * (Y.phase (x i) (x i) * f (x i-x i))) = _
    simp only [Y.diag,one_mul,sub_self,← Finset.sum_mul,hc]
  cp {Z} {L} f hf := by
    refine ⟨fun i j => continuous_const.mul (continuous_const.mul
      ((hf.cont i.1 j.1).comp (continuous_id.prodMk continuous_const))),?_⟩
    intro T _ a w
    convert psd_weight (hf.pos (fun i => (a i).1) (fun i => (w i,x (a i).2)))
      (fun i => c (a i).2) using 1
    ext i j
    change Z.phase (w i) (w j) * (star (c (a i).2)*c (a j).2 *
      (Y.phase (x (a i).2) (x (a j).2) *
        f (a i).1 (a j).1 (w j-w i,x (a j).2-x (a i).2))) =
      star (c (a i).2)*c (a j).2 * ((Z.phase (w i) (w j) *
        Y.phase (x (a i).2) (x (a j).2)) *
        f (a i).1 (a j).1 (w j-w i,x (a j).2-x (a i).2))
    ring

variable (N : Gaussian A B) (e : I → A) (u : J → B) (a : L → A) (x : R → B)
    (c : R → ℂ) (hc : ∑ k, star (c k)*c k = 1)

def readWeyl (d : B →ₗ[ℝ] ℝ) (hc : ∑ k, star (c k)*c k = 1) :=
  register (modes u) x (phaseWeight d x c) (by simp only [weight_gram,sub_self,map_zero,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one,hc])

lemma ctrl_value (v w : A) (p q : B) :
    Complex.exp (-(N.d (q-p) : ℂ)*Complex.I) * ((modes u).phase p q *
      (channel N e u).act (coherentIn (A := A) v w) (q-p)) =
        ctrl N.M N.C v w p q := by
  rw [action,phase_eq N u]
  simp only [coherentIn,coh,moment,Form.corr,ctrl,skew,Form.delta,← Complex.exp_add]
  congr 1
  rw [show N.Y (q-p) (q-p) = N.C (q-p) (q-p) -
      (Form.vacuum A) (N.M (q-p)) (N.M (q-p)) from
    by rw [N.C_diag]; exact (add_sub_cancel_right _ _).symm]
  simp only [Form.sub,Form.sub_right,map_sub]
  ring

theorem register_gram (hc : ∑ k, star (c k)*c k = 1) :
    (readWeyl u x c N.d hc).output
      ((channel N e u).run (fun i j => coherentIn (A := A) (a i) (a j))) =
      control N.M N.C a x c := by
  ext ⟨i,b⟩ ⟨j,k⟩
  change star (phaseWeight N.d x c b) * phaseWeight N.d x c k *
    ((modes u).phase (x b) (x k) *
     (channel N e u).act (coherentIn (A := A) (a i) (a j)) (x k-x b)) = _
  rw [weight_gram,mul_assoc,ctrl_value]
  rfl

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Matrix

variable {X Y : System} {A B L : Type} [Fintype B] [Fintype L]

theorem Decoder.prepare_choi (R : Decoder Y B) (N : Wire X Y)
    (f : Family X L) (U : Matrix L A ℂ) :
    R.output (N.run (prepare U f)) = prep U (R.output (N.run f)) := by
  ext ⟨a,b⟩ ⟨d,e⟩
  have he : prepare U f a d = ∑ i, ∑ j, (star (U i a) * U j d) • f i j := by
    funext x
    simp only [prepare,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  change evalRead N R b e (prepare U f a d) = _
  rw [he,prep_apply]
  simp only [map_sum,map_smul,smul_eq_mul,Decoder.output,of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm]
  rfl

lemma prepare_zero {G : Mat L} (F : Frame G) {f : Family X L} (h : ∀ i j, f i j 0 = G i j)
    (i j : F.Idx) : prepare F.Y f i j 0 = (1 : Mat F.Idx) i j := by
  have hm := prepare_eval F.Y f 0
  rw [show Matrix.of (fun i j => f i j 0) = G from Matrix.ext h,F.norm_Y] at hm
  exact congrArg (fun M : Mat F.Idx => M i j) hm

theorem implement_frame {G : Mat L} (F : Frame G) {N : Wire X Y}
    {f : Family X L} (h : Normal X f) (h0 : ∀ i j, f i j 0 = G i j)
    {A : Mat L} (ha : ∀ i j, HasEnergy X (f i j) (A i j))
    [DecidableEq L] [DecidableEq B] [Nonempty F.Idx]
    {M : Mat (L × B)} (W : Readout F M) (R : Decoder Y B)
    (hr : R.output (N.run f) = M) : Gate N W.device (F.cost A) := by
  refine ⟨_,_,R,h.prepare F.Y,prepare_zero F h0,prep_energy ha F.Y,ceiling_allowance _,?_⟩
  rw [Decoder.prepare_choi,hr]
  exact W.choi_spec.symm

end GaussianActivation.Boson

namespace GaussianActivation.Boson
variable {A B I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

set_option maxHeartbeats 600000 in
theorem ordinary (N : Gaussian A B) (e : OrthonormalBasis I ℂ A) (u : J → B) :
    Implements (channel N e u) N.alphabet := by
  rintro _ _ ⟨a,x,c,hc,F,W⟩
  apply implement_frame F (coherentIn_normal e a) _ (A := inputEnergy a)
    _ W (readWeyl u x c N.d hc) (register_gram N e u a x c hc)
  · exact fun i j => coherentIn_zero _ _
  · exact fun i j => coherentIn_energy _ _ _

end GaussianActivation.Boson
end
