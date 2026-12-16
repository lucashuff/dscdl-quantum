module

public import GaussianActivation.Purification

@[expose] public section
noncomputable section
namespace GaussianActivation.WaveSpace
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {B F G : Type} [Fintype B] [DecidableEq B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def ON (b : B → Scalar) : Prop := ∀ i j, ⟪b i,b j⟫_ℂ = (1 : Mat B) i j

/-- Failure branch of the finite projection, retained in the environment. -/
def discard (b : B → Scalar) : Vec F →L[ℂ] Vec F :=
  ContinuousLinearMap.id ℂ _ -
    ∑ i, (includeAt F (b i)).comp (select (b i))

omit [DecidableEq B] in
lemma discard_eq (b : B → Scalar) (v : Vec F) :
    discard b v = v - ∑ i, pair (b i) (select (b i) v) := by
  simp only [discard,_root_.sub_apply,ContinuousLinearMap.id_apply,
    _root_.sum_apply,ContinuousLinearMap.comp_apply]
  rfl

lemma discard_select {b : B → Scalar} (hb : ON b) (i : B) (v : Vec F) :
    select (b i) (discard b v) = 0 := by
  simp [discard_eq,map_sum,select_pair,hb i,Matrix.one_apply,ite_smul]

lemma discard_ip {b : B → Scalar} (hb : ON b) (v w : Vec F) :
    ⟪discard b v,discard b w⟫_ℂ =
      ⟪v,w⟫_ℂ - ∑ i, ⟪select (b i) v,select (b i) w⟫_ℂ := by
  rw [discard_eq b v,inner_sub_left,sum_inner]
  simp only [← select_ip,discard_select hb,inner_zero_right,Finset.sum_const_zero,sub_zero]
  rw [discard_eq,inner_sub_right,inner_sum]
  simp only [← ip_select]

theorem split_ip {b : B → Scalar} (hb : ON b) (v w : Vec F) :
    ⟪discard b v,discard b w⟫_ℂ +
      ∑ i, ⟪select (b i) v,select (b i) w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [discard_ip hb,sub_add_cancel]

omit [DecidableEq B] in
theorem discard_lift (b : B → Scalar) (T : F →L[ℂ] G) (v : Vec F) :
    discard b (T.compLp v) = T.compLp (discard b v) := by
  apply select_ext
  intro a
  simp only [discard_eq,select_lift,map_sub,map_sum,select_pair,map_smul]

omit [DecidableEq B] [CompleteSpace F] [CompleteSpace G] in
theorem lift_sum (U : G →L[ℂ] G) (T : B → G →L[ℂ] F)
    (hp : ∀ v w, ⟪U v,U w⟫_ℂ + ∑ i, ⟪T i v,T i w⟫_ℂ = ⟪v,w⟫_ℂ)
    (v w : Vec G) :
    ⟪U.compLp v,U.compLp w⟫_ℂ +
      ∑ i, ⟪(T i).compLp v,(T i).compLp w⟫_ℂ = ⟪v,w⟫_ℂ := by
  have hi (i : B) := L2.integrable_inner (𝕜 := ℂ)
    ((T i).compLp v) ((T i).compLp w)
  have hj := L2.integrable_inner (𝕜 := ℂ)
    (U.compLp v) (U.compLp w)
  have hv : ∀ᵐ x, ∀ i, (T i).compLp v x = T i (v x) :=
    ae_all_iff.mpr (fun i => (T i).coeFn_compLp v)
  have hw : ∀ᵐ x, ∀ i, (T i).compLp w x = T i (w x) :=
    ae_all_iff.mpr (fun i => (T i).coeFn_compLp w)
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => hi i),
    ← integral_add hj (integrable_finsetSum _ (fun i _ => hi i))]
  apply integral_congr_ae
  filter_upwards [hv,hw,U.coeFn_compLp v,
    U.coeFn_compLp w] with x hx hy hx' hy'
  simpa only [hx,hy,hx',hy'] using hp (v x) (w x)

set_option maxHeartbeats 900000 in
theorem split_lift {b : B → Scalar} (hb : ON b) (v w : Vec (Vec F)) :
    ⟪(discard b).compLp v,(discard b).compLp w⟫_ℂ +
      ∑ i, ⟪(select (b i)).compLp v,(select (b i)).compLp w⟫_ℂ = ⟪v,w⟫_ℂ :=
  lift_sum (F := F) (G := Vec F) (discard b) (fun i => select (b i)) (split_ip (F := F) hb) v w

end GaussianActivation.WaveSpace
end
