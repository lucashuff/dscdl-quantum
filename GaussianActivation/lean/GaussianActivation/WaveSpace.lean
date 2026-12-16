module

public import GaussianActivation.JointWave

@[expose] public section
noncomputable section
namespace GaussianActivation.WaveSpace
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

abbrev Vec (F : Type) [NormedAddCommGroup F] := Lp F 2 (volume : Measure Point)
abbrev Scalar := Vec ℂ

variable {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def pair (a : Scalar) (v : F) : Vec F :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLp a

lemma pair_ae (a : Scalar) (v : F) : ∀ᵐ x, pair a v x = a x • v :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp a

lemma ip {f g : Point → F} {u v : Vec F}
    (hu : ∀ᵐ x, u x = f x) (hv : ∀ᵐ x, v x = g x) :
    ⟪u,v⟫_ℂ = ∫ x, ⟪f x,g x⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy using by rw [hx,hy]

lemma pair_ip (a b : Scalar) (u v : F) :
    ⟪pair a u,pair b v⟫_ℂ = ⟪a,b⟫_ℂ * ⟪u,v⟫_ℂ := by
  rw [ip (pair_ae a u) (pair_ae b v),MeasureTheory.L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

lemma pair_norm (a : Scalar) (x : F) : ‖pair a x‖ = ‖a‖ * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  apply Complex.ofReal_injective
  rw [mul_pow,Complex.ofReal_mul,← ip_square,← ip_square,← ip_square,pair_ip]

def includeAt (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (a : Scalar) :
    F →L[ℂ] Vec F :=
  LinearMap.mkContinuous
    { toFun := pair a
      map_add' u v := by
        apply Lp.ext
        filter_upwards [pair_ae a (u+v),Lp.coeFn_add (pair a u) (pair a v),
          pair_ae a u,pair_ae a v] with x hu he h1 h2
        rw [hu,he,Pi.add_apply,h1,h2,smul_add]
      map_smul' c v := by
        apply Lp.ext
        filter_upwards [pair_ae a (c • v),Lp.coeFn_smul c (pair a v),pair_ae a v]
          with x hx he hv
        rw [hx,RingHom.id_apply,he,Pi.smul_apply,hv,smul_comm] }
    ‖a‖ (fun x => (pair_norm a x).le)

variable [CompleteSpace F]

def select (a : Scalar) : Vec F →L[ℂ] F := ContinuousLinearMap.adjoint (includeAt F a)

lemma select_ip (a : Scalar) (u : F) (v : Vec F) :
    ⟪u,select a v⟫_ℂ = ⟪pair a u,v⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (includeAt F a) u v

lemma ip_select (a : Scalar) (v : Vec F) (u : F) :
    ⟪select a v,u⟫_ℂ = ⟪v,pair a u⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (includeAt F a) u v

lemma select_pair (a b : Scalar) (v : F) : select a (pair b v) = ⟪a,b⟫_ℂ • v := by
  apply ext_inner_left ℂ
  intro u
  rw [select_ip,pair_ip,inner_smul_right]

end GaussianActivation.WaveSpace

namespace GaussianActivation.WaveSpace
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma select_lift (T : F →L[ℂ] G) (a : Scalar) (v : Vec F) :
    select a (T.compLp v) = T (select a v) := by
  apply ext_inner_left ℂ
  intro u
  rw [select_ip,← ContinuousLinearMap.adjoint_inner_left T,select_ip]
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pair_ae a u,pair_ae a (ContinuousLinearMap.adjoint T u),T.coeFn_compLp v]
    with x h1 h2 ht
  rw [h1,h2,ht,inner_smul_left,inner_smul_left,ContinuousLinearMap.adjoint_inner_left]

lemma select_eq (a : Scalar) (v : Vec F) (u : F) :
    ⟪u,select a v⟫_ℂ = ∫ x, conj (a x) * ⟪u,v x⟫_ℂ := by
  rw [select_ip,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pair_ae a u] with x hx using by rw [hx,inner_smul_left]

lemma select_eq' (a : Scalar) (v : Vec F) (u : F) :
    ⟪select a v,u⟫_ℂ = ∫ x, a x * ⟪v x,u⟫_ℂ := by
  rw [ip_select,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pair_ae a u] with x hx using by rw [hx,inner_smul_right]

lemma select_ext {u v : Vec F}
    (h : ∀ a : Scalar, select a u = select a v) : u = v := by
  obtain ⟨t,⟨s,hs,hd⟩,ha⟩ := ((Lp.aestronglyMeasurable u).sub
    (Lp.aestronglyMeasurable v)).isSeparable_ae_range
  have hz (w : F) : ∀ᵐ x, ⟪w,u x⟫_ℂ = ⟪w,v x⟫_ℂ := by
    let T := innerSL ℂ w
    have he : T.compLp u = T.compLp v := by
      apply ext_inner_left ℂ
      intro a
      have hh := congrArg (fun z => ⟪w,z⟫_ℂ) (h a)
      simp only [select_eq] at hh
      rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
      refine Eq.trans ?_ (hh.trans ?_)
      · apply integral_congr_ae
        filter_upwards [T.coeFn_compLp u] with x hx
        rw [RCLike.inner_apply,hx,mul_comm]
        rfl
      · apply integral_congr_ae
        filter_upwards [T.coeFn_compLp v] with x hx
        rw [RCLike.inner_apply,hx,mul_comm]
        rfl
    filter_upwards [T.coeFn_compLp u,T.coeFn_compLp v] with x h1 h2
    rw [he] at h1
    exact h1.symm.trans h2
  apply Lp.ext
  filter_upwards [(ae_ball_iff hs).mpr (fun w _ => hz w),ha] with x hx ht
  have he : closure s ⊆ {w : F | ⟪w,u x⟫_ℂ = ⟪w,v x⟫_ℂ} :=
    closure_minimal (fun w hw => hx w hw) (isClosed_eq (by fun_prop) (by fun_prop))
  have hh : ⟪u x - v x,u x⟫_ℂ = ⟪u x - v x,v x⟫_ℂ := he (hd ht)
  have hh' : ⟪u x - v x,u x - v x⟫_ℂ = 0 := by rw [inner_sub_right,hh,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh')

end GaussianActivation.WaveSpace
end
