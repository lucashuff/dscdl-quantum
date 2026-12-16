module

public import GaussianActivation.PhysicalZero

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Filter Matrix
open scoped Topology ComplexConjugate InnerProductSpace

lemma slope_exp (a : ℂ) :
    Tendsto (fun t : ℝ => (Complex.exp ((t:ℂ)*a)-1)/(t:ℂ)) (𝓝[>] 0) (𝓝 a) := by
  have hd := ((hasDerivAt_id' (0:ℂ)).mul_const a).cexp.tendsto_slope_zero
  have h0 : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Complex.ofReal_ne_zero.mpr ht.ne'
  simpa only [Function.comp_def,zero_add,zero_mul,mul_zero,Complex.exp_zero,one_mul,mul_one,
    smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.comp h0

lemma slope_square :
    Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow 2)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact pow_pos ht 2

def gaussianLine (g l q : ℂ) (t : ℝ) :=
  g * Complex.exp ((t:ℂ)*l - (t:ℂ)^2*q/2)

def difference (f : ℝ → ℂ) (x : ℂ) (t : ℝ) :=
  ((2*x - f t - f (-t))/(t:ℂ)^2 - x)/4

lemma difference_id (g l q : ℂ) {t : ℝ} (h : 0 < t) :
    difference (gaussianLine g l q) g t =
      g * ((-2)*((Complex.exp (((t^2:ℝ):ℂ)*(-q/2))-1) / ((t^2:ℝ):ℂ)) +
        Complex.exp (((t^2:ℝ):ℂ)*(-q/2)) * ((Complex.exp ((t:ℂ)*l)-1)/(t:ℂ)) *
          ((Complex.exp ((t:ℂ)*(-l))-1)/(t:ℂ)) - 1)/4 := by
  have ht : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  have he : Complex.exp ((t:ℂ)*l) * Complex.exp (-((t:ℂ)*l)) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  simp only [difference,gaussianLine,Complex.ofReal_neg,Complex.ofReal_pow,
    neg_sq,neg_mul,mul_neg,mul_div_assoc',sub_eq_add_neg,Complex.exp_add]
  field_simp
  ring_nf
  linear_combination -(g*Complex.exp ((t:ℂ)^2*q*(-1/2)))*he

lemma line_limit (g l q : ℂ) :
    Tendsto (difference (gaussianLine g l q) g) (𝓝[>] 0)
      (𝓝 (g * (q-l^2-1)/4)) := by
  have hc : Tendsto (fun t : ℝ => Complex.exp (((t^2:ℝ):ℂ)*(-q/2))) (𝓝[>] 0) (𝓝 1) := by
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (slope_square.mono_right nhdsWithin_le_nhds)
    simpa using ((ht.mul_const (-q/2)).cexp)
  have hd := (((((slope_exp (-q/2)).comp slope_square).const_mul (-2)).add
    ((hc.mul (slope_exp l)).mul (slope_exp (-l)))).sub_const 1).const_mul g
  rw [show g * (q-l^2-1)/4 = g * (-2 * (-q/2) + 1*l*(-l) - 1)/4 by ring]
  refine (hd.div_const 4).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (difference_id g l q ht).symm

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Filter Matrix
open scoped Topology ComplexConjugate InnerProductSpace Kronecker

variable {X Y : System} {f g : X.V → ℂ} {a b : ℂ}

theorem HasEnergy.unique (h : HasEnergy X f a) (k : HasEnergy X f b) : a = b :=
  tendsto_nhds_unique h k

theorem HasEnergy.scale (h : HasEnergy X f a) (r : ℂ) :
    HasEnergy X (fun x => r * f x) (r*a) := by
  unfold HasEnergy at *
  convert h.const_mul r using 1
  funext t
  rw [photon,photon,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem HasEnergy.sum {I : Type} [Fintype I] {F : I → X.V → ℂ} {z : I → ℂ}
    (h : ∀ i, HasEnergy X (F i) (z i)) :
    HasEnergy X (fun x => ∑ i, F i x) (∑ i, z i) := by
  unfold HasEnergy at *
  convert tendsto_finsetSum _ (fun i _ => h i) using 1
  funext t
  simp only [photon,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_comm

theorem HasEnergy.prod {g : Y.V → ℂ} (h : HasEnergy X f a) (k : HasEnergy Y g b) :
    HasEnergy (X.prod Y) (fun p => f p.1 * g p.2) (a*g 0 + f 0*b) := by
  unfold HasEnergy at *
  convert (h.mul_const (g 0)).add (k.const_mul (f 0)) using 1
  funext t
  have hs (u : (X.prod Y).Axis → ℂ) : ∑ i, u i =
      (∑ i : X.Axis, u (Sum.inl i)) + (∑ i : Y.Axis, u (Sum.inr i)) :=
    Fintype.sum_sum_type (fun i : X.Axis ⊕ Y.Axis => u i)
  rw [photon,photon,photon,hs,Finset.sum_mul,Finset.mul_sum]
  change (∑ i : X.Axis, ((2 * (f 0*g 0) - f (X.line i t)*g 0 - f (X.line i (-t))*g 0) /
    (t:ℂ)^2 - f 0*g 0)/4) + (∑ i : Y.Axis,
      ((2 * (f 0*g 0) - f 0*g (Y.line i t) - f 0*g (Y.line i (-t))) /
      (t:ℂ)^2 - f 0*g 0)/4) = _
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem energy_gaussian {g : ℂ} {l q : X.Axis → ℂ}
    (h0 : f 0 = g)
    (he : ∀ i, (fun t => f (X.line i t)) = gaussianLine g (l i) (q i)) :
    HasEnergy X f (∑ i, g * (q i - l i ^ 2 - 1) / 4) := by
  unfold HasEnergy photon
  apply tendsto_finsetSum
  intro i _
  change Tendsto (difference (fun t => f (X.line i t)) (f 0)) _ _
  rw [he,h0]
  exact line_limit _ _ _

end GaussianActivation.Boson
end
