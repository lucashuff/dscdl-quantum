module

public import GaussianActivationFull.WeylProbes

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)
    {T : Channel (standard e).Space (standard u).Space}


omit [FiniteDimensional ℝ B] in
lemma odd_slope (C F : Form B) (x y : B) :
    Tendsto (fun t : ℝ => ((4*t:ℝ)⁻¹:ℝ) • oddKernel C F (Real.sqrt t • x) (Real.sqrt t • y))
      (𝓝[>] 0) (𝓝 (F x y)) := by
  let a := F x y - C x x/2 - C y y/2
  let b := -F x y - C x x/2 - C y y/2
  have h := ((slope_exp a).sub (slope_exp b)).div_const 2
  rw [show (a-b)/2 = F x y by unfold a b; ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hr : (Real.sqrt t:ℂ) * (Real.sqrt t:ℂ) = (t:ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt ht.le]
  simp only [oddKernel,Form.smul,Form.smul_right,← mul_assoc,hr,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show (t:ℂ)*a = (t:ℂ)*F x y - t*C x x/2 - t*C y y/2 by unfold a; ring,
      show (t:ℂ)*b = -((t:ℂ)*F x y) - t*C x x/2 - t*C y y/2 by unfold b; ring]
  ring

omit [FiniteDimensional ℝ B] [Fintype L] in
lemma sample_limit (C F : Form B) (f : L → B) :
    Tendsto (fun t : ℝ => (4*t)⁻¹ • samples C F (fun i => Real.sqrt t • f i))
      (𝓝[>] 0) (𝓝 (Matrix.of fun i j => F (f i) (f j))) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => odd_slope C F (f i) (f j)

omit [FiniteDimensional ℝ A] in
theorem breaking_tangent (h : IsAction (standard e) (standard u) (channel N e u) T.T)
    (hc : N.CP) (hb : EntanglementBreaking T) (f : L → B) :
    Cut (Matrix.of fun i j => N.G (f i) (f j)) (Matrix.of fun i j => N.C (f i) (f j)) := by
  have h₁ := sample_limit N.C N.C f
  have h₂ := sample_limit N.C N.V f
  refine cut_closed.mem_of_tendsto ((h₁.sub h₂).prodMk_nhds h₁) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have he := (eb_probes N e u h hc hb (fun i => Real.sqrt t • f i)).scale
    (show 0 ≤ (4*t)⁻¹ by positivity)
  rw [smul_sub] at he
  exact he

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)
    {T : Channel (standard e).Space (standard u).Space}


omit [FiniteDimensional ℝ B] in
lemma extend_positive (a : Module.Basis L ℝ B) {M : Mat L} (h : M.PosSemidef) :
    ∃ D : Form B, D.Positive ∧ ∀ i j : L, D (a i) (a j) = M i j := by
  obtain ⟨X,hX⟩ := factor h
  let v (i : L) : Ket L := WithLp.toLp 2 (fun k => X k i)
  refine ⟨_,(Form.vacuum_positive (Ket L)).pull (a.constr ℝ v),fun i j => ?_⟩
  rw [Form.pull_apply,a.constr_basis,a.constr_basis,hX]
  change ⟪v i,v j⟫_ℂ = _
  rw [ip_eq]
  rfl

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem noise_splitting (a : Module.Basis L ℝ B)
    (h : Cut (Matrix.of fun i j => N.G (a i) (a j))
      (Matrix.of fun i j => N.C (a i) (a j))) : N.EB := by
  obtain ⟨P,hp,hq,hi⟩ := h
  obtain ⟨D,hd,he⟩ := extend_positive a hp
  obtain ⟨R,hr,hf⟩ := extend_positive a hq
  have hc : N.C.imLin = D.imLin := by
    apply a.ext
    intro i
    apply a.ext
    intro j
    change (N.C (a i) (a j)).im = (D (a i) (a j)).im
    rw [he,hi]; rfl
  have hv : N.V.imLin = -R.imLin := by
    apply a.ext
    intro i
    apply a.ext
    intro j
    change (N.V (a i) (a j)).im = -(R (a i) (a j)).im
    rw [hf,Matrix.sub_apply,Complex.sub_im,hi,of_apply,of_apply,N.G_im,N.C_im]
    ring
  refine ⟨D.reLin,R.reLin,?_,⟨D.re_comm,?_⟩,⟨R.re_comm,?_⟩⟩
  · apply a.ext
    intro i
    apply a.ext
    intro j
    change (N.Y (a i) (a j)).re = (D (a i) (a j)).re + (R (a i) (a j)).re
    rw [he,hf,Matrix.sub_apply,of_apply,Complex.sub_re,N.G_re]
    ring
  · rw [hc]
    exact hd
  · rw [hv]
    intro x y
    change 2*(-(R x y).im) ≤ (R x x).re + (R y y).re
    rw [← R.im_swap,add_comm]
    exact hr y x

/-- The Gaussian noise-splitting criterion in vacuum-I units, for the
closed-convex-hull definition with arbitrary Hilbert reference systems. -/
theorem entanglement_breaking_iff
    (h : IsAction (standard e) (standard u) (channel N e u) T.T) :
    EntanglementBreaking T ↔ N.EB := by
  have hc := (cp_iff_physical N e u).mpr ⟨T,h⟩
  exact ⟨fun hb => noise_splitting N (Module.finBasis ℝ B)
    (breaking_tangent N e u h hc hb _),split_breaking N e u h hc⟩

end GaussianActivation.Oscillator

end
