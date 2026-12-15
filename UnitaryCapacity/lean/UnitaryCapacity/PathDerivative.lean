module

public import UnitaryCapacity.Polarized

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Differentiation of the local path. The test derivative splits
into sign projections and the pointwise remainders. Differentiating
the diagonal powers cancels all of the projections. -/
namespace UnitaryCapacity.PathDerivative
open PauliData Pauli UnitaryCapacity.Path Walsh FourierBlocks Polarized
open scoped ComplexOrder

theorem inverse (m : ℝ → ℝ) (t b : ℝ) (hp : 0 < m b) (hd : HasDerivAt m t b) :
    HasDerivAt (fun a => (Real.sqrt (m a))⁻¹) (-t/2*((Real.sqrt (m b))⁻¹)^3) b := by
  have hx := Real.sqrt_pos.mpr hp
  convert! ((hd.sqrt hp.ne').inv hx.ne') using 1
  field_simp

theorem split_error {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let h := (Real.sqrt x)⁻¹
    let g := (Real.sqrt y)⁻¹
    (h-g)/2+Binary.rem h g = -((x-y)/4)*h^3 := by
  intro h g
  rw [← Binary.rem_id (inv_pos.mpr (Real.sqrt_pos.mpr hy))]
  unfold h
  have ha := Real.sqrt_pos.mpr hx
  have hb := Real.sqrt_pos.mpr hy
  rw [inv_pow (Real.sqrt y),Real.sq_sqrt hy.le]
  field_simp
  linarith only [Real.sq_sqrt hx.le]

theorem sqrt_deriv (m : ℝ → Mask → ℝ) {b : ℝ} (hb : 0 < b)
    (y : Mask) (hp : ∀ z, 0 < m b z)
    (hd : HasDerivAt (fun t => m t y)
      ((∑ s,(m b y-m b (turn s y)))/(2*b)) b) :
    let f := fun t z => (Real.sqrt (m t z))⁻¹
    HasDerivAt (fun t => f t y)
      (((∑ s,projection s (f b) y)+total (f b) y)/b) b := by
  intro f
  convert! inverse (fun t => m t y) _ _ (hp _) hd using 1
  rw [total,← Finset.sum_add_distrib]
  simp only [projection,error,f,split_error (hp y) (hp _)]
  simp only [← Finset.sum_div,Finset.sum_neg_distrib,← Finset.sum_mul]
  field_simp
  ring

theorem fourier_deriv (f : ℝ → Mask → ℝ) (b : ℝ)
    (hf : ∀ y,HasDerivAt (fun t => f t y)
      (((∑ s,projection s (f b) y)+total (f b) y)/b) b) (a : Mask) :
    HasDerivAt (fun t => fourier (f t) a)
      (((bits a:ℝ)*fourier (f b) a+fourier (total (f b)) a)/b) b := by
  rw [← degree_sum]
  convert! HasDerivAt.fun_sum (u := univ) (fun y _ => (hf y).const_mul (χ a y)) using 1
  simp only [fourier,← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset Slot))]

theorem scale_deriv {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (m : ℕ) (v : ℝ)
    (hf : HasDerivAt f (((m:ℝ)*f b+v)/b) b) :
    HasDerivAt (fun t => f t/t^m) (v/b^m/b) b := by
  convert! hf.div ((hasDerivAt_id' b).pow m) (pow_pos hb m).ne' using 1
  cases m with
  | zero => simp
  | succ n =>
    simp only [Pi.pow_apply,Nat.succ_sub_one,Nat.cast_succ,mul_one,pow_succ]
    field_simp
    ring

theorem entry_deriv {f g : ℝ → Mask → ℝ} (l : Interval) {b : ℝ} (hb : 0 < b)
    (hf : ∀ y,HasDerivAt (fun t => f t y)
      (((∑ s,projection s (f b) y)+total (f b) y)/b) b)
    (hg : ∀ y,HasDerivAt (fun t => g t y)
      (((∑ s,projection s (g b) y)+total (g b) y)/b) b)
    (d : Mask) (i j : Label) (z : ℝ) :
    let a := mode d i
    let w := mode d j
    HasDerivAt (fun t => z*G l t d i j*(fourier (f t) a*fourier (g t) w))
      (2*b*(z*divide b (speed l) d i j*(fourier (f b) a*fourier (g b) w))+
        (z*G l b d i j*(fourier (total (f b)) a*fourier (g b) w)+
         z*G l b d i j*(fourier (f b) a*fourier (total (g b)) w))/b) b := by
  intro a w
  have h1 := scale_deriv hb _ _ (fourier_deriv f b hf a)
  have h2 := scale_deriv hb _ _ (fourier_deriv g b hg w)
  have he : degree d i j=bits a+bits w := rfl
  convert! (((H_deriv l b d i j).mul (h1.mul h2)).const_mul z) using 1
  · funext t
    simp only [Pi.mul_apply,G,he,pow_add]
    ring
  · simp only [Pi.mul_apply,G,divide,he,pow_add]
    ring

variable {J : Type} [Fintype J]

theorem energy_deriv (C : Matrix (J × Label) (J × Label) ℝ) (l : Interval)
    {b : ℝ} (hb : 0 < b) (f : ℝ → J → Mask → ℝ)
    (hf : ∀ j y,HasDerivAt (fun t => f t j y)
      (((∑ s, projection s (f b j) y)+total (f b j) y)/b) b) :
    HasDerivAt (fun t => energy C (G l t) (f t) (f t))
      (2*b*energy C (divide b (speed l)) (f b) (f b) +
        (energy C (G l b) (fun j => total (f b j)) (f b)+
        energy C (G l b) (f b) (fun j => total (f b j)))/b) b := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  exact HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ =>
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun m _ =>
      HasDerivAt.fun_sum fun d _ =>
        entry_deriv (f := fun t => f t j) (g := fun t => f t k) l hb (hf j) (hf k) d i m _

theorem monotone {C : Matrix (J × Label) (J × Label) ℝ} (hc : C.PosSemidef)
    (l : Interval) (f : ℝ → J → Mask → ℝ)
    (h : ∀ b ∈ Set.Icc (edge (initial l)) (edge (PauliData.terminal l)),
      (∀ j k y z,0 ≤ Local.integrate C j k (Local.slice (pack (G l b)) y z)) ∧
      (∀ j y,0 < f b j y) ∧
      (∀ j s y,k l*f b j (turn s y) ≤ f b j y) ∧
      (∀ j y,HasDerivAt (fun t => f t j y)
        (((∑ s,projection s (f b j) y)+total (f b j) y)/b) b)) :
    MonotoneOn (fun b => energy C (G l b) (f b) (f b))
      (Set.Icc (edge (initial l)) (edge (PauliData.terminal l))) := by
  have hd (b) (hb : b ∈ Set.Icc (edge (initial l)) (edge (PauliData.terminal l))) :=
    energy_deriv C l (lt_of_lt_of_le (by unfold edge; have := (increasing l).1; positivity)
      hb.1) f (h _ hb).2.2.2
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun b hb => (hd b hb).continuousAt.continuousWithinAt)
    (fun b hb => (hd b (interior_subset hb)).hasDerivWithinAt) ?_
  intro b hb
  have hb' := interior_subset hb
  exact path_lower hc l hb'.1 hb'.2 (h b hb').1 (f b) (h b hb').2.1 (h b hb').2.2.1

end UnitaryCapacity.PathDerivative

