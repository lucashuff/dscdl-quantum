module

public import GaussianActivationFull.EnsembleBound

@[expose] public section
noncomputable section

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

open Variance Variance.States
variable {K : D → Matrix B A ℂ} {p : A → ℝ}

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
lemma mul_adj_entry (X Y : Matrix B A ℂ) (i j : B) :
    (X * Yᴴ) i j = ∑ a, X i a * star (Y j a) := by
  simp only [Matrix.mul_apply,conjTranspose_apply]

omit [DecidableEq B] [DecidableEq D] [Fintype B] in
lemma push_entry (K : D → Matrix B A ℂ) (p : A → ℝ) (b e : B) :
    Local.push K (Entropy.diag p) b e = ∑ a, (p a : ℂ) * choi K (a,e) (a,b) := by
  simp only [Local.push,Entropy.diag,Matrix.sum_apply,mul_adj_entry,mul_diagonal,
    choi,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq B] [DecidableEq D] in
lemma push_mass (hK : ∑ i, (K i)ᴴ * K i = 1) (p : A → ℝ) :
    tr (Local.push K (Entropy.diag p)) = ∑ i, p i := by
  rw [tr,trace]
  simp only [Matrix.diag_apply,push_entry]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,choi_tp,hK,one_apply_eq,mul_one,Complex.re_sum,Complex.ofReal_re]

lemma normalized (hK : ∑ i, (K i)ᴴ * K i = 1) {r : ℝ} (hr : 0 < r)
    (hp : (Entropy.diag p).PosSemidef) (hm : 0 < ∑ i, p i) (hu : ∑ i, p i ≤ 1)
    (hgap : r * log 2 < information K _ hp) :
    Converse.achievable (fun n => Tensor.family (Fin n) K) r := by
  let c := (∑ i, p i)⁻¹
  have hc : 0 < c := inv_pos.mpr hm
  have hc' : 1 ≤ c := one_le_inv₀ hm |>.mpr hu
  apply Coding.direct K hK _ (hp.smul hc.le) _ r hr
  · unfold information at *
    have scale {B : Type} [Fintype B] [DecidableEq B] {D : Type} [Fintype D]
        (L : D → Matrix B A ℂ) :
        entropy (push_psd L (hp.smul hc.le)).1 =
          c * entropy (push_psd L hp).1 - c * tr (Local.push L (Entropy.diag p)) * log c := by
      exact (entropy_eq _ _ (push_smul _ _ _)).trans (entropy_scale (push_psd L hp) hc)
    rw [scale,scale,push_mass hK,push_mass (env_preserves hK),sub_sub_sub_cancel_right,
      ← mul_sub]
    exact hgap.trans_le (le_mul_of_one_le_left (le_trans (by positivity) hgap.le) hc')
  rw [trace_smul,Entropy.diag,trace_diagonal,← Complex.ofReal_sum,Complex.real_smul,
    ← Complex.ofReal_mul,inv_mul_cancel₀ hm.ne',Complex.ofReal_one]

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

open Variance Variance.States
variable {K : D → Matrix (Option B) A ℂ} {p : A → ℝ}

lemma split_root {x : ℝ} (h : 0 ≤ x) (y z : ℂ) :
    (√x : ℂ) * y * star ((√x : ℂ) * z) = y * (x:ℂ) * star z := by
  rw [star_mul',Complex.star_def,Complex.conj_ofReal]
  have hh : (√x:ℂ)^2 = (x:ℂ) := by rw [← Complex.ofReal_pow,sq_sqrt h]
  linear_combination y * conj z * hh

def accepted (K : D → Matrix (Option B) A ℂ) (p : A → ℝ) : Matrix D (A × B) ℂ :=
  of fun i x => (√(p x.1) : ℂ) * K i (some x.2) x.1

def erased (K : D → Matrix (Option B) A ℂ) (p : A → ℝ) : Matrix D A ℂ :=
  of fun i x => (√(p x) : ℂ) * K i none x

omit [DecidableEq B] [DecidableEq D] [Fintype D] in
lemma split_gram (K : D → Matrix (Option B) A ℂ) (hp : ∀ i, 0 ≤ p i) :
    Local.push (environment K) (Entropy.diag p) =
      erased K p * (erased K p)ᴴ + accepted K p * (accepted K p)ᴴ := by
  ext i j
  simp only [Local.push,Entropy.diag,Matrix.sum_apply,Matrix.add_apply,Fintype.sum_option,
    mul_adj_entry,mul_diagonal,environment,
    erased,accepted,of_apply,Fintype.sum_prod_type,split_root (hp _)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset B))]

omit [DecidableEq A] [DecidableEq D] [DecidableEq B] [Fintype A] [Fintype B] in
lemma erased_mass (K : D → Matrix (Option B) A ℂ) (hp : ∀ i, 0 ≤ p i) (a : A) :
    ((erased K p)ᴴ * erased K p) a a = (p a : ℂ) * choi K (a,none) (a,none) := by
  simp only [Matrix.mul_apply,erased,conjTranspose_apply,choi,of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,split_root (hp a)]
  ring

omit [DecidableEq A] [DecidableEq D] [DecidableEq B] [Fintype A] [Fintype B] in
lemma accepted_entry (K : D → Matrix (Option B) A ℂ) (p : A → ℝ) (a d : A) (b e : B) :
    ((accepted K p)ᴴ * accepted K p) (a,b) (d,e) =
      (√(p a) : ℂ) * (√(p d) : ℂ) * choi K (a,some b) (d,some e) := by
  simp only [Matrix.mul_apply,accepted,conjTranspose_apply,choi,of_apply,Finset.mul_sum,
    star_mul,Complex.star_def,Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Matrix Variance.Entropy Real Filter
open scoped ComplexOrder ComplexConjugate InnerProductSpace Topology

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {M N : Mat A}

open Variance Variance.States
variable {K : D → Matrix (Option B) A ℂ} {p : A → ℝ}

theorem environment_upper (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hp : ∀ i, 0 ≤ p i) (hd : (Entropy.diag p).PosSemidef) (hm : ∑ i, p i ≤ 1)
    {f : A → ℝ} (hf : ∀ a, (p a : ℂ) * choi K (a,none) (a,none) = (f a : ℂ))
    {e : I → ℝ} {t : ℝ} (he : ∀ k, e k ≤ 1) (hs : HasSum (fun k => negMulLog (e k)) t)
    (ht : HasSum e 1) {v : I → A × B → ℂ}
    (hv : ∀ i j, HasSum (fun k => outer (v k) i j)
      (((accepted K p)ᴴ * accepted K p) i j)) (hw : ∀ k, tr (outer (v k)) ≤ e k) :
    entropy (push_psd (environment K) hd).1 ≤
      t + (1 - ∑ i, p i) + ∑ a, (negMulLog (f a) + f a) := by
  let X := erased K p
  let Y := accepted K p
  have hx := posSemidef_self_mul_conjTranspose X
  have hy := posSemidef_self_mul_conjTranspose Y
  have eq := split_gram K hp
  have hm' := push_mass (env_preserves hK) p
  rw [eq,tr_add] at hm'
  have hx' : tr (Xᴴ * X) ≤ 1 := by
    rw [cycle]
    exact le_trans (le_add_of_nonneg_right (Variance.Entropy.nonneg hy)) (hm'.le.trans hm)
  have hsx := diagonal_upper (posSemidef_conjTranspose_mul_self X) hx'
  have hfx : tr (Xᴴ * X) = ∑ a, f a := by
    rw [tr_sum]
    simp only [X,erased_mass K hp,hf,Complex.ofReal_re]
  have hsy := ensemble_budget (posSemidef_conjTranspose_mul_self Y) hv hw he hs ht
  rw [cycle] at hfx hsy
  simp only [X,erased_mass K hp,hf,Complex.ofReal_re] at hsx
  rw [entropy_eq _ (hx.add hy).1 eq,Finset.sum_add_distrib]
  refine (subadditive hx hy).trans ?_
  rw [rectangular X Xᴴ _ (posSemidef_conjTranspose_mul_self X).1,
    rectangular Y Yᴴ _ (posSemidef_conjTranspose_mul_self Y).1]
  change tr (X * Xᴴ) + tr (Y * Yᴴ) = _ at hm'
  change entropy (posSemidef_conjTranspose_mul_self X).1 ≤ _ at hsx
  linarith only [hm',hsx,hfx,hsy]

end GaussianActivation.Truncation

end
