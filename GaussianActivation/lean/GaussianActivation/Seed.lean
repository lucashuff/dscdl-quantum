module

public import GaussianActivation.Gaussian

@[expose] public section
noncomputable section
namespace GaussianActivation.Seed
open Matrix Filter
open scoped Topology ComplexConjugate InnerProductSpace

abbrev Index := Option Bool
def coeff : Index → ℂ
  | none => -1 - Complex.I
  | some true => 1
  | some false => Complex.I

lemma coeff_sum : ∑ i, coeff i = 0 := by
  simp [Fintype.sum_option,coeff]

section
variable {B : Type} [AddCommGroup B] [Module ℝ B]

def shifts (x y : B) : Index → B
  | none => 0
  | some true => x
  | some false => y

def value (H : Form B) (v : Index → B) (z : ℂ) :=
  ∑ i, ∑ j, star (coeff i) * coeff j * Complex.exp (z * H (v i) (v j))

def score (H : Form B) (x y : B) : ℝ := (value H (shifts x y) 1).re

lemma value_at_zero (H : Form B) (v : Index → B) : value H v 0 = 0 := by
  simp only [value,zero_mul,Complex.exp_zero,mul_one,← Finset.mul_sum,coeff_sum,mul_zero,
    Finset.sum_const_zero]

lemma value_deriv (H : Form B) (v : Index → B) :
    HasDerivAt (value H v) (∑ i, ∑ j, star (coeff i) * coeff j * H (v i) (v j)) (0 : ℂ) := by
  unfold value
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hd := ((hasDerivAt_id' (0:ℂ)).mul_const (H (v i) (v j))).cexp.const_mul
    (star (coeff i) * coeff j)
  simpa only [one_mul,zero_mul,Complex.exp_zero] using hd

def slopeVal (H : Form B) (x y : B) := (H x x).re + (H y y).re - 2*(H x y).im

lemma slope (H : Form B) (x y : B) :
    HasDerivAt (fun s : ℝ => (value H (shifts x y) s).re) (slopeVal H x y) 0 := by
  have hh : HasDerivAt (value H (shifts x y))
      (∑ i, ∑ j, star (coeff i) * coeff j * H (shifts x y i) (shifts x y j))
      ((0:ℝ):ℂ) := by rw [Complex.ofReal_zero]; exact value_deriv _ _
  convert hh.real_of_complex using 1
  simp [slopeVal,Fintype.sum_option,shifts,coeff,H.im_swap x y]
  ring

lemma scale_score (H : Form B) (x y : B) {s : ℝ} (hs : 0 ≤ s) :
    score H (Real.sqrt s • x) (Real.sqrt s • y) =
    (value H (shifts x y) s).re := by
  have ht (i : Index) : shifts (Real.sqrt s • x) (Real.sqrt s • y) i =
      Real.sqrt s • shifts x y i := by
    cases i with
    | none => simp [shifts]
    | some b => cases b <;> rfl
  simp only [score,value,ht,one_mul,H.smul,H.smul_right,← mul_assoc,← pow_two,
    ← Complex.ofReal_pow,Real.sq_sqrt hs]

end

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

lemma finite_directions (N : Gaussian A B) (h : ¬N.PPT) :
    ∃ x y, score N.C x y < score N.V.flip x y := by
  obtain ⟨x,y,hxy⟩ := N.npt_direction h
  have hp : 0 < slopeVal N.V.flip x y - slopeVal N.C x y := sub_pos.mpr hxy
  have hh := ((slope N.V.flip x y).sub (slope N.C x y)).tendsto_slope_zero_right
  have hn : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hg⟩ := (hn.and (hh.eventually (lt_mem_nhds hp))).exists
  change 0 < s at hs
  simp only [Pi.sub_apply,zero_add,Complex.ofReal_zero,value_at_zero,Complex.zero_re,
    sub_zero,smul_eq_mul] at hg
  have ht := pos_of_mul_pos_right hg (inv_pos.mpr hs).le
  refine ⟨Real.sqrt s • x,Real.sqrt s • y,?_⟩
  rw [scale_score N.C x y hs.le,scale_score N.V.flip x y hs.le]
  exact sub_pos.mp ht

end GaussianActivation.Seed

namespace GaussianActivation.Seed
open Matrix Filter
open scoped Topology ComplexConjugate InnerProductSpace

abbrev Grid (n : ℕ) := Fin n × Fin n

def anchor {n : ℕ} (g : Grid n) : Grid (n+1) := (g.1.castSucc,g.2.castSucc)

lemma anchor_inj (n : ℕ) : Function.Injective (@anchor n) := by
  rintro ⟨a,b⟩ ⟨x,y⟩
  simp [anchor]

def dest {n : ℕ} (g : Grid n) : Index → Grid (n+1)
  | none => anchor g
  | some true => (g.1.succ,g.2.castSucc)
  | some false => (g.1.castSucc,g.2.succ)

def amplitude (n : ℕ) (_ : Grid (n+1)) : ℂ := ((n:ℂ)+1)⁻¹
def mass (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹^2
def fraction (n : ℕ) : ℝ := (n:ℝ)^2 * mass n

lemma amp_sq (n : ℕ) (i j : Grid (n+1)) :
    star (amplitude n i) * amplitude n j = (mass n : ℂ) := by
  simp [amplitude,mass,pow_two]
lemma amplitude_norm (n : ℕ) : ∑ i, star (amplitude n i)*amplitude n i = 1 := by
  simp only [amp_sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,mass,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  have hp : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
  field_simp

lemma fraction_pos {n : ℕ} (h : 0 < n) : 0 < fraction n := by unfold fraction mass; positivity
lemma grid_sum (n : ℕ) (z : ℂ) : (∑ _ : Grid n, (mass n : ℂ)*z) = (fraction n : ℂ)*z := by
  simp [fraction,Grid,pow_two,mul_assoc]
lemma choose_grid (a b : ℝ) (h : a < b) : ∃ n, 0 < n ∧ a < fraction n * b := by
  have ht : Tendsto (fun n => fraction n * b) atTop (𝓝 b) := by
    simpa only [fraction,mass,div_eq_mul_inv,mul_pow,one_pow,one_mul] using
      ((tendsto_natCast_div_add_atTop (1:ℝ)).pow 2).mul_const b
  exact ((eventually_gt_atTop 0).and (ht.eventually (lt_mem_nhds h))).exists

section
variable {B : Type} [AddCommGroup B] [Module ℝ B]

def coord (x y : B) {n : ℕ} (g : Grid n) := (g.1.val:ℝ) • x + (g.2.val:ℝ) • y

lemma coord_dest (x y : B) {n : ℕ} (g : Grid n) (j : Index) :
    coord x y (dest g j) = coord x y (anchor g) + shifts x y j := by
  cases j with
  | none => simp [dest,shifts]
  | some b =>
    cases b <;> simp [coord,dest,anchor,shifts,add_smul] <;> abel

def weight (C : Form B) (x y : B) (i : Index) :=
  coeff i * Complex.exp (C (shifts x y i) (shifts x y i) / 2)

def entry (C : Form B) (x y : B) {n : ℕ} (g : Grid n) (i : Index) :=
  weight C x y i * C.twist (coord x y (anchor g)) (shifts x y i)

end

section Sparse
variable (D : Device)

lemma slice_single (r b e : D.B) (z : ℂ) (u : D.In) :
    D.slice (D.ev (single b e z) u) r = if r = b then z • D.row u e else 0 := by
  rw [D.slice_ev]
  by_cases h : r = b
  · subst r
    simp [Matrix.single_apply]
  · simp [h,Ne.symm h]

lemma inner_single (v : D.Out) (b e : D.B) (z : ℂ) (u : D.In) :
    ⟪v,D.ev (single b e z) u⟫_ℂ = z * ⟪D.slice v b,D.row u e⟫_ℂ := by
  rw [D.slice_inner]
  rw [Finset.sum_eq_single b]
  · simp [slice_single,inner_smul_right]
  · intro i _ hi; simp [slice_single,hi]
  · simp

variable {n : ℕ} (r : Grid n → D.B) (t : Grid n → Index → D.B) (z : Grid n → Index → ℂ)

def sparse : D.Obs := ∑ k, ∑ i, single (r k) (t k i) (z k i)

lemma test_inner (u : D.Out) (v : D.In) :
    ⟪u,D.ev (sparse D r t z) v⟫_ℂ =
      ∑ k, ∑ i, z k i * ⟪D.slice u (r k),D.row v (t k i)⟫_ℂ := by
  simp only [sparse,Device.ev_sum,inner_sum,inner_single]

lemma slice_adds {L : Type} [Fintype L] (v : L → D.Out) (b : D.B) :
    D.slice (∑ i, v i) b = ∑ i, D.slice (v i) b := by
  ext i
  simp only [Device.slice,WithLp.ofLp_sum,Finset.sum_apply]

lemma slice_sparse (hr : Function.Injective r) (v : D.In) (k : Grid n) :
    D.slice (D.ev (sparse D r t z) v) (r k) = ∑ i, z k i • D.row v (t k i) := by
  simp only [sparse,Device.ev_sum,slice_adds,slice_single,hr.eq_iff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

lemma test_sq (hr : Function.Injective r) (v : D.In) :
    ⟪D.ev (sparse D r t z) v,D.ev (sparse D r t z) v⟫_ℂ =
      ∑ k, ∑ i, ∑ j, star (z k i) * z k j *
        ⟪D.row v (t k i),D.row v (t k j)⟫_ℂ := by
  rw [test_inner]
  simp only [slice_sparse D r t z hr, sum_inner,inner_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simp only [Complex.star_def,mul_assoc,mul_left_comm]

end Sparse
end GaussianActivation.Seed

namespace GaussianActivation.Seed
open Matrix
open scoped InnerProductSpace ComplexConjugate

section
variable {B : Type} [AddCommGroup B] [Module ℝ B]

lemma wt_pair (H : Form B) (x y : B) (i j : Index) :
    star (weight H x y i) * weight H x y j * H.corr (shifts x y i) (shifts x y j) =
      star (coeff i) * coeff j * Complex.exp (H (shifts x y i) (shifts x y j)) := by
  unfold weight Form.corr Form.delta
  rw [star_mul,Complex.star_def,← Complex.exp_conj,map_div₀,H.herm,map_ofNat]
  have hh (u v z : ℂ) : Complex.exp (u/2)*Complex.exp (v/2)*Complex.exp (z-u/2-v/2) =
      Complex.exp z := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  rw [← hh (H (shifts x y i) (shifts x y i)) (H (shifts x y j) (shifts x y j))
    (H (shifts x y i) (shifts x y j))]
  ring

lemma wt_scale (H : Form B) (x y : B) :
    (∑ i, ∑ j, star (weight H x y i) * weight H x y j *
      H.corr (shifts x y i) (shifts x y j)) = value H (shifts x y) 1 := by
  simp only [wt_pair,value,one_mul]
end

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
variable (N : Gaussian A B) (x y : B)

def letters (i : Index) := -(N.M (shifts x y i))

@[simp] lemma letters_vac : letters N x y none = 0 := by simp [letters,shifts]

lemma ctrl_vac (r s : B) : ctrl N.M N.C 0 0 r s = N.C.corr r s := by
  simp [ctrl,Form.corr]

lemma ctrl_pull (j : Index) (b : A) :
    weight N.C x y j * ctrl N.M N.C 0 b 0 (shifts x y j) =
      weight N.V x y j * coh (letters N x y j) b := by
  unfold weight ctrl coh Form.corr Form.delta letters
  simp only [Form.zero_left,Form.zero_right,Form.neg_left,Form.neg_right,
    sub_zero,neg_neg,mul_assoc,← Complex.exp_add,Gaussian.V,Form.pull_apply]
  congr 2
  ring

lemma ctrl_zero (j : Index) :
    weight N.C x y j * ctrl N.M N.C 0 0 0 (shifts x y j) = coeff j := by
  rw [ctrl_pull]
  simp only [weight,coh,Form.corr,Form.delta,letters,Form.zero_right,
    Form.neg_left,Form.neg_right,neg_neg,Gaussian.V,Form.pull_apply,mul_assoc,
    ← Complex.exp_add]
  rw [show ∀ z : ℂ, z / 2 + (0 - z/2 - 0/2) = 0 from fun _ => by ring,
    Complex.exp_zero,mul_one]

lemma letter_ip (i j : Index) : coh (letters N x y i) (letters N x y j) =
    N.V.corr (shifts x y i) (shifts x y j) := by
  simp [coh,Form.corr,Form.delta,letters,Gaussian.V,Form.pull_apply]


abbrev probes (n : ℕ) :=
  control N.M N.C (letters N x y) (@coord B _ _ x y (n+1)) (amplitude n)

lemma grid_pair {n : ℕ} (k : Grid n) (i j : Index) :
    star (entry N.C x y k i) * entry N.C x y k j *
      probes N x y n (none,dest k i) (none,dest k j) =
    (mass n : ℂ) * (star (weight N.C x y i)*weight N.C x y j *
      N.C.corr (shifts x y i) (shifts x y j)) := by
  simp only [entry,star_mul,probes,control,Matrix.of_apply,amp_sq,coord_dest,letters_vac]
  conv_rhs => rw [← ctrl_vac,← ctrl_shift N.M N.C 0 0 (coord x y (anchor k))]
  ring

lemma grid_entry {n : ℕ} (k : Grid n) (i j : Index) :
    entry N.C x y k i * probes N x y n (none,anchor k) (j,dest k i) =
    (mass n : ℂ) * (weight N.C x y i *
      ctrl N.M N.C 0 (letters N x y j) 0 (shifts x y i)) := by
  simp only [entry,probes,control,Matrix.of_apply,amp_sq,coord_dest,letters_vac]
  conv_rhs => rw [← ctrl_shift N.M N.C 0 _ (coord x y (anchor k))]
  have h (s : B) : N.C.twist s 0 = 1 := by simp [Form.twist]
  rw [h,star_one,one_mul,add_zero]
  ring

end GaussianActivation.Seed

namespace GaussianActivation.Seed
open Matrix
open scoped InnerProductSpace ComplexConjugate

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
variable (N : Gaussian A B) (x y : B) {n : ℕ}
variable (D : Device) (v : Index → D.In) (e : Grid (n+1) → D.B)

def trial : D.Obs :=
  sparse D (fun k : Grid n => e (anchor k)) (fun k i => e (dest k i)) (entry N.C x y)

def target : D.In := ∑ i, conj (weight N.V x y i) • v i

lemma trial_energy (he : Function.Injective e)
    (hr : ∀ i j b c, ⟪D.row (v i) (e b),D.row (v j) (e c)⟫_ℂ =
       probes N x y n (i,b) (j,c)) :
    ‖D.ev (trial N x y D e) (v none)‖^2 = fraction n * score N.C x y := by
  rw [norm_sq_ip,trial,test_sq D (fun k : Grid n => e (anchor k)) _ _ (he.comp (anchor_inj n))]
  simp only [hr,grid_pair,← Finset.mul_sum,wt_scale]
  rw [Finset.mul_sum,grid_sum,Complex.re_ofReal_mul,score]

lemma trial_entry
    (hr : ∀ i j b c, ⟪D.row (v i) (e b),D.row (v j) (e c)⟫_ℂ =
       probes N x y n (i,b) (j,c)) (j : Index) :
    ⟪D.ev 1 (v none),D.ev (trial N x y D e) (v j)⟫_ℂ =
      (fraction n : ℂ) * ∑ i, weight N.C x y i *
        ctrl N.M N.C 0 (letters N x y j) 0 (shifts x y i) := by
  rw [trial,test_inner]
  simp only [Device.slice_id,hr,grid_entry,← Finset.mul_sum]
  rw [Finset.mul_sum,grid_sum]

lemma target_energy (hv : ∀ i j, ⟪v i,v j⟫_ℂ =
      coh (letters N x y i) (letters N x y j)) :
    ‖target N x y D v‖^2 = score N.V.flip x y := by
  rw [norm_sq_ip]
  simp only [target,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,
    Complex.conj_conj,hv,letter_ip]
  rw [score,← wt_scale]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [weight,Form.flip_apply,Form.corr,Form.delta,Complex.star_def]
  rw [show ∀ a b c : ℂ, a - b/2 - c/2 = a - c/2 - b/2 by intros; ring]
  ring

lemma target_inner
    (hr : ∀ i j b c, ⟪D.row (v i) (e b),D.row (v j) (e c)⟫_ℂ =
       probes N x y n (i,b) (j,c))
    (hv : ∀ i j, ⟪v i,v j⟫_ℂ = coh (letters N x y i) (letters N x y j)) (j : Index) :
    ⟪D.ev 1 (v none),D.ev (trial N x y D e) (v j)⟫_ℂ =
      (fraction n : ℂ) * ⟪target N x y D v,v j⟫_ℂ := by
  rw [trial_entry N x y D v e hr]
  simp only [ctrl_pull,target,sum_inner,inner_smul_left,Complex.conj_conj,hv]

lemma ev_input_sum {I : Type} [Fintype I] (F : D.Obs) (u : I → D.In) :
    D.ev F (∑ i, u i) = ∑ i, D.ev F (u i) := by
  classical
  suffices ∀ s : Finset I, D.ev F (∑ i ∈ s, u i) = ∑ i ∈ s, D.ev F (u i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h := D.ev_vsmul F 0 0
    simpa using h
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Device.ev_vadd,ih]

end GaussianActivation.Seed

namespace GaussianActivation.Seed
open Matrix
open scoped InnerProductSpace ComplexConjugate

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

lemma start {S : Alphabet} (N : Gaussian A B) (x y : B) {n : ℕ} (hn : 0 < n)
    (hs : score N.C x y < fraction n * score N.V.flip x y)
    (D : Device) (v : Index → D.In) (e : Grid (n+1) → D.B)
    (he : Function.Injective e)
    (hr : ∀ i j b c, ⟪D.row (v i) (e b),D.row (v j) (e c)⟫_ℂ =
       probes N x y n (i,b) (j,c))
    (hv : ∀ i j, ⟪v i,v j⟫_ℂ = coh (letters N x y i) (letters N x y j))
    (hd : Uses S D) : ∃ r, 0 < r ∧ Attains S r := by
  let f := trial N x y D e
  let u := v none
  let w := target N x y D v
  have hu : ‖u‖ = 1 := ip_norm ((hv none none).trans (coh_self _))
  have hc : ⟪D.ev 1 u,D.ev f u⟫_ℂ = 0 := by
    rw [trial_entry N x y D v e hr]
    simp only [letters_vac,ctrl_zero,coeff_sum,mul_zero]
  have ht : ⟪D.ev 1 u,D.ev f w⟫_ℂ = (fraction n : ℂ) * ⟪w,w⟫_ℂ := by
    unfold w f u
    conv_lhs => rhs; unfold target; rw [ev_input_sum]
    conv_rhs => rhs; rhs; unfold target
    simp only [inner_sum,Device.ev_vsmul,inner_smul_right,
      target_inner N x y D v e hr hv,Finset.mul_sum,mul_left_comm]
  have hp := fraction_pos hn
  have hlt : ‖D.ev f u‖^2 < fraction n ^2 * ‖w‖^2 := by
    rw [trial_energy N x y D v e he hr,target_energy N x y D v hv,pow_two, mul_assoc]
    exact mul_lt_mul_of_pos_left hs hp
  have hw : w ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hlt
    exact (sq_nonneg _).not_gt hlt
  refine seed_transition hd hu (normalize_vec hw) hc ?_
  rw [Device.ev_vsmul,inner_smul_right,ht,ip_square,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine hlt.trans_eq ?_
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp

end GaussianActivation.Seed

namespace GaussianActivation.Gaussian
open Seed

/-- A genuine bounded finite comparison for every non-PPT Gaussian
channel, including singular noise or rectangular gain. -/
theorem seed {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (N : Gaussian A B) (hcp : N.CP) (h : ¬N.PPT) (T : Alphabet) :
    ∃ r, 0 < r ∧ Attains (parallel N.alphabet T) r := by
  obtain ⟨x,y,hs⟩ := finite_directions N h
  obtain ⟨n,hn,hg⟩ := choose_grid _ _ hs
  let a := letters N x y
  obtain ⟨F⟩ := Frame.exists_of_positive (G := inputGram a) (coh_psd a)
  let : Nonempty F.Idx := F.nonempty none (coh_self _)
  obtain ⟨W⟩ := N.realization hcp a (coord x y) (amplitude n) (amplitude_norm n) F
  refine start N x y hn hg W.device F.vec id Function.injective_id ?_ ?_ ?_
  · exact fun i j b c => W.gram i j b c
  · exact fun i j => F.inner i j
  · exact Uses.left (.letter a (coord x y) (amplitude n) (amplitude_norm n) F W)

end GaussianActivation.Gaussian
end
