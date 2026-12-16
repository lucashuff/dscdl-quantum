module

public import GaussianActivation.Compression

@[expose] public section
noncomputable section
namespace GaussianActivation
open Matrix Leg
open scoped InnerProductSpace ComplexConjugate

/-- A pair of bounded receiver matrices. P is the adjoint of the second
filter in the cancellation identity. -/
structure Word (D : Device) (u v : D.In) (n : ℕ) (c : Leg → ℝ) where
  L : D.Obs
  P : D.Obs
  agree : D.ev Pᴴ v = D.ev Lᴴ u
  main : ‖D.ev L u‖ = growth n (c Leg.main)
  leak : ‖D.ev L v‖ = growth n (c Leg.leak)
  back : ‖D.ev P u‖ = growth n (c Leg.back)
  cross : ‖D.ev P v‖ = growth n (c Leg.cross)
  cancel : ‖D.ev Lᴴ u‖ = growth n (c Leg.cancel)
  displaced : ‖D.ev Lᴴ v‖ = growth n (c Leg.displaced)
  last : ‖D.ev Pᴴ u‖ = growth n (c Leg.last)

lemma pair_right_scale {A B : Type} [Fintype A] [Fintype B]
    (u : Ket A) (v : Ket B) (c : ℂ) :
    pairKet u (c • v) = c • pairKet u v := by
  ext ⟨i,j⟩
  simp [pairKet,mul_left_comm]

namespace Fixed
lemma amp_scale {z : ℝ} (hz : 0 < z) (hu : z < 1) (n : ℕ) (r p : Point) :
    amp z (scale z n • r) (scale z n • p) =
      q0 z * growth n (-sq (p-r)) := by
  rw [amp,← smul_sub,sq_smul,growth]
  congr 2
  have hc : q0 z * scale z n^2 = n := scale_cancel hz hu n
  linear_combination (-sq (p-r)/2) * hc

lemma env_scale (z : ℝ) (D : Point) (t : ℝ) (r p : Point) :
    env z D (t • r) (t • p) = t • env z D r p := by
  rw [env,env,act_smul,← smul_sub,smul_comm z t,smul_add]

lemma env_inverse {z : ℝ} (hz : 0 < z) (D y : Point) :
    env z D 0 (z⁻¹ • y) = y := by simp [env,smul_inv_smul₀ hz.ne']

lemma env_adjust {z : ℝ} (hz : 0 < z) (D g x : Point) :
    env z D g (x+g-z⁻¹ • act D g) = env z D 0 x := by
  rw [env,env,show x+g-z⁻¹ • act D g - g = x-z⁻¹ • act D g by abel,
    smul_sub,smul_inv_smul₀ hz.ne',act_zero,sub_zero,zero_add]
  abel

lemma scalar_action {z : ℝ} (hz : 0 < z) (hu : z < 1) (n : ℕ) (a : ℝ) (r y : Point) :
    growth n a / q0 z * amp z (scale z n • r) (scale z n • y) =
      growth n (a-sq (y-r)) := by
  rw [amp_scale hz hu,← mul_assoc,div_mul_cancel₀ _ (show q0 z ≠ 0 from (sq_gap hz hu).ne'),← growth_add,
    ← sub_eq_add_neg]

namespace Setup
variable {L J : Type} [Fintype L] [Fintype J] {w : ℝ} {hw : 0 < w}
  {r : L → Point} {p : J → Point} (S : Setup hw r p) [Nonempty S.A.Idx]

abbrev ket (i : L) : S.trial.In := S.A.vec i
lemma ket_unit (i : L) : ‖S.ket i‖ = 1 := S.A.unit _ (by simp [input])
lemma probe_unit (j : J) : ‖S.probe j‖ = 1 := ip_norm (by rw [S.probe_ip,coherent_self]; norm_num)
lemma image_unit (ij : L × J) : ‖S.image ij‖ = 1 :=
  ip_norm (by rw [S.image_ip,coherent_self]; norm_num)

lemma image_eq (i j : L × J) (he : envList w r p i = envList w r p j) :
    S.image i = S.image j := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [S.image_ip,he,sub_self]

/-- Unweighted real dyad with its exact finite coefficient. -/
def test (n : ℕ) (a : ℝ) (j k : J) : S.trial.Obs :=
  (((growth n a / q0 (ratio w)) : ℝ) : ℂ) • dyad (S.probe j) (S.probe k)

lemma test_star (n : ℕ) (a : ℝ) (j k : J) : (S.test n a j k)ᴴ = S.test n a k j := by
  rw [test,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,dyad_star]; rfl

lemma test_ev (n : ℕ) (a : ℝ) (i : L) (j k : J) (b y : Point)
    (hi : r i = scale (ratio w) n • b) (hk : p k = scale (ratio w) n • y) :
    S.trial.ev (S.test n a j k) (S.ket i) =
      (growth n (a - sq (y-b)) : ℂ) • pairKet (S.probe j) (S.image (i,k)) := by
  obtain ⟨hz,hu⟩ := ratio_range hw
  rw [test,Device.ev_smul,Device.dyad_ev,ket,S.action,pair_right_scale,smul_smul,hi,hk,
    ← Complex.ofReal_mul,scalar_action hz hu]

lemma test_norm (n : ℕ) (a : ℝ) (i : L) (j k : J) (b y : Point)
    (hi : r i = scale (ratio w) n • b) (hk : p k = scale (ratio w) n • y) :
    ‖S.trial.ev (S.test n a j k) (S.ket i)‖ = growth n (a - sq (y-b)) := by
  rw [S.test_ev n a i j k b y hi hk,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (growth_pos _ _),pair_unit (S.probe_unit _) (S.image_unit _),mul_one]

lemma leading_ip (b i : L) (j k : J) :
    ⟪S.trial.ev 1 (S.ket b),pairKet (S.probe j) (S.image (i,k))⟫_ℂ =
      ((amp (ratio w) (r b) (p j) *
        coherent (envList w r p (b,j)) (envList w r p (i,k)) : ℝ) : ℂ) := by
  rw [← inner_conj_symm,Device.contract_ip,ket,S.action,inner_smul_right,S.image_ip,
    map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.ofReal_mul,coherent_comm]
end Setup
end Fixed
end GaussianActivation

namespace GaussianActivation.Fixed.Setup
open Matrix Leg
open scoped InnerProductSpace ComplexConjugate

variable {L J : Type} [Fintype L] [Fintype J] {w : ℝ} {hw : 0 < w}
  {r : L → Point} {p : J → Point} (S : Setup hw r p) [Nonempty S.A.Idx]

/-- The two filters share the same finitely many probe labels. -/
def word (n : ℕ) (g x y : Point) (o s : L) (a b c : J)
    (ho : r o = 0) (hs : r s = scale (ratio w) n • g)
    (ha : p a = scale (ratio w) n • x)
    (hb : p b = scale (ratio w) n • ((ratio w)⁻¹ • y))
    (hc : p c = scale (ratio w) n • (x+g-(ratio w)⁻¹ • act (shiftD w) g)) :
    Word S.trial (S.ket o) (S.ket s) n
      (bare (ratio w) x y g (act (shiftD w) g)) := by
  let z := ratio w
  let D := shiftD w
  let Y := z⁻¹ • y
  let j := z⁻¹ • act D g
  let A := sq (x-j) - sq x
  have h0 : r o = scale (ratio w) n • (0:Point) := by rw [smul_zero,ho]
  have hx : A - sq (x+g-j-g) = -sq x := by
    rw [show x+g-j-g = x-j by abel]
    unfold A
    ring
  refine ⟨S.test n (sq Y) a b, S.test n (sq Y + A) c b,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have he : S.image (s,c) = S.image (o,a) := by
      apply S.image_eq
      dsimp only [envList]
      rw [hs,hc,h0,ha,env_scale,env_scale,env_adjust (ratio_range hw).1]
    rw [S.test_star,S.test_star,S.test_ev _ _ _ _ _ _ _ hs hc,S.test_ev _ _ _ _ _ _ _ h0 ha,
      he,sub_zero,add_sub_assoc]
    rw [hx,← sub_eq_add_neg]
  · rw [S.test_norm _ _ _ _ _ _ _ h0 hb,sub_zero,show (ratio w)⁻¹ • y = Y from rfl,sub_self]
    rfl
  · exact S.test_norm _ _ _ _ _ _ _ hs hb
  · rw [S.test_norm _ _ _ _ _ _ _ h0 hb,sub_zero,show (ratio w)⁻¹ • y = Y from rfl,add_sub_cancel_left]
    rfl
  · rw [S.test_norm _ _ _ _ _ _ _ hs hb]
    change growth n (sq Y + A - sq (Y-g)) = growth n (A + (sq Y - sq (Y-g)))
    congr 1
    ring
  · rw [S.test_star,S.test_norm _ _ _ _ _ _ _ h0 ha,sub_zero]
    rfl
  · rw [S.test_star]
    exact S.test_norm _ _ _ _ _ _ _ hs ha
  · rw [S.test_star,S.test_norm _ _ _ _ _ _ _ h0 hc,sub_zero]
    rfl

end GaussianActivation.Fixed.Setup

namespace GaussianActivation
open Matrix Leg
open scoped InnerProductSpace ComplexConjugate
open Fixed

/-- Unscaled offsets from the translated packet center. -/
abbrev Offset := Point × Point
def hit (z : ℝ) (o : Offset) :=
  amp z 0 o.1 * coherent (z • o.1) o.2
def near (z θ p : ℝ) (n : ℕ) (o : Offset) : Offset :=
  let a := scale z n • (sampleX θ p - aim p)
  (a + o.1, a + o.2)
def kernel (o u : Offset) : ℝ := coherent o.1 u.1 * coherent o.2 u.2
def exponent (w θ p : ℝ) (n : ℕ) (o : Offset) :=
  let z := ratio w
  let D := shiftD w
  let h := smallOffset z o n
  bare z (sampleX θ p + h.1) (sampleY D θ p + h.2) (signal p) (act D (signal p))

structure Bank {I : Type} (D : Device) (w θ p : ℝ) (n : ℕ) (o : I → Offset) where
  u : D.In
  v : D.In
  ref : D.In
  unit : ‖u‖ = 1
  unit' : ‖v‖ = 1
  ref_unit : ‖ref‖ = 1
  filters : ∀ i, Word D u v n (exponent w θ p n (o i))
  aim_ip : ∀ i, ⟪D.ev 1 ref,D.ev (filters i).L u⟫_ℂ =
    (hit (ratio w) (near (ratio w) θ p n (o i)) : ℂ)
  gram : ∀ i j, ⟪D.ev (filters i).L u,D.ev (filters j).L u⟫_ℂ =
    (kernel (o i) (o j) : ℂ)

lemma translate_coherent (p x y : Point) :
    coherent (p+x) (p+y) = coherent x y := by rw [coherent,coherent,add_sub_add_left_eq_sub]

lemma hit_translate (z : ℝ) (D : Point) (θ p t : ℝ) (o : Offset) :
    let a := t • aim p
    let x := t • sampleX θ p + o.1
    let y := t • sampleY D θ p + o.2
    let h := t • (sampleX θ p - aim p)
    amp z a x * coherent (env z D a x) y = hit z (h + o.1,h + o.2) := by
  dsimp only
  have h : t • sampleX θ p + o.1 - t • aim p = t • (sampleX θ p - aim p) + o.1 := by
    rw [smul_sub]; abel
  have k : t • sampleY D θ p + o.2 =
      act D (t • aim p) + (t • (sampleX θ p - aim p) + o.2) := by
    rw [sampleY,act_smul,smul_sub,smul_sub,smul_add]; abel
  simp only [hit,amp,env,h,k,translate_coherent,sub_zero]

theorem hit_zero {z : ℝ} (hz : 0 < z) (hu : z < 1) (θ p : ℝ) (n : ℕ) :
    hit z (near z θ p n 0) = q0 z * growth n (-normal z θ p) := by
  let u := sampleX θ p - aim p
  have he (v : Point) : sq (z • v - v) = (z-1)^2 * sq v := by
    rw [← sq_smul,sub_smul,one_smul]
  change amp z 0 (scale z n • u + 0) * coherent (z • (scale z n • u + 0))
    (scale z n • u + 0) = _
  rw [add_zero,coherent,he,amp,sub_zero,sq_smul,mul_assoc,← Real.exp_add,growth,normal]
  congr 2
  change _ = (n:ℝ) * -(2/(1+z)*sq u) / 2
  rw [← scale_cancel hz hu n]
  unfold q0
  field_simp
  ring

lemma near_zero (z p : ℝ) (n : ℕ) (o : Offset) : near z 0 p n o = o := by
  have : sampleX 0 p = aim p := by simp [sampleX,aim]
  simp [near,this]

theorem bank {I : Type} [Fintype I] (T : Alphabet) {w : ℝ} (hw : 0 < w)
    (θ p : ℝ) {n : ℕ} (hn : 0 < n) (o : I → Offset) :
    ∃ D, Uses (parallel T Fixed.alphabet) D ∧ Nonempty (Bank D w θ p n o) := by
  let z := ratio w
  let D := shiftD w
  let t := scale z n
  let g := signal p
  let x (i : I) := sampleX θ p + (smallOffset z (o i) n).1
  let y (i : I) := sampleY D θ p + (smallOffset z (o i) n).2
  let r : Fin 3 → Point := ![0,t • g,t • aim p]
  let P (i : I × Fin 3) : Point :=
    ![t • x i.1,t • (z⁻¹ • y i.1),t • (x i.1+g-z⁻¹ • act D g)] i.2
  obtain ⟨S⟩ := Setup.make hw r P
  let : Nonempty S.A.Idx := S.A.nonempty 0 (by simp [Fixed.input])
  let f (i : I) := S.word n g (x i) (y i) 0 1 (i,0) (i,1) (i,2) rfl rfl rfl rfl rfl
  obtain ⟨hz,hu⟩ := ratio_range hw
  have hP (i : I) : P (i,0) = t • sampleX θ p + (o i).1 :=
    offset_identity hz hu hn _ _
  have hE (i : I) : envList w r P (0,i,1) = t • sampleY D θ p + (o i).2 := by
    change env z D 0 (t • (z⁻¹ • y i)) = _
    rw [show (0:Point) = t • (0:Point) by simp,env_scale,env_inverse hz]
    exact offset_identity hz hu hn _ _
  have main_eq (i : I) : S.trial.ev (f i).L (S.ket 0) =
      pairKet (S.probe (i,0)) (S.image (0,i,1)) := by
    change S.trial.ev (S.test n (sq (z⁻¹ • y i)) (i,0) (i,1)) _ = _
    rw [S.test_ev _ _ _ _ _ 0 (z⁻¹ • y i) (by change 0 = _; rw [smul_zero]) rfl,
      sub_zero,sub_self,growth_zero,Complex.ofReal_one,one_smul]
  refine ⟨S.trial,Uses.right (Fixed.alphabet.compressed S),
    ⟨S.ket 0,S.ket 1,S.ket 2,S.ket_unit _,S.ket_unit _,S.ket_unit _,f,?_,?_⟩⟩
  · intro i
    rw [main_eq,S.leading_ip,hP,hE]
    simp only [envList,hP]
    exact congrArg Complex.ofReal (hit_translate z D θ p t (o i))
  · intro i j
    rw [main_eq,main_eq,pair_inner,S.probe_ip,S.image_ip,hP,hP,hE,hE,
      translate_coherent,translate_coherent,← Complex.ofReal_mul]
    rfl

end GaussianActivation
end
