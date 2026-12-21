module

public import GaussianActivationFull.Continuity

@[expose] public section
noncomputable section

namespace GaussianActivation.Sensitivity
open Boson Oscillator Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {X Y Z W : System} {N : Wire X Y} {J : ℝ → Wire X Y}
    {K : Wire Z W} {M : ℝ → Wire Z W}

/-- A path of channels, with fixed gain and pointwise convergence at zero.
The parameter may describe singular noise. -/
structure Path (N : Wire X Y) (J : ℝ → Wire X Y) : Prop where
  zero : J 0 = N
  valid : ∀ t, (J t).Valid
  gain : ∀ t, (J t).gain = N.gain
  amp : ∀ x, Tendsto (fun t => (J t).amp x) (𝓝[>] 0) (𝓝 (N.amp x))

namespace Path

theorem constant (h : N.Valid) : Path N (fun _ => N) :=
  ⟨rfl,fun _ => h,fun _ => rfl,fun _ => tendsto_const_nhds⟩

theorem prod (h : Path N J) (k : Path K M) :
    Path (N.prod K) (fun t => (J t).prod (M t)) := by
  refine ⟨by rw [h.zero,k.zero],fun t => (h.valid t).prod (k.valid t),?_,
    fun x => (h.amp x.1).mul (k.amp x.2)⟩
  intro t
  funext x
  exact Prod.ext (congrFun (h.gain t) _) (congrFun (k.gain t) _)

theorem block (h : Path N J) {n : ℕ} (b : Block N K n) :
    ∃ M : ℝ → Wire Z W, Path K M ∧ ∀ t, Block (J t) (M t) n := by
  induction b with
  | zero => exact ⟨_,constant Wire.idle_valid,fun _ => .zero⟩
  | one => exact ⟨_,h,fun _ => .one⟩
  | tensor _ _ h₁ h₂ =>
    obtain ⟨_,ha,ga⟩ := h₁
    obtain ⟨_,hb,gb⟩ := h₂
    exact ⟨_,ha.prod hb,fun t => (ga t).tensor (gb t)⟩

theorem run (h : Path N J) (f : X.V → ℂ) (x : Y.V) :
    Tendsto (fun t => (J t).act f x) (𝓝[>] 0) (𝓝 (N.act f x)) := by
  simp only [Wire.act,h.gain]
  exact (h.amp x).mul_const _

theorem read (h : Path N J) (C : Modes X) (D : Modes Y)
    {A B : Type} [Fintype B] {f : Family X A} (hf : Normal X f)
    (R : Decoder Y B) (i j : A × B) :
    Tendsto (fun t => R.output ((J t).run f) i j) (𝓝[>] 0)
      (𝓝 (R.output (N.run f) i j)) := by
  choose T hT using fun t => (channel_exists C.chart D.chart (h.valid t)).exists
  have hh (ρ : Trace C.chart.Space) (x : Y.V) :
      Tendsto (fun t => D.chart.symbol ((T t).T ρ) x) (𝓝[>] 0)
        (𝓝 (D.chart.symbol ((T 0).T ρ) x)) := by
    simp_rw [fun t => hT t ρ,h.zero]
    exact h.run _ _
  obtain ⟨ρ,⟨_,rfl⟩,_⟩ := (matrix_trace_bochner C.chart _).mp hf
  have he (t : ℝ) : R.output ((J t).run (C.chart.symbols ρ)) i j =
      (readout D.chart R).D ((T t).T (ρ i.1 j.1)) j.2 i.2 := by
    rw [← readout_of_decoder D.chart R,hT]
    rfl
  rw [← h.zero]
  simp_rw [he]
  exact D.chart.finite_limit T hh _ _ _ _

end Path

end GaussianActivation.Sensitivity

namespace GaussianActivation.Sensitivity
open Boson Filter Variance
open scoped Topology ENNReal

variable {X Y Z W : System} {N : Wire X Y} {K : Wire Z W}
    {b : ℕ} {E : ℝ}

lemma regroup (h : Block N K b) {U V : System} {J : Wire U V} {n : ℕ}
    (g : Block K J n) : Block N J (n*b) := by
  induction g with
  | zero => rw [zero_mul]; exact .zero
  | one => rw [one_mul]; exact h
  | tensor _ _ ha hb => rw [add_mul]; exact ha.tensor hb

lemma larger_budget {d : ℕ} {ε e : ℝ} (h : QuantumCode N d (some e) ε) (he : e ≤ E) :
    QuantumCode N d (some E) ε := by
  obtain ⟨f,R,hf,ht,⟨z,hz,hc⟩,hr⟩ := h
  exact ⟨f,R,hf,ht,⟨z,hz,hc.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))⟩,hr⟩

theorem block_rate (h : Block N K b) (hb : 0 < b) (he : 0 < E) (hq : 0 < Boson.Q K E) :
    0 < Boson.Q N E := by
  obtain ⟨s,hs,hh⟩ := capacity_pos.mp hq
  let r := s/2/b
  have hr : 0 < r := by unfold r; positivity
  have hroom : r*(b:ℝ) < s := by
    unfold r
    rw [div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
    exact half_lt_self hs
  refine capacity_pos.mpr ⟨r,hr,fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hh ε hε)
  filter_upwards [eventually_ge_atTop (m*b),Padding.room hb hs hroom] with n hn hrn
  let k := n/b
  obtain ⟨U,V,J,a,d,hJ,ha,hd,hl,hc⟩ := hm k ((Nat.le_div_iff_mul_le hb).mpr hn)
  have hk : a*b ≤ n := (Nat.mul_le_mul_right b ha).trans (Nat.div_mul_le_self _ _)
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n b
  exact ⟨_,_,_,_,_,regroup h hJ,hk,hd,
    (mul_le_mul_of_nonneg_right hrn (Real.log_nonneg (by norm_num))).trans hl,
    larger_budget hc (mul_le_mul_of_nonneg_right hk' he.le)⟩

theorem strict_gate {c : ℝ} {D : Device} {u w : D.In} {T : D.Obs}
    (hd : Gate N D c) (h : D.Strict u w T) (he : 0 < E) :
    0 < Boson.Q N E := by
  have hi : Implements N (Gate N) := fun _ _ h => h
  exact hi.quantum (strict_positive (Uses.letter hd) h he).ent

end GaussianActivation.Sensitivity

namespace GaussianActivation.Sensitivity
open Matrix Filter Variance
open scoped Topology InnerProductSpace ComplexOrder ComplexConjugate

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq B]

def form (J : Mat (A × B)) (u v : Ket A) (T : Mat B) : ℂ :=
  ∑ a, star (u a) * ∑ d, (∑ b, ∑ e, T b e * J (a,b) (d,e)) * v d

def margin (J : Mat (A × B)) (u w : Ket A) (T : Mat B) : ℝ :=
  2*‖form J w u T‖^2 - ((form J u u (Tᴴ*T)).re + (form J u u (Tᴴᴴ*Tᴴ)).re)

omit [DecidableEq B] in
lemma form_choi (K : I → Matrix B A ℂ) (u v : Ket A) (T : Mat B) :
    form (choi K) u v T = star u.ofLp ⬝ᵥ (Channel.pull K T *ᵥ v.ofLp) := by
  simp only [form,dotProduct,Matrix.mulVec,Pi.star_apply,pull_choi]

lemma margin_iff (D : Device) (u w : D.In) (T : D.Obs) :
    D.Strict u w T ↔ ‖w‖ = 1 ∧ 0 < margin (choi D.K) u w T := by
  have hh (O : D.Obs) : (form (choi D.K) u u (Oᴴ*O)).re = ‖D.ev O u‖ ^ 2 := by
    rw [form_choi,← D.ev_inner,ip_square,Complex.ofReal_re]
  rw [margin,hh,hh,form_choi,← D.ev_pull,sub_pos]
  rfl

omit [DecidableEq B] in
lemma form_limit {J : ℝ → Mat (A × B)} {K : Mat (A × B)}
    (h : ∀ i j, Tendsto (fun t => J t i j) (𝓝[>] 0) (𝓝 (K i j)))
    (u v : Ket A) (T : Mat B) :
    Tendsto (fun t => form (J t) u v T) (𝓝[>] 0) (𝓝 (form K u v T)) := by
  exact tendsto_finsetSum _ fun a _ => Tendsto.const_mul _
    (tendsto_finsetSum _ fun d _ => Tendsto.mul_const _
      (tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun e _ =>
        (h _ _).const_mul _))

omit [DecidableEq B] in
lemma margin_limit {J : ℝ → Mat (A × B)} {K : Mat (A × B)}
    (h : ∀ i j, Tendsto (fun t => J t i j) (𝓝[>] 0) (𝓝 (K i j)))
    (u w : Ket A) (T : Mat B) :
    Tendsto (fun t => margin (J t) u w T) (𝓝[>] 0) (𝓝 (margin K u w T)) :=
  (Tendsto.const_mul 2 ((form_limit h w u T).norm.pow 2)).sub
    (((Complex.continuous_re.tendsto _).comp (form_limit h u u _)).add
      ((Complex.continuous_re.tendsto _).comp (form_limit h u u _)))

end GaussianActivation.Sensitivity

namespace GaussianActivation.Sensitivity
open Boson Oscillator Matrix Filter
open scoped Topology ENNReal

variable {X Y : System} {N : Wire X Y} {J : ℝ → Wire X Y}

/-- Fixed input and fixed trace-preserving local readout. The environment
does not include the laboratory that implements the decoder. -/
structure Experiment (X Y : System) (D : Device) (c : ℝ) where
  f : Family X D.A
  M : Mat D.A
  read : Decoder Y D.B
  normal : Normal X f
  tp : ∀ i j, f i j 0 = (1 : Mat D.A) i j
  energy : ∀ i j, HasEnergy X (f i j) (M i j)
  bound : Ceiling M c

variable {D : Device} {c : ℝ} (F : Experiment X Y D c)

def Experiment.matrix (N : Wire X Y) : Mat (D.A × D.B) := F.read.output (N.run F.f)

theorem Experiment.capacity (hv : N.Valid) {u w : D.In} {T : D.Obs} (hw : ‖w‖ = 1)
    (h : 0 < margin (F.matrix N) u w T) {E : ℝ} (he : 0 < E) : 0 < Boson.Q N E := by
  obtain ⟨K,hk⟩ := realize (F.read.pos (hv.apply F.normal))
  have ht : ∑ i, (K i)ᴴ * K i = 1 := by
    ext a d
    rw [← choi_tp,hk,F.read.trace]
    exact (hv.unital _).trans (F.tp _ _)
  let G : Device := { A := D.A, B := D.B, I := D.A × D.B, K := K, tp := ht }
  have hg : Gate N G c := ⟨F.f,F.M,F.read,F.normal,F.tp,F.energy,F.bound,hk.symm⟩
  have hs : G.Strict u w T := by
    rw [margin_iff]
    exact ⟨hw,by change 0 < margin (choi K) u w T; rw [hk]; exact h⟩
  exact strict_gate hg hs he

theorem Path.persist (h : Path N J) (C : Modes X) (B : Modes Y)
    {u w : D.In} {T : D.Obs} (he : F.matrix N = choi D.K)
    (hs : D.Strict u w T) :
    ∀ᶠ t in 𝓝[>] 0, 0 < margin (F.matrix (J t)) u w T := by
  have hp := ((margin_iff D u w T).mp hs).2
  rw [← he] at hp
  have ht := margin_limit (J := fun t => F.matrix (J t)) (K := F.matrix N)
    (h.read C B F.normal F.read) u w T
  exact ht.eventually (lt_mem_nhds hp)

theorem stability (h : Path N J) (C : Modes X) (B : Modes Y)
    {b : ℕ} (hb : 0 < b) (hg : Placed N D b c) {u w : D.In} {T : D.Obs}
    (hs : D.Strict u w T) :
    ∀ᶠ t in 𝓝[>] 0, ∀ E : ℝ, 0 < E →
      0 < Boson.Q (J t) E ∧ 0 < Boson.P (J t) E := by
  obtain ⟨U,V,K,hb',f,M,R,hf,ht,hc,hh,hr⟩ := hg
  let G : Experiment U V D c := ⟨f,M,R,hf,ht,hc,hh⟩
  obtain ⟨⟨C'⟩,⟨B'⟩⟩ := Modes.grouped C B hb'
  obtain ⟨L,hl,hL⟩ := h.block hb'
  filter_upwards [hl.persist G C' B' hr hs] with t hpos
  intro E he
  have hq := block_rate (hL t) hb he (G.capacity (hl.valid t) hs.1 hpos he)
  exact ⟨hq,hq.trans_le (quantum_le_private (h.valid t) E)⟩

end GaussianActivation.Sensitivity

namespace GaussianActivation.Sensitivity
open Boson Oscillator Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- Any real positive semidefinite displacement covariance, including
degenerate choices. A parameter below zero is clipped for a total path. -/
structure Noise (B : Type) [NormedAddCommGroup B] [InnerProductSpace ℂ B] where
  Q : Form B
  real : ∀ x y, (Q x y).im = 0
  psd : ∀ x, 0 ≤ (Q x x).re

namespace Noise

def isotropic (B : Type) [NormedAddCommGroup B] [InnerProductSpace ℂ B] : Noise B where
  Q := (Form.vacuum B).evenPart
  real x y := by simp [Form.even_apply]
  psd x := by
    rw [Form.even_apply,Complex.ofReal_re]
    exact (Form.vacuum_positive B).diag _

variable (D : Noise B)

def scale (t : ℝ) : Form B where
  val x y := (max t 0 : ℝ) * D.Q x y
  herm x y := by rw [map_mul,Complex.conj_ofReal,D.Q.herm]
  add x y z := by rw [D.Q.add,mul_add]
  smul r x y := by rw [D.Q.smul,mul_left_comm]

def add (N : Gaussian A B) (t : ℝ) : Gaussian A B where
  M := N.M
  Y := N.Y.plus (D.scale t)
  realY x y := by
    change (N.Y x y + (max t 0 : ℝ) * D.Q x y).im = 0
    rw [Complex.add_im,N.realY,Complex.im_ofReal_mul,D.real,mul_zero,add_zero]
  d := N.d

variable (N : Gaussian A B)

lemma cov (t : ℝ) (x y : B) :
    (D.add N t).Y x y = N.Y x y + (max t 0 : ℝ) * D.Q x y := rfl

lemma cov_le (t : ℝ) (x : B) : (N.Y x x).re ≤ ((D.add N t).Y x x).re := by
  rw [D.cov,Complex.add_re,Complex.re_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (D.psd x))

lemma cp (h : N.CP) (t : ℝ) : (D.add N t).CP :=
  ((D.add N t).cp_iff).mpr fun x y => ((N.cp_iff.mp h) x y).trans
    (add_le_add (D.cov_le N t x) (D.cov_le N t y))

lemma ppt (h : N.PPT) (t : ℝ) : (D.add N t).PPT :=
  ((D.add N t).ppt_iff).mpr fun x y => ((N.ppt_iff.mp h) x y).trans
    (add_le_add (D.cov_le N t x) (D.cov_le N t y))

variable [Fintype I] [Fintype J] (e : I → A) (u : J → B)

theorem displacement (t : ℝ) (x : B) (f : A → ℂ) :
    (channel (D.add N t) e u).act f x =
      Complex.exp (-((max t 0 : ℝ) : ℂ) * D.Q x x / 2) * (channel N e u).act f x := by
  rw [action,action,D.cov,← mul_assoc,← Complex.exp_add]
  change Complex.exp (_ + (N.d x : ℂ)*Complex.I) * f (N.M x) = _
  congr 2
  ring

lemma amplitude (t : ℝ) (x : B) :
    (channel (D.add N t) e u).amp x =
      Complex.exp (-((max t 0 : ℝ) : ℂ) * D.Q x x / 2) * (channel N e u).amp x := by
  simpa only [Wire.act,mul_one] using D.displacement N e u t x (fun _ => 1)

theorem path [FiniteDimensional ℝ B] (h : N.CP) :
    Path (channel N e u) (fun t => channel (D.add N t) e u) := by
  refine ⟨?_,fun t => valid _ _ _ (D.cp N h t),fun _ => rfl,?_⟩
  · have he : (channel (D.add N 0) e u).amp = (channel N e u).amp := by
      funext x
      change B at x
      rw [D.amplitude]
      simp
    exact congrArg (Wire.mk (channel N e u).gain) he
  intro x
  change B at x
  let F (t : ℝ) := Complex.exp (-((max t 0 : ℝ) : ℂ) * D.Q x x / 2) * (channel N e u).amp x
  have hc : Continuous F := by unfold F; fun_prop
  have ht : F 0 = (channel N e u).amp x := by simp [F]
  simp_rw [D.amplitude]
  have he : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hc.continuousWithinAt
  rw [ht] at he
  exact he

end Noise
end GaussianActivation.Sensitivity

namespace GaussianActivation.Sensitivity
open Boson Oscillator Filter
open scoped Topology ENNReal

variable {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {κ : ℝ} (N : Gaussian A B) (D : Noise Fixed.Modes)

def helper (κ t : ℝ) := channel (D.add (Strength.H κ) t) Boson.axes Boson.axes

theorem helper_valid (hk : 0 < κ) (t : ℝ) : (helper D κ t).Valid :=
  valid _ _ _ (D.cp _ (Strength.cp hk) t)

theorem helper_zero (hk : 0 < κ) (t : ℝ) : vanishes (helper D κ t) :=
  (zero_iff pairModes pairModes (helper_valid D hk t)).mpr
    (gaussian_zero _ _ _ (D.cp _ (Strength.cp hk) t) (D.ppt _ (Strength.ppt hk) t))

theorem survives (hk : 0 < κ) (h : N.CP) (ht : ¬N.PPT) :
    ∀ᶠ t in 𝓝[>] 0, ∀ E : ℝ, 0 < E →
      0 < Boson.Q ((process N).prod (helper D κ t)) E ∧
      0 < Boson.P ((process N).prod (helper D κ t)) E := by
  obtain ⟨G,x,w,O,⟨b,c,hb,hc⟩,hs⟩ := Strength.witness hk N h ht
  have ha := (physical_alphabet N hk h).place hc
  have hp := (Path.constant (process_valid h)).prod
    (D.path (Strength.H κ) Boson.axes Boson.axes (Strength.cp hk))
  exact stability hp ((finiteModes A).prod pairModes) ((finiteModes B).prod pairModes)
    hb ha hs

/-- One interval for every positive finite budget. The interval may
depend on the partner, the positive strength and the noise covariance. -/
theorem added_noise (hk : 0 < κ) (h : N.CP) (ht : ¬N.PPT) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ →
      (D.add (Strength.H κ) t).CP ∧ (D.add (Strength.H κ) t).PPT ∧
      vanishes (helper D κ t) ∧ ∀ E : ℝ, 0 < E → ∀ p : Purpose,
        0 < p.supremum ((process N).prod (helper D κ t)) (some E) := by
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (survives N D hk h ht)
  refine ⟨δ,hδ,fun t hl hu =>
    ⟨D.cp _ (Strength.cp hk) _,D.ppt _ (Strength.ppt hk) _,helper_zero D hk _,?_⟩⟩
  intro E he p
  rcases hl.eq_or_lt with rfl|hp
  · have hz : helper D κ 0 = Hκ κ :=
      (D.path (Strength.H κ) Boson.axes Boson.axes (Strength.cp hk)).zero
    rw [hz]
    exact (universal N h hk he p).mpr ht
  have ha := hh (show t ∈ Set.Ioo 0 δ from ⟨hp,hu⟩) E he
  rw [p.capacity_eq ((finiteModes A).prod pairModes) ((finiteModes B).prod pairModes)
    ((process_valid h).prod (helper_valid D hk t))]
  cases p
  · exact ha.1
  · exact ha.2

end GaussianActivation.Sensitivity

namespace GaussianActivation.Oscillator.Chart
open Boson Tensor
open scoped InnerProductSpace ComplexConjugate

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    {X : System} (C : Chart X A)

def displace (x : A) := push (C.weyl.W (C.test x)).toContinuousLinearMap

lemma displace_symbol (x y : A) (ρ : Trace C.Space) :
    C.symbol (C.displace x ρ) (C.test y) =
      phase x y * phase x y * C.symbol ρ (C.test y) := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  let U := lifts I C.weyl
  rw [displace,push_dyad,C.symbol_dyad,C.symbol_dyad]
  change ⟪U.W (C.test x) u,U.W (C.test y) (U.W (C.test x) v)⟫_ℂ = _
  have hh : X.phase (C.test x) (C.test y + C.test x) = phase x y := by
    rw [← map_add,C.ccr,phase,inner_add_right,Complex.add_im,ip_square,Complex.ofReal_im,
      add_zero,phase]
  rw [U.mul,inner_smul_right,U.pairing C.law,hh,add_sub_cancel_right,C.ccr,mul_assoc]

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Sensitivity.Noise
open Boson Oscillator MeasureTheory
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (D : Noise B)

abbrev ClassicalSpace (B : Type) [NormedAddCommGroup B] [InnerProductSpace ℂ B] :=
  Ket (Fin (Module.finrank ℝ B))

omit [FiniteDimensional ℝ B] in
lemma positive : D.Q.Positive := by
  intro x y
  rw [D.real,mul_zero]
  exact add_nonneg (D.psd _) (D.psd _)

def linear : B →L[ℝ] ClassicalSpace B :=
  (OneWay.finite_gram D.Q D.positive).choose.toContinuousLinearMap

lemma linear_inner (x y : B) : ⟪D.linear x,D.linear y⟫_ℂ = D.Q x y :=
  (OneWay.finite_gram D.Q D.positive).choose_spec _ _

def shift (t : ℝ) (z : ClassicalSpace B) : B :=
  (Real.sqrt (2*t)/2) • (-Complex.I) • D.linear.adjoint (Complex.I • z)

lemma phase_shift (t : ℝ) (z : ClassicalSpace B) (x : B) :
    Oscillator.phase (D.shift t z) x * Oscillator.phase (D.shift t z) x =
      Oscillator.phase z (Real.sqrt (2*t) • D.linear x) := by
  have hh : (⟪D.shift t z,x⟫_ℂ).im = (Real.sqrt (2*t)/2)*(⟪z,D.linear x⟫_ℂ).im := by
    rw [← quarter,shift,smul_comm Complex.I (Real.sqrt (2*t)/2),smul_smul,
      mul_neg,Complex.I_mul_I,neg_neg,one_smul,real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left,quarter]
  unfold Oscillator.phase
  rw [← Complex.exp_add,hh,← Complex.coe_smul,inner_smul_right,Complex.im_ofReal_mul]
  congr 1
  push_cast
  ring

lemma noise_gaussian {t : ℝ} (ht : 0 ≤ t) (x : B) :
    Complex.exp (-((‖Real.sqrt (2*t) • D.linear x‖:ℂ)^2)/4) =
      Complex.exp (-(t:ℂ)*D.Q x x/2) := by
  have hh := D.linear_inner x x
  rw [ip_square] at hh
  rw [← Complex.ofReal_pow,norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity),Complex.ofReal_mul,hh]
  congr 1
  push_cast
  ring

end GaussianActivation.Sensitivity.Noise

namespace GaussianActivation.Oscillator
open Boson MeasureTheory
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def density (z : A) : ℝ :=
  (Real.pi ^ ((Module.finrank ℝ A : ℝ)/2))⁻¹ * Real.exp (-‖z‖^2)

lemma density_pos (z : A) : 0 < density z := by
  unfold density
  positivity

lemma density_complex (z : A) : (density z : ℂ) =
    (mass A)⁻¹ * Complex.exp (-((‖z‖:ℂ)^2)) := by
  rw [density,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_cpow Real.pi_pos.le,
    Complex.ofReal_exp]
  simp [mass]

variable [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

lemma density_transform (v : A) :
    ∫ z, (density z : ℂ) * phase z v = Complex.exp (-((‖v‖:ℂ)^2)/4) := by
  simp_rw [density_complex,mul_assoc]
  rw [integral_const_mul,window,inv_mul_cancel_left₀ (mass_ne_zero A)]

lemma density_mass :
    ∫ z : A, density z = 1 := by
  have h := density_transform (0:A)
  simp only [phase,inner_zero_right,Complex.zero_im,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,neg_zero,zero_div] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma density_integrable : Integrable (density (A := A)) := by
  by_contra h
  have ht := integral_undef h
  rw [density_mass] at ht
  exact one_ne_zero ht

end GaussianActivation.Oscillator

namespace GaussianActivation.Sensitivity.Noise
open Boson Oscillator MeasureTheory
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (D : Noise B) (N : Gaussian A B) (e : I → A) (u : J → B)

theorem random_shift (ρ : Trace (standard u).Space) {t : ℝ} (ht : 0 ≤ t) (x : B) :
    ∫ z : ClassicalSpace B, (density z : ℂ) *
        (standard u).symbol ((standard u).displace (D.shift t z) ρ) x =
      Complex.exp (-(t:ℂ) * D.Q x x / 2) * (standard u).symbol ρ x := by
  have he (z : ClassicalSpace B) :
      (standard u).symbol ((standard u).displace (D.shift t z) ρ) x =
      Oscillator.phase z (Real.sqrt (2*t) • D.linear x) * (standard u).symbol ρ x := by
    rw [← D.phase_shift]
    exact (standard u).displace_symbol _ _ _
  simp_rw [he,← mul_assoc]
  rw [integral_mul_const,density_transform,D.noise_gaussian ht]

/-- On every trace-class input the perturbed channel is precisely the
Gaussian average of the displaced outputs. Testing Weyl observables
determines the trace class uniquely. -/
theorem shift_channel {t : ℝ} (ht : 0 ≤ t)
    {S T : Channel (standard e).Space (standard u).Space}
    (hS : IsAction (standard e) (standard u) (channel N e u) S.T)
    (hT : IsAction (standard e) (standard u) (channel (D.add N t) e u) T.T)
    (ρ : Trace (standard e).Space) :
    ∀ σ : Trace (standard u).Space, σ = T.T ρ ↔ ∀ x : B,
      (standard u).symbol σ x =
      ∫ z : ClassicalSpace B, (density z : ℂ) *
        (standard u).symbol ((standard u).displace (D.shift t z) (S.T ρ)) x := by
  have h (x : B) : (standard u).symbol (T.T ρ) x =
      ∫ z : ClassicalSpace B, (density z : ℂ) *
        (standard u).symbol ((standard u).displace (D.shift t z) (S.T ρ)) x := by
    erw [D.random_shift u _ ht,hT,hS,D.displacement N e u t x ((standard e).symbol ρ),max_eq_left ht]
  intro σ
  refine ⟨fun he => he.symm ▸ h,fun hσ => (standard u).injective ?_⟩
  funext x
  exact (hσ x).trans (h x).symm

end GaussianActivation.Sensitivity.Noise

end
