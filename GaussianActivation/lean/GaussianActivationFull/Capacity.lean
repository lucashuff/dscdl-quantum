module

public import GaussianActivationFull.Photons

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)

def Chart.prod : Chart (X.prod Y) (WithLp 2 (A × B)) where
  test := (WithLp.prodContinuousLinearEquiv 2 ℂ A B).toLinearEquiv.toAddEquiv.trans
    (C.test.prodCongr D.test)
  cont := (C.cont.prodMap D.cont).comp (WithLp.prodContinuousLinearEquiv 2 ℂ A B).continuous
  inv := (WithLp.prodContinuousLinearEquiv 2 ℂ A B).symm.continuous.comp (C.inv.prodMap D.inv)
  law := C.law.prod D.law
  ccr x y := by
    change X.phase (C.test x.ofLp.1) (C.test y.ofLp.1) *
      Y.phase (D.test x.ofLp.2) (D.test y.ofLp.2) = phase x y
    rw [C.ccr,D.ccr,phase,phase,phase,WithLp.prod_inner_apply,Complex.add_im,
      Complex.ofReal_add,add_mul,Complex.exp_add]

@[simp] lemma Chart.prod_test (x : WithLp 2 (A × B)) :
    (C.prod D).test x = (C.test x.ofLp.1,D.test x.ofLp.2) := rfl

def Axes.prod (a : Axes C) (b : Axes D) : Axes (C.prod D) where
  modes := a.modes ⊕ b.modes
  basis := a.basis.prod b.basis
  labels := (Equiv.sumCongr a.labels b.labels).trans (Equiv.sumSumSumComm _ _ _ _)
  coord := by
    intro i t
    change X.Axis ⊕ Y.Axis at i
    cases i with
    | inl i =>
      change (X.line i t,0) = _
      rw [a.coord]
      change (_,_) = (C.prod D).test (t • axesOf (a.basis.prod b.basis)
        (Equiv.sumSumSumComm _ _ _ _ (Sum.inl (a.labels i))))
      cases a.labels i <;> simp [axesOf,Equiv.sumSumSumComm]
    | inr i =>
      change (0,Y.line i t) = _
      rw [b.coord]
      change (_,_) = (C.prod D).test (t • axesOf (a.basis.prod b.basis)
        (Equiv.sumSumSumComm _ _ _ _ (Sum.inr (b.labels i))))
      cases b.labels i <;> simp [axesOf,Equiv.sumSumSumComm]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson
open scoped InnerProductSpace ComplexOrder ComplexConjugate

def trivial : Chart System.unit (Ket Empty) where
  test := {
    toFun := fun _ => ()
    invFun := fun _ => 0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  cont := continuous_const
  inv := continuous_const
  law := Law.unit
  ccr x y := by
    change 1 = phase x y
    rw [Subsingleton.elim x 0,phase,inner_zero_left]
    simp

def trivialAxes : Axes trivial where
  modes := Empty
  basis := EuclideanSpace.basisFun Empty ℂ
  labels := Equiv.equivOfIsEmpty Empty _
  coord i := nomatch i

/-- A finite number of oscillator modes, retaining the actual input
coordinate system and quadrature axes. -/
structure Modes (X : System) where
  A : Type
  [norm : NormedAddCommGroup A]
  [ip : InnerProductSpace ℂ A]
  [finite : FiniteDimensional ℝ A]
  chart : Chart X A
  axes : Axes chart

attribute [instance] Modes.norm Modes.ip Modes.finite

namespace Modes

def unit : Modes System.unit := { A := Ket Empty, chart := trivial, axes := trivialAxes }

def standard {A I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℂ A] [Fintype I] (e : OrthonormalBasis I ℂ A) : Modes (modes e) :=
  by
  letI : FiniteDimensional ℝ A := Module.Finite.trans ℂ A
  exact { A := A, chart := Oscillator.standard e, axes := ordinary e }

variable {X Y : System}

def prod (M : Modes X) (N : Modes Y) : Modes (X.prod Y) :=
  { A := WithLp 2 (M.A × N.A), chart := M.chart.prod N.chart, axes := Axes.prod _ _ M.axes N.axes }

theorem grouped {U V : System} {N : Wire X Y} {J : Wire U V} {n : ℕ}
    (M : Modes X) (R : Modes Y) (h : Block N J n) :
    Nonempty (Modes U) ∧ Nonempty (Modes V) := by
  induction h with
  | zero => exact ⟨⟨unit⟩,⟨unit⟩⟩
  | one => exact ⟨⟨M⟩,⟨R⟩⟩
  | tensor _ _ h k =>
    obtain ⟨⟨u⟩,⟨v⟩⟩ := h
    obtain ⟨⟨w⟩,⟨z⟩⟩ := k
    exact ⟨⟨u.prod w⟩,⟨v.prod z⟩⟩

end Modes
end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Tensor
open scoped InnerProductSpace ComplexConjugate

variable {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma inner_place (x y : H) (a b : Tensor I ℂ) :
    ⟪place I x a,place I y b⟫_ℂ = ⟪a,b⟫_ℂ * ⟪x,y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [place_apply,place_apply,inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

lemma norm_place (x : H) (a : Tensor I ℂ) : ‖place I x a‖ = ‖a‖ * ‖x‖ := by
  have h := inner_place x x a a
  rw [ip_square,ip_square,ip_square,← Complex.ofReal_mul,Complex.ofReal_inj,← mul_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

def embed (a : Tensor I ℂ) : H →L[ℂ] Tensor I H :=
  LinearMap.mkContinuous {
    toFun := fun x => place I x a
    map_add' := fun x y => ext fun i => smul_add (a i) x y
    map_smul' := fun c x => ext fun i => smul_comm (a i) c x } ‖a‖
    (fun x => le_of_eq (norm_place x a))

lemma embed_apply (a : Tensor I ℂ) (x : H) : embed a x = place I x a := rfl

end GaussianActivation.Oscillator.Tensor

namespace GaussianActivation.Oscillator.Chart
open Boson Boson.PositiveKernel Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B I : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space)

lemma prod_inner (x x' : X.V) (y y' : Y.V) :
    ⟪(C.prod D).ket (x,y),(C.prod D).ket (x',y')⟫_ℂ =
      ⟪C.ket x,C.ket x'⟫_ℂ * ⟪D.ket y,D.ket y'⟫_ℂ := by
  erw [(C.prod D).ket_inner (x,y) (x',y'),C.ket_inner,D.ket_inner,gaussian_ip,gaussian_ip,gaussian_ip]
  let z := (C.prod D).test.symm ((x',y')-(x,y))
  change (X.phase x x' * Y.phase y y') * Complex.exp (-⟪z,z⟫_ℂ / 2) = _
  rw [WithLp.prod_inner_apply,neg_add,add_div,Complex.exp_add]
  change _ * (Complex.exp (-Form.vacuum A (C.test.symm (x'-x)) (C.test.symm (x'-x)) / 2) *
    Complex.exp (-Form.vacuum B (D.test.symm (y'-y)) (D.test.symm (y'-y)) / 2)) = _
  ring

lemma ket_total {w : Tensor I D.Space}
    (h : ∀ x y, ⟪place I (D.ket y) (b.repr (C.ket x)),w⟫_ℂ = 0) : w = 0 := by
  classical
  have hv (y : Y.V) : ∀ u, ⟪place I (D.ket y) (b.repr u),w⟫_ℂ = 0 := by
    refine C.by_kets (p := fun u => ⟪place I (D.ket y) (b.repr u),w⟫_ℂ = 0)
      (isClosed_eq (((place I (D.ket y)).continuous.comp b.repr.continuous).inner
        continuous_const) continuous_const) (by simp) ?_ ?_ (fun x => h x y)
    · intro u v hu hv
      rw [map_add,map_add,inner_add_left,hu,hv,add_zero]
    · intro c u hu
      rw [map_smul,map_smul,inner_smul_left,hu,mul_zero]
  apply Tensor.ext
  intro i
  apply D.ext_kets
  intro y
  have hh := hv y (b.repr.symm (incl i 1))
  rw [b.repr.apply_symm_apply,place_single,incl_apply,lp.inner_single_left] at hh
  exact hh.trans (inner_zero_right _).symm

theorem tensor_exists :
    ∃ T : (C.prod D).Space ≃ₗᵢ[ℂ] Tensor I D.Space, ∀ x y,
      T ((C.prod D).ket (x,y)) = place I (D.ket y) (b.repr (C.ket x)) := by
  obtain ⟨T,hT⟩ := PositiveKernel.isometry (g := (C.prod D).gram)
    (fun p : Unit × (X.prod Y).V => place I (D.ket p.2.2) (b.repr (C.ket p.2.1))) (by
      intro p q
      rw [inner_place,b.repr.inner_map_map,← prod_inner]
      exact ray_ip _ _)
  let K := LinearMap.range T.toLinearMap
  have hc : IsClosed (K : Set (Tensor I D.Space)) := T.isometry.isClosedEmbedding.isClosed_range
  let : CompleteSpace K := hc.completeSpace_coe
  have hu : Function.Surjective T := by
    intro w
    have he : w - K.starProjection w = 0 := by
      apply ket_total C D b
      intro x y
      exact (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal w) _
        ⟨(C.prod D).ket (x,y),hT ((),x,y)⟩
    rw [sub_eq_zero.mp he]
    exact K.starProjection_apply_mem w
  exact ⟨LinearIsometryEquiv.ofSurjective T hu,fun x y => hT ((),x,y)⟩

def tensor := (C.tensor_exists D b).choose

lemma tensor_ket (x : X.V) (y : Y.V) :
    C.tensor D b ((C.prod D).ket (x,y)) = place I (D.ket y) (b.repr (C.ket x)) :=
  (C.tensor_exists D b).choose_spec x y

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Boson.PositiveKernel Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B I : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space)

lemma tensor_weyl (x : X.V) (y : Y.V) (v : C.Space) (w : D.Space) :
    (C.prod D).weyl.W (x,y) ((C.tensor D b).symm (place I w (b.repr v))) =
    (C.tensor D b).symm (place I (D.weyl.W y w) (b.repr (C.weyl.W x v))) := by
  let W := (C.prod D).weyl.W (x,y)
  let U := (C.tensor D b).symm
  let P (v : C.Space) (w : D.Space) :=
    W (U (place I w (b.repr v))) = U (place I (D.weyl.W y w) (b.repr (C.weyl.W x v)))
  refine C.by_kets (p := fun u => P u w) ?_ ?_ ?_ ?_ ?_ v
  · unfold P
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp [P]
  · intro u z hu hz
    unfold P at *
    rw [map_add,map_add,map_add,map_add,hu,hz,map_add,map_add,map_add,map_add]
  · intro c u hu
    unfold P at *
    rw [map_smul,map_smul,map_smul,map_smul,hu,map_smul,map_smul,map_smul,map_smul]
  intro a
  let Q (z : D.Space) := W (U (embed (b.repr (C.ket a)) z)) =
    U (embed (b.repr (C.weyl.W x (C.ket a))) (D.weyl.W y z))
  refine D.by_kets (p := Q) ?_ ?_ ?_ ?_ ?_ w
  · unfold Q
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp [Q]
  · intro u z hu hz
    unfold Q at *
    rw [map_add,map_add,map_add,hu,hz,map_add,map_add,map_add]
  · intro c u hu
    unfold Q at *
    rw [map_smul,map_smul,map_smul,hu,map_smul,map_smul,map_smul]
  intro d
  unfold Q W U
  rw [embed_apply,← C.tensor_ket D b,(C.tensor D b).symm_apply_apply,C.weyl_ket,D.weyl_ket,
    map_smul,map_smul,map_smul,embed_apply,map_smul,map_smul,← C.tensor_ket D b,
    (C.tensor D b).symm_apply_apply,smul_smul]
  rw [mul_comm (Y.phase d y)]
  exact (C.prod D).weyl_ket (x,y) (a,d)

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator.Chart
open Boson Boson.PositiveKernel Tensor
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {X Y : System} {A B I : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (b : HilbertBasis I ℂ C.Space)

def vector (u : C.Space) (v : D.Space) : (C.prod D).Space :=
  (C.tensor D b).symm (place I v (b.repr u))

lemma vector_inner (u u' : C.Space) (v v' : D.Space) :
    ⟪C.vector D b u v,C.vector D b u' v'⟫_ℂ = ⟪u,u'⟫_ℂ * ⟪v,v'⟫_ℂ := by
  rw [vector,vector,LinearIsometryEquiv.inner_map_map,inner_place,b.repr.inner_map_map]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

def product (ρ : Trace C.Space) (σ : Trace D.Space) : Trace (C.prod D).Space :=
  (trace_retraction (C.prod D)).choose (fun p => C.symbol ρ p.1 * D.symbol σ p.2)

theorem product_symbol (ρ : Trace C.Space) (σ : Trace D.Space) :
    (C.prod D).symbol (C.product D ρ σ) = fun p => C.symbol ρ p.1 * D.symbol σ p.2 := by
  obtain ⟨ρ,hρ,rfl⟩ := mixed ρ
  obtain ⟨σ,hσ,rfl⟩ := mixed σ
  obtain ⟨ω,⟨_,he⟩,_⟩ := (matrix_trace_bochner (C.prod D) _).mp
    ((C.normal hρ).tensor (D.normal hσ))
  have hh : (C.prod D).symbol (ω (true,true) (false,false)) =
      (fun p => C.symbol (ρ true false) p.1 * D.symbol (σ true false) p.2) :=
    congrFun (congrFun he (true,true)) (false,false)
  unfold product
  rw [← hh,(trace_retraction (C.prod D)).choose_spec.1]

lemma product_pure (u u' : C.Space) (v v' : D.Space) :
    C.product D (pure u u') (pure v v') = pure (C.vector D b u v) (C.vector D b u' v') := by
  apply (C.prod D).injective
  rw [product_symbol]
  funext p
  rcases p with ⟨x,y⟩
  change (pure u u').val (C.weyl.W x).toContinuousLinearMap *
      (pure v v').val (D.weyl.W y).toContinuousLinearMap =
    (pure (C.vector D b u v) (C.vector D b u' v')).val
      ((C.prod D).weyl.W (x,y)).toContinuousLinearMap
  rw [pure_eval,pure_eval,pure_eval]
  exact ((congrArg (inner ℂ (C.vector D b u v)) (C.tensor_weyl D b x y u' v')).trans
    (C.vector_inner D b u _ v _)).symm

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Boson

variable {X Y U V : System} {N : Wire X Y} {M : Wire U V}
    (C : Modes X) (D : Modes Y) (E : Modes U) (F : Modes V)
    {S : Channel C.chart.Space D.chart.Space}
    {T : Channel E.chart.Space F.chart.Space}
    {J : Channel (C.chart.prod E.chart).Space (D.chart.prod F.chart).Space}

theorem parallel_action (hS : IsAction C.chart D.chart N S.T)
    (hT : IsAction E.chart F.chart M T.T)
    (hJ : IsAction (C.chart.prod E.chart) (D.chart.prod F.chart) (N.prod M) J.T)
    (ρ : Trace C.chart.Space) (σ : Trace E.chart.Space) :
    J.T (C.chart.product E.chart ρ σ) = D.chart.product F.chart (S.T ρ) (T.T σ) := by
  apply (D.chart.prod F.chart).injective
  rw [hJ,Chart.product_symbol,Chart.product_symbol,hS,hT]
  funext p
  exact mul_mul_mul_comm _ _ _ _

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson

variable {X Y Z T : System} {N : Wire X Y} {K : Wire Z T}
    {L : Type} {d : ℕ} {c : Option ℝ} {ε : ℝ}

def fill (X : System) {Z : System} (g : Z.V → ℂ) :
    (X.V → ℂ) →ₗ[ℂ] ((X.prod Z).V → ℂ) where
  toFun f p := f p.1 * g p.2
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _

def omitRight (Y T : System) : ((Y.prod T).V → ℂ) →ₗ[ℂ] (Y.V → ℂ) where
  toFun f y := f (y,0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma omit_normal {f : Family (Y.prod T) L} (h : Normal (Y.prod T) f) :
    Normal Y (fun i j => omitRight Y T (f i j)) := by
  refine ⟨fun i j => (h.cont i j).comp (continuous_id.prodMk continuous_const),?_⟩
  intro I _ a x
  convert h.pos a (fun i => (x i,0)) using 1
  ext i j
  change Y.phase (x i) (x j) * f (a i) (a j) (x j - x i,0) =
    (Y.phase (x i) (x j)*T.phase 0 0) * f (a i) (a j) (x j - x i,0-0)
  rw [T.diag,mul_one,sub_self]

variable {g : Z.V → ℂ}

lemma fill_normal (hg : Normal Z (fun _ _ : Unit => g)) {f : Family X L} (hf : Normal X f) :
    Normal (X.prod Z) (fun i j => fill X (Z := Z) g (f i j)) :=
  (hf.tensor hg).restrict (fun i => (i,()))

lemma fill_cost (h0 : g 0 = 1) (he : HasEnergy Z g 0) {f : Fin d → X.V → ℂ}
    (h : Budget X f c) : Budget (X.prod Z) (fun i => fill X (Z := Z) g (f i)) c := by
  cases c with
  | none => trivial
  | some b =>
    obtain ⟨z,hz,hb⟩ := h
    refine ⟨z,?_,hb⟩
    have hh := hz.prod he
    rw [h0,mul_one,mul_zero,add_zero] at hh
    simp only [Finset.sum_mul] at hh
    exact hh

lemma fill_action (N : Wire X Y) (hk : K.Valid) (h0 : g 0 = 1) (f : X.V → ℂ) :
    omitRight Y T ((N.prod K).act (fill X (Z := Z) g f)) = N.act f := by
  funext y
  have hh := hk.unital g
  change (N.amp y * K.amp 0) * (f (N.gain y) * g (K.gain 0)) = N.amp y * f (N.gain y)
  rw [mul_mul_mul_comm,show K.amp 0 * g (K.gain 0) = 1 from hh.trans h0,mul_one]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson

variable {X Y Z T : System} {N : Wire X Y} {K : Wire Z T}
    {d : ℕ} {c : Option ℝ} {ε : ℝ} {g : Z.V → ℂ}

def padding (R : Decoder Y (Fin d)) (T : System) : Decoder (Y.prod T) (Fin d) :=
  (R.tensor (discard T)).relabel (Equiv.prodUnique (Fin d) Unit).symm

lemma pad_read (R : Decoder Y (Fin d)) (hk : K.Valid) (h0 : g 0 = 1) (f : X.V → ℂ) :
    (padding R T).read ((N.prod K).act (fill X (Z := Z) g f)) = R.read (N.act f) :=
  congrArg R.read (fill_action N hk h0 f)

lemma pad_split (hk : K.Valid) (hg : Normal Z (fun _ _ : Unit => g)) (h0 : g 0 = 1)
    {U} (h : Split (N.prod K) U) :
    Split N ((omitRight Y T).comp (U.comp (fill X (Z := Z) g))) := by
  intro L f hf
  obtain ⟨hp,hq⟩ := h _ (fill_normal hg hf)
  refine ⟨omit_normal hp,?_⟩
  have hh := omit_normal hq
  simp only [map_sub,fill_action N hk h0] at hh
  exact hh

theorem pad_quantum (hk : K.Valid) (hz : HasVacuum Z) (h : QuantumCode N d c ε) :
    QuantumCode (N.prod K) d c ε := by
  obtain ⟨g,hg,h0,he⟩ := hz
  obtain ⟨f,R,hf,ht,hc,hr⟩ := h
  let F := fun i j => fill X (Z := Z) g (f i j)
  refine ⟨F,padding R T,fill_normal hg hf,?_,fill_cost h0 he hc,?_⟩
  · intro i j
    change f i j 0 * g 0 = _
    rw [ht,h0,mul_one]
  have hh : (padding R T).output ((N.prod K).run F) = R.output (N.run f) := by
    ext i j
    exact congrArg (fun z => z i.2 j.2) (pad_read (N := N) R hk h0 (f i.1 j.1))
  rwa [hh]

theorem pad_private (hk : K.Valid) (hz : HasVacuum Z) (h : PrivateCode N d c ε) :
    PrivateCode (N.prod K) d c ε := by
  obtain ⟨g,hg,h0,he⟩ := hz
  obtain ⟨f,R,hf,ht,hc,hr,hs⟩ := h
  refine ⟨fun i => fill X (Z := Z) g (f i),padding R T,
    fun i => fill_normal hg (hf i),?_,fill_cost h0 he hc,?_,?_⟩
  · intro i
    change f i 0 * g 0 = _
    rw [ht,h0,mul_one]
  · simp only [Correct,pad_read R hk h0]
    exact hr
  intro U hu
  exact hs _ (fun i => pad_split hk hg h0 (hu i))

lemma Modes.vacuum (C : Modes X) : HasVacuum X := by
  refine ⟨C.chart.vac () (),C.chart.vacuum_normal,?_,?_⟩
  · simp [Chart.vac,gaussian_zero]
  have h := C.axes.ket_energy 0 0
  simp only [map_zero,Chart.vac_eval,photons,inner_zero_left,zero_mul] at h
  exact h

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson

inductive Purpose
  | quantum | confidential

namespace Purpose
variable {X Y : System} {N : Wire X Y} {d : ℕ} {c : Option ℝ} {ε δ : ℝ}
  (p : Purpose)

def task : Task :=
  match p with
  | quantum => QuantumCode
  | confidential => PrivateCode

/-- Codes on an exact block, with the given total mean photon constraint.
The receiving and environment spaces are the outputs of an isometric channel. -/
def realizes (N : Wire X Y) (d : ℕ) (c : Option ℝ) (ε : ℝ) : Prop :=
  ∃ (C : Modes X) (D : Modes Y) (I : Type)
    (V : C.chart.Space →ₗᵢ[ℂ] Tensor I D.chart.Space),
    IsAction C.chart D.chart N (marginal V).T ∧
    match p with
    | quantum => Quantum (marginal V) d (numberBudget C.chart d c) ε
    | confidential => ∃ (J : Type) (b : HilbertBasis J ℂ D.chart.Space),
        Private b V d (numberBudget C.chart d c) ε

lemma mono (he : ε ≤ δ) (h : p.task N d c ε) : p.task N d c δ := by
  cases p with
  | quantum =>
    obtain ⟨f,R,hf,ht,hc,hr⟩ := h
    exact ⟨f,R,hf,ht,hc,(sub_le_sub_left he _).trans hr⟩
  | confidential =>
    obtain ⟨f,R,hf,ht,hc,hr,hs⟩ := h
    exact ⟨f,R,hf,ht,hc,(mul_le_mul_of_nonneg_left (sub_le_sub_left he _)
      (Nat.cast_nonneg _)).trans hr,fun U hU => (hs U hU).trans
        (mul_le_mul_of_nonneg_left he (sq_nonneg _))⟩

theorem physical (A : Modes X) (B : Modes Y) (hv : N.Valid) (hd : 0 < d) :
    p.task N d c ε ↔ p.realizes N d c ε := by
  constructor
  · intro h
    obtain ⟨I,V,hV,_⟩ := minimal_dilation A.chart B.chart hv
    refine ⟨A,B,I,V,hV,?_⟩
    cases p with
    | quantum => exact (quantum_physical A.chart A.axes B.chart hV _ _ _).mp h
    | confidential =>
      obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ B.chart.Space
      exact ⟨J,b,(private_physical A.chart A.axes B.chart b hv hV hd _ _).mp h⟩
  rintro ⟨C,D,I,V,hV,h⟩
  cases p with
  | quantum => exact (quantum_physical C.chart C.axes D.chart hV _ _ _).mpr h
  | confidential =>
    obtain ⟨J,b,hb⟩ := h
    exact (private_physical C.chart C.axes D.chart b hv hV hd _ _).mpr hb

end Purpose
end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Purpose
open Boson Filter
open scoped Topology ENNReal

variable {X Y : System} {N : Wire X Y} (p : Purpose)

lemma copies (N : Wire X Y) (n : ℕ) :
    ∃ (U V : System) (J : Wire U V), Block N J n := by
  induction n with
  | zero => exact ⟨_,_,_,.zero⟩
  | succ n ih =>
    obtain ⟨_,_,_,h⟩ := ih
    exact ⟨_,_,_,h.tensor .one⟩

theorem exact_length (A : Modes X) (B : Modes Y) (hv : N.Valid) {b d n : ℕ} {c : Option ℝ}
    {ε : ℝ} {U V : System} {J : Wire U V} (h : Block N J b) (hb : b ≤ n)
    (hd : 0 < d) (hg : p.task J d c ε) :
    ∃ (Z T : System) (M : Wire Z T), Block N M n ∧ p.realizes M d c ε := by
  obtain ⟨W,R,K,hk⟩ := copies N (n-b)
  obtain ⟨⟨C⟩,⟨D⟩⟩ := Modes.grouped A B h
  obtain ⟨⟨E⟩,⟨F⟩⟩ := Modes.grouped A B hk
  have hn := h.tensor hk
  rw [Nat.add_sub_of_le hb] at hn
  refine ⟨_,_,_,hn,(p.physical (C.prod E) (D.prod F) (hn.valid hv) hd).mp ?_⟩
  cases p with
  | quantum => exact pad_quantum (hk.valid hv) E.vacuum hg
  | confidential => exact pad_private (hk.valid hv) E.vacuum hg

/-- Select tolerances on the original sequence of lengths, without
restricting codes to a subsequence. -/
theorem diagonal (P : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ n in atTop, P n i) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, P n (k n) := by
  classical
  let s (n : ℕ) := (Finset.range (n+1)).filter (P n)
  let k (n : ℕ) := if hh : (s n).Nonempty then (s n).max' hh else 0
  have he (i : ℕ) : ∀ᶠ n in atTop, i ≤ k n ∧ P n (k n) := by
    filter_upwards [eventually_ge_atTop i,h i] with n hn hp
    have hm : i ∈ s n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
    have hh : (s n).Nonempty := ⟨_,hm⟩
    dsimp only [k]
    rw [dite_eq_left hh]
    exact ⟨Finset.le_max' _ i hm,(Finset.mem_filter.mp (Finset.max'_mem _ hh)).2⟩
  exact ⟨k,tendsto_atTop.2 (fun i => (he i).mono fun _ h => h.1),
    (he 0).mono fun _ h => h.2⟩

def cost (E : Option ℝ) (n : ℕ) := E.map ((n:ℝ) * ·)

def legacy (N : Wire X Y) (E : Option ℝ) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (U V : System) (M : Wire U V) (b d : ℕ),
      Block N M b ∧ b ≤ n ∧ 1 ≤ d ∧ r*n*Real.log 2 ≤ Real.log d ∧
        p.task M d (cost E n) ε

/-- The usual asymptotic convention. One sequence at all sufficiently
large exact blocklengths, vanishing error, liminf of the bit rate at least r. -/
def achievable (N : Wire X Y) (E : Option ℝ) (r : ℝ) :=
  ∃ (d : ℕ → ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 ≤ ε n ∧ 0 < d n ∧
      ∃ (U V : System) (M : Wire U V), Block N M n ∧ p.realizes M (d n) (cost E n) (ε n)) ∧
    ∀ a : ℝ, a < r → ∀ᶠ n in atTop, a*n*Real.log 2 ≤ Real.log (d n)

variable {E : Option ℝ} {r : ℝ}

theorem to_sequence (A : Modes X) (B : Modes Y) (hv : N.Valid)
    (h : p.legacy N E r) : p.achievable N E r := by
  let t (i : ℕ) := (1:ℝ) / (i+1)
  have ht (i : ℕ) : 0 < t i := by unfold t; positivity
  let G (i n d : ℕ) := 0 < d ∧ r*n*Real.log 2 ≤ Real.log d ∧
      ∃ (U V : System) (M : Wire U V), Block N M n ∧ p.realizes M d (cost E n) (t i)
  have hh (i : ℕ) : ∀ᶠ n in atTop, ∃ d, G i n d := by
    filter_upwards [h _ (ht i)] with n hn
    obtain ⟨U,V,M,b,d,hb,hl,hd,hr,hg⟩ := hn
    exact ⟨d,hd,hr,p.exact_length A B hv hb hl hd hg⟩
  obtain ⟨k,hk,hg⟩ := diagonal (fun n i => ∃ d, G i n d) hh
  classical
  let d (n : ℕ) := if hd : ∃ j, G (k n) n j then hd.choose else 1
  have he : ∀ᶠ n in atTop, G (k n) n (d n) := by
    filter_upwards [hg] with n hn
    simp only [d,dite_eq_left hn]
    exact hn.choose_spec
  refine ⟨d,t ∘ k,tendsto_one_div_add_atTop_nhds_zero_nat.comp hk,?_,?_⟩
  · exact he.mono fun n hn => ⟨(ht (k n)).le,hn.1,hn.2.2⟩
  intro a ha
  filter_upwards [he] with n hn
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg n))
    (Real.log_nonneg (by norm_num))).trans hn.2.1

theorem of_sequence (A : Modes X) (B : Modes Y) (hv : N.Valid)
    (h : p.achievable N E r) {a : ℝ} (ha : a < r) : p.legacy N E a := by
  obtain ⟨d,e,he,hg,hr⟩ := h
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε),hg,hr a ha] with n hn hm hl
  obtain ⟨_,hd,U,V,M,hb,hh⟩ := hm
  obtain ⟨⟨C⟩,⟨D⟩⟩ := Modes.grouped A B hb
  exact ⟨U,V,M,n,d n,hb,le_rfl,hd,hl,p.mono (le_of_lt hn)
    ((p.physical C D (hb.valid hv) hd).mpr hh)⟩

end GaussianActivation.Oscillator.Purpose

namespace GaussianActivation.Oscillator.Purpose
open Boson Filter
open scoped Topology ENNReal

variable {X Y : System} {N : Wire X Y} (p : Purpose)

def supremum (N : Wire X Y) (E : Option ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r ∧ p.achievable N E r}, ENNReal.ofReal (r : ℝ)

def finite (N : Wire X Y) : ℝ≥0∞ := ⨆ E : {E : ℝ // 0 < E}, p.supremum N (some E.val)

theorem capacity_eq (A : Modes X) (B : Modes Y) (hv : N.Valid) (E : ℝ) :
    p.supremum N (some E) = capacity (@task p) N E := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨r,hr,h⟩
    by_contra! hh
    have ht := ne_top_of_lt hh
    let a := (capacity (@task p) N E).toReal
    have hl : a < r := (ENNReal.lt_ofReal_iff_toReal_lt ht).mp hh
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    have hp : 0 < b := lt_of_le_of_lt ENNReal.toReal_nonneg hb
    have hb'' : ENNReal.ofReal b ≤ capacity (@task p) N E :=
      le_iSup (fun s : {s : ℝ // 0 < s ∧ Rate (@task p) N E s} => ENNReal.ofReal s.val)
        ⟨b,hp,p.of_sequence A B hv h hb'⟩
    exact hb.not_ge ((ENNReal.ofReal_le_iff_le_toReal ht).mp hb'')
  apply iSup_le
  rintro ⟨r,hr,h⟩
  exact le_iSup (fun s : {s : ℝ // 0 < s ∧ p.achievable N (some E) s} => ENNReal.ofReal s.val)
    ⟨r,hr,p.to_sequence A B hv h⟩

theorem unrestricted_zero (A : Modes X) (B : Modes Y) (hv : N.Valid) :
    p.supremum N none = 0 ↔ Obstructed N (@task p) := by
  constructor
  · intro hh r hr h
    have hp := ENNReal.ofReal_pos.mpr hr
    refine hp.not_ge (le_trans ?_ hh.le)
    exact le_iSup (fun s : {s : ℝ // 0 < s ∧ p.achievable N none s} => ENNReal.ofReal s.val)
      ⟨r,hr,p.to_sequence A B hv h⟩
  intro h
  refine le_antisymm (iSup_le ?_) bot_le
  rintro ⟨r,hr,hh⟩
  obtain ⟨a,ha,hl⟩ := exists_between hr
  exact (h ha (p.of_sequence A B hv hh hl)).elim

end GaussianActivation.Oscillator.Purpose

namespace GaussianActivation.Oscillator
open Boson Purpose
open scoped ENNReal
variable {X Y Z W : System} {N : Wire X Y} {K : Wire Z W}

def vanishes (N : Wire X Y) :=
  ∀ (p : Purpose) (E : Option ℝ), p.supremum N E = 0

def activates (N : Wire X Y) (K : Wire Z W) (E : ℝ) :=
  vanishes N ∧ vanishes K ∧ ∀ p : Purpose, 0 < p.supremum (N.prod K) (some E)

theorem zero_iff (A : Modes X) (B : Modes Y) (hv : N.Valid) :
    vanishes N ↔ ZeroRates N := by
  constructor
  · intro h
    have hz (p : Purpose) : Obstructed N (@task p) := (p.unrestricted_zero A B hv).mp (h p none)
    have hf (p : Purpose) (E : ℝ) : capacity (@task p) N E = 0 :=
      (p.capacity_eq A B hv E).symm.trans (h p _)
    exact ⟨⟨hz quantum,hf quantum⟩,hz confidential,hf confidential⟩
  intro h p E
  cases E with
  | none =>
    rw [unrestricted_zero p A B hv]
    cases p
    · exact h.1.1
    · exact h.2.1
  | some E =>
    rw [capacity_eq p A B hv]
    cases p
    · exact h.1.2 E
    · exact h.2.2 E

theorem activates_iff (A : Modes X) (B : Modes Y) (C : Modes Z) (D : Modes W)
    (hv : N.Valid) (hk : K.Valid) (E : ℝ) :
    activates N K E ↔ Superactivates N K E := by
  simp only [activates,Superactivates,zero_iff A B hv,zero_iff C D hk,
    Purpose.capacity_eq _ (A.prod C) (B.prod D) (hv.prod hk)]
  refine and_congr_right' (and_congr_right' ?_)
  exact ⟨fun h => ⟨h quantum,h confidential⟩,fun h p => by
    cases p
    · exact h.1
    · exact h.2⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Purpose
open scoped ENNReal
variable {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {E κ : ℝ}

def finiteModes (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A] :=
  Modes.standard (stdOrthonormalBasis ℂ A)

def pairModes := Modes.standard Boson.axes

theorem process_valid {N : Gaussian A B} (h : N.CP) : (process N).Valid := by
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  exact valid _ _ _ h

theorem universal (N : Gaussian A B) (h : N.CP) (hk : 0 < κ) (he : 0 < E)
    (p : Purpose) :
    0 < p.supremum ((process N).prod (Hκ κ)) (some E) ↔ ¬ N.PPT := by
  rw [capacity_eq p ((finiteModes A).prod pairModes) ((finiteModes B).prod pairModes)
    ((process_valid h).prod (Strength.wire_valid hk))]
  cases p
  · exact universal_quantum N hk h he
  · exact universal_private N hk h he

/-- Input phase equivalence preserves the budget and the optimized
rate for every partner on a finite number of modes. -/
theorem same_budget {M : Wire X Y} (C : Modes X) (D : Modes Y) (h : M.Valid)
    (p : Purpose) (E : ℝ) :
    p.supremum (M.prod smithSmolinYard) (some E) =
      p.supremum (M.prod (Hκ 1)) (some E) := by
  rw [capacity_eq p (C.prod pairModes) (D.prod pairModes) (h.prod smithSmolinYard_valid),
    capacity_eq p (C.prod pairModes) (D.prod pairModes) (h.prod (Strength.wire_valid one_pos))]
  cases p
  · exact (same_budget_product M E).1
  · exact (same_budget_product M E).2

theorem universal_ssy (N : Gaussian A B) (h : N.CP) (he : 0 < E) (p : Purpose) :
    0 < p.supremum ((process N).prod smithSmolinYard) (some E) ↔ ¬ N.PPT := by
  rw [same_budget (finiteModes A) (finiteModes B) (process_valid h)]
  exact universal N h one_pos he p

theorem ppt_zero (N : Gaussian A B) (h : N.CP) (ht : N.PPT) : vanishes (process N) :=
  (zero_iff (finiteModes A) (finiteModes B) (process_valid h)).mpr (ppt_zero_rates N h ht)

theorem product_vanishes (N : Gaussian A B) (h : N.CP) (ht : N.PPT) (hk : 0 < κ) :
    vanishes ((process N).prod (Hκ κ)) :=
  (zero_iff ((finiteModes A).prod pairModes) ((finiteModes B).prod pairModes)
    ((process_valid h).prod (Strength.wire_valid hk))).mpr (product_zero N hk h ht)

theorem helper_vanishes (hk : 0 < κ) : vanishes (Hκ κ) :=
  (zero_iff pairModes pairModes (Strength.wire_valid hk)).mpr (helper_zero_all hk)

theorem universal_operator {J : Type} (N : Gaussian A B)
    (T : Channel (finiteModes A).chart.Space (finiteModes B).chart.Space)
    (hT : IsAction (finiteModes A).chart (finiteModes B).chart (process N) T.T)
    (b : HilbertBasis J ℂ (finiteModes B).chart.Space) (hk : 0 < κ) (he : 0 < E)
    (p : Purpose) :
    0 < p.supremum ((process N).prod (Hκ κ)) (some E) ↔ ¬ CP ((trans b).comp T.T) := by
  let : FiniteDimensional ℝ A := Module.Finite.trans ℂ A
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  have h := (cp_iff_physical N (stdOrthonormalBasis ℂ A)
    (stdOrthonormalBasis ℂ B)).mpr ⟨T,hT⟩
  exact (universal N h hk he p).trans (not_congr (ppt_iff_physical N _ _ b hT))

theorem zoo {τ y : ℝ} (hk : 0 < κ) (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    activates (process (GaussianActivation.phase τ y)) (Hκ κ) E ∧
    activates (process (GaussianActivation.phase τ y)) smithSmolinYard E := by
  have h := process_valid (Phase.valid ht hy)
  exact ⟨(activates_iff (finiteModes _) (finiteModes _) pairModes pairModes h
    (Strength.wire_valid hk) E).mpr ((Zoo.operational_all hk ht hy hu).2.2.2 E he),
    (activates_iff (finiteModes _) (finiteModes _) pairModes pairModes h
    smithSmolinYard_valid E).mpr ((Zoo.operational_ssy ht hy hu).2.2.2 E he)⟩

end GaussianActivation.Oscillator

end
