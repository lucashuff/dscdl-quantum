module

public import GaussianActivationFull.KeyRate

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {X : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def reflection {J : Type} (b : HilbertBasis J ℂ A) : A ≃+ A where
  toFun := mirror b
  invFun := mirror b
  left_inv := mirror_invol b
  right_inv := mirror_invol b
  map_add' := mirror_add b

lemma isometry_reflection {J : Type} (b : HilbertBasis J ℂ A) :
    Isometry (reflection b) := by
  exact Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,← map_sub]
    exact (mirror_norm b _).trans (dist_eq_norm _ _).symm

variable [FiniteDimensional ℝ A] (C : Chart X A)

def conjugationBasis (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A] :
    Σ I : Set A, HilbertBasis I ℂ A := by
  let := FiniteDimensional.complete ℝ A
  exact ⟨_,(exists_hilbertBasis ℂ A).choose_spec.choose⟩

def Chart.op : Chart X.opp A where
  test := (reflection (conjugationBasis A).2).trans C.test
  cont := C.cont.comp (isometry_reflection _).continuous
  inv := (isometry_reflection (conjugationBasis A).2).continuous.comp C.inv
  law := C.law.twist true
  ccr x y := by
    change X.phase (C.test (mirror (conjugationBasis A).2 y)) (C.test (mirror (conjugationBasis A).2 x)) = _
    rw [C.ccr,phase,phase,mirror_inner]

lemma Chart.op_inner (x y : X.V) : ⟪C.op.ket x,C.op.ket y⟫_ℂ = ⟪C.ket y,C.ket x⟫_ℂ := by
  erw [C.op.ket_inner x y,C.ket_inner y x]
  change X.phase y x * gaussian (mirror (conjugationBasis A).2 (C.test.symm (y-x))) = _
  rw [show x-y = -(y-x) by abel,map_neg]
  simp only [gaussian,mirror_norm,norm_neg]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Boson.PositiveKernel InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {X : System} {A J : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart X A) (b : HilbertBasis J ℂ C.Space)

theorem reflection_unitary :
    ∃ V : C.op.Space ≃ₗᵢ[ℂ] C.Space, ∀ x : X.V, V (C.op.ket x) = mirror b (C.ket x) := by
  obtain ⟨T,hT⟩ := PositiveKernel.isometry (g := C.op.gram)
    (fun p : Unit × X.opp.V => mirror b (C.ket p.2)) (by
      intro p q
      erw [mirror_inner,← C.op_inner p.2 q.2]
      exact ray_ip _ _)
  have he (x : X.V) : T (C.op.ket x) = mirror b (C.ket x) := hT ((),x)
  have ht (w : C.Space) : mirror b w ∈ Set.range T := by
    refine C.by_kets (p := fun v => mirror b v ∈ Set.range T) ?_ ?_ ?_ ?_ ?_ w
    · exact T.isometry.isClosedEmbedding.isClosed_range.preimage (isometry_reflection b).continuous
    · exact ⟨0,by rw [map_zero]; exact (map_zero (reflection b)).symm⟩
    · rintro x y ⟨z,hz⟩ ⟨w,hw⟩
      exact ⟨z+w,by rw [map_add,hz,hw,mirror_add]⟩
    · rintro c x ⟨z,hz⟩
      exact ⟨conj c • z,by rw [map_smul,hz,mirror_scale]⟩
    · exact fun x => ⟨_,he x⟩
  have hu : Function.Surjective T := fun w => by simpa using ht (mirror b w)
  exact ⟨LinearIsometryEquiv.ofSurjective T hu,he⟩

def reflectWeyl : C.op.Space ≃ₗᵢ[ℂ] C.Space := (reflection_unitary C b).choose

lemma reflect_ket (x : X.V) : reflectWeyl C b (C.op.ket x) = mirror b (C.ket x) :=
  (reflection_unitary C b).choose_spec x

omit [FiniteDimensional ℝ A] in
lemma adjoint_weyl (y : X.V) :
    (C.weyl.W (-y)).toContinuousLinearMap.adjoint = (C.weyl.W y).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x,C.weyl.W (-y) z⟫_ℂ = ⟪C.weyl.W y x,z⟫_ℂ
  rw [← (C.weyl.W y).inner_map_map x (C.weyl.W (-y) z),C.weyl.inverse C.law]

lemma reflection_action (y : X.V) :
    compress (reflectWeyl C b).toLinearIsometry (oppositeWeyl C b y) =
      (C.op.weyl.W y).toContinuousLinearMap := by
  let V := reflectWeyl C b
  apply ContinuousLinearMap.ext
  intro v
  rw [compress_equiv]
  apply V.injective
  change V (V.symm _) = V (C.op.weyl.W y v)
  rw [V.apply_symm_apply]
  refine C.op.by_kets (p := fun z => oppositeWeyl C b y (V z) = V (C.op.weyl.W y z))
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) ?_ ?_ ?_ v
  · intro x w hx hw
    rw [map_add,map_add,hx,hw,map_add,map_add]
  · intro c x hx
    rw [map_smul,map_smul,hx,map_smul,map_smul]
  intro x
  change X.V at x
  unfold V
  erw [C.op.weyl_ket y x,map_smul,reflect_ket C b x,reflect_ket C b (y+x)]
  change mirror b ((C.weyl.W (-y)).toContinuousLinearMap.adjoint (mirror b (mirror b (C.ket x)))) =
    X.phase y x • mirror b (C.ket (y+x))
  rw [adjoint_weyl,mirror_invol]
  change mirror b (C.weyl.W y (C.ket x)) = _
  rw [C.weyl_ket,mirror_scale,← C.law.swap]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator.Chart
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)
    (a : HilbertBasis I ℂ C.Space) (b : HilbertBasis J ℂ D.Space)

def factorA (P : Op C.Space) : Op (C.prod D).Space :=
  compress (C.tensor D a).toLinearIsometry
    (Tensor.act b (compress a.repr.symm.toLinearIsometry P))

def factorB (Q : Op D.Space) : Op (C.prod D).Space :=
  compress (C.tensor D a).toLinearIsometry (amplify I Q)

def joint (P : Op C.Space) (Q : Op D.Space) : Op (C.prod D).Space :=
  (C.factorA D a b P).comp (C.factorB D a Q)

lemma factorA_vector (P : Op C.Space) (v : C.Space) (w : D.Space) :
    C.factorA D a b P (C.vector D a v w) = C.vector D a (P v) w := by
  rw [factorA,compress_equiv,vector,(C.tensor D a).apply_symm_apply,
    act_place,compress_equiv,a.repr.symm_apply_apply]
  rfl

lemma factorB_vector (Q : Op D.Space) (v : C.Space) (w : D.Space) :
    C.factorB D a Q (C.vector D a v w) = C.vector D a v (Q w) := by
  rw [factorB,compress_equiv,vector,(C.tensor D a).apply_symm_apply,vector]
  congr 1
  exact Tensor.ext fun i => map_smul Q _ _

lemma joint_vector (P : Op C.Space) (Q : Op D.Space) (v : C.Space) (w : D.Space) :
    C.joint D a b P Q (C.vector D a v w) = C.vector D a (P v) (Q w) := by
  rw [joint,ContinuousLinearMap.comp_apply,factorB_vector,factorA_vector]

lemma by_vectors {P Q : Op (C.prod D).Space}
    (he : ∀ v w, P (C.vector D a v w) = Q (C.vector D a v w)) : P = Q := by
  classical
  have hh : P.comp (C.tensor D a).symm.toLinearIsometry.toContinuousLinearMap =
      Q.comp (C.tensor D a).symm.toLinearIsometry.toContinuousLinearMap := by
    apply ext_single
    intro i w
    have hi := he (a i) w
    unfold vector at hi
    have ha : a.repr (a i) = incl i 1 := a.repr_self i
    rw [ha,place_single] at hi
    exact hi
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (C.tensor D a).symm.surjective z
  exact DFunLike.congr_fun hh w

lemma joint_commute (P : Op C.Space) (Q : Op D.Space) :
    C.joint D a b P Q = (C.factorB D a Q).comp (C.factorA D a b P) := by
  apply C.by_vectors D a
  intro v w
  rw [joint_vector,ContinuousLinearMap.comp_apply,factorA_vector,factorB_vector]

lemma joint_weyl (x : X.V) (y : Y.V) :
    C.joint D a b (C.weyl.W x).toContinuousLinearMap (D.weyl.W y).toContinuousLinearMap =
      ((C.prod D).weyl.W (x,y)).toContinuousLinearMap := by
  apply C.by_vectors D a
  intro v w
  rw [joint_vector]
  exact (C.tensor_weyl D a x y v w).symm

end GaussianActivation.Oscillator.Chart

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Functional (f : Op H → ℂ) : Prop := ∃ ρ : Trace H, ∀ B, f B = ρ.val B

lemma functional (ρ : Trace H) : Functional ρ.val := ⟨ρ,fun _ => rfl⟩

variable [CompleteSpace H] [CompleteSpace K]
    {X Y : System} {A B I J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (C : Chart X A) (D : Chart Y B)

lemma Functional.eq [FiniteDimensional ℝ A] {f g : Op C.Space → ℂ} (hf : Functional f)
    (hg : Functional g)
    (he : ∀ x, f (C.weyl.W x).toContinuousLinearMap = g (C.weyl.W x).toContinuousLinearMap)
    (P : Op C.Space) : f P = g P := by
  obtain ⟨ρ,hρ⟩ := hf
  obtain ⟨σ,hσ⟩ := hg
  have hh : ρ = σ := C.injective (funext fun x =>
    (hρ _).symm.trans ((he x).trans (hσ _)))
  rw [hρ,hσ,hh]

lemma Functional.pull {f : Op H → ℂ} (hf : Functional f) (V : H →ₗᵢ[ℂ] K) :
    Functional (fun B => f (compress V B)) := by
  obtain ⟨ρ,hρ⟩ := hf
  exact ⟨(isometric V).T ρ,fun B => (hρ _).trans (push_eval _ _ _).symm⟩

lemma Functional.transpose {f : Op H → ℂ} (hf : Functional f) (b : HilbertBasis J ℂ H) :
    Functional (fun B => f (flip b B)) := by
  obtain ⟨ρ,hρ⟩ := hf
  exact ⟨trans b ρ,fun B => (hρ _).trans (trans_eval _ _ _).symm⟩

variable (a : HilbertBasis I ℂ C.Space) (b : HilbertBasis J ℂ D.Space)
    {f : Op (C.prod D).Space → ℂ}

lemma Functional.first (hf : Functional f) :
    Functional (fun P => f (C.factorA D a b P)) := by
  obtain ⟨ρ,hρ⟩ := hf
  have hh : Functional (fun Q => ρ.val (compress (C.tensor D a).toLinearIsometry
      (Tensor.act b Q))) :=
    ⟨(complement b (C.tensor D a).toLinearIsometry).T ρ,fun Q =>
      (complement_eval _ _ _ Q).symm⟩
  simp_rw [hρ]
  exact hh.pull a.repr.symm.toLinearIsometry

lemma Functional.second (hf : Functional f) :
    Functional (fun Q => f (C.factorB D a Q)) := by
  obtain ⟨ρ,hρ⟩ := hf
  exact ⟨(marginal (C.tensor D a).toLinearIsometry).T ρ,fun Q =>
    (hρ _).trans (marginal_eval _ _ Q).symm⟩

lemma Functional.mult (hf : Functional f) (A : Op (C.prod D).Space) :
    Functional (fun B => f (B.comp A)) := by
  obtain ⟨ρ,hρ⟩ := hf
  exact ⟨left A ρ,fun B => (hρ _).trans (left_eval _ _ _).symm⟩

lemma Functional.sliceA (hf : Functional f) (Q : Op D.Space) :
    Functional (fun P => f (C.joint D a b P Q)) :=
  Functional.first C D a b (Functional.mult C D hf (C.factorB D a Q))

lemma Functional.sliceB (hf : Functional f) (P : Op C.Space) :
    Functional (fun Q => f (C.joint D a b P Q)) := by
  simp_rw [C.joint_commute D a b]
  exact Functional.second C D a (Functional.mult C D hf (C.factorA D a b P))

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson InnerProductSpace MeasureTheory Tensor
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

variable {X Y : System} {A B I J L : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)
    (a : HilbertBasis I ℂ C.Space) (b : HilbertBasis J ℂ D.Space)
    (c : HilbertBasis L ℂ D.op.Space)

def switched (Q : Op D.Space) : Op D.op.Space :=
  compress (reflectWeyl D b).toLinearIsometry (flip b Q)

lemma switched_weyl (y : Y.V) :
    switched D b (D.weyl.W y).toContinuousLinearMap = (D.op.weyl.W (-y)).toContinuousLinearMap := by
  have h := reflection_action D b (-y)
  rw [oppositeWeyl,neg_neg] at h
  exact h

lemma Functional.switched_test {f : Op D.op.Space → ℂ} (hf : Functional f) :
    Functional (fun Q => f (switched D b Q)) :=
  (hf.pull (reflectWeyl D b).toLinearIsometry).transpose b

/-- A positive partial transpose, tested on all bounded products. The
second Hilbert space of the witness is identified with the original
one by the explicit unitary reflectWeyl. -/
def HasPPT (ρ : Trace (C.prod D).Space) : Prop :=
  ∃ σ : Trace (C.prod D.op).Space, State σ ∧ ∀ P Q,
    σ.val (C.joint D.op a c P (switched D b Q)) = ρ.val (C.joint D a b P Q)

set_option maxHeartbeats 700000 in
theorem state_ppt_iff (ρ : Trace (C.prod D).Space) :
    HasPPT C D a b c ρ ↔ OneWay.State (X.prod Y.opp)
      (fun z => (C.prod D).symbol ρ (z.1,-z.2)) := by
  unfold OneWay.State OneWay.PositiveState
  rw [state_iff (C.prod D.op)]
  constructor
  · rintro ⟨σ,hσ,h⟩
    refine ⟨σ,hσ,?_⟩
    funext z
    obtain ⟨x,y⟩ := z
    change Y.V at y
    have he := h (C.weyl.W x).toContinuousLinearMap (D.weyl.W (-y)).toContinuousLinearMap
    erw [switched_weyl D b (-y),neg_neg,C.joint_weyl D.op a c x y,C.joint_weyl D a b x (-y)] at he
    exact he
  rintro ⟨σ,hσ,he⟩
  refine ⟨σ,hσ,fun P Q => ?_⟩
  apply Functional.eq C
    (Functional.sliceA C D.op a c (functional σ) (switched D b Q))
    (Functional.sliceA C D a b (functional ρ) Q) _ P
  intro x
  apply Functional.eq D (Functional.switched_test D b
    (Functional.sliceB C D.op a c (functional σ) (C.weyl.W x).toContinuousLinearMap))
    (Functional.sliceB C D a b (functional ρ) (C.weyl.W x).toContinuousLinearMap) _ Q
  intro y
  erw [switched_weyl D b y,C.joint_weyl D.op a c x (-y),C.joint_weyl D a b x y]
  have hh := congrFun he (x,-y)
  change _ = (C.prod D).symbol ρ (x,- -y) at hh
  rw [neg_neg] at hh
  exact hh

end GaussianActivation.Oscillator

end
