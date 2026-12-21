module

public import GaussianActivationFull.Regrouping

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

abbrev Process (C : Modes X) (D : Modes Y) := Channel C.chart.Space D.chart.Space

variable (C : Modes X) (D : Modes Y) (E : Modes Z) (F : Modes W)

/-- A product channel on trace class. Its action is prescribed on
simple tensors, with no restriction on its other arguments. -/
def Product (S : Process C D) (T : Process E F)
    (R : Process (C.prod E) (D.prod F)) : Prop :=
  ∀ ρ σ, R.T (C.chart.product E.chart ρ σ) = D.chart.product F.chart (S.T ρ) (T.T σ)

variable {C D E F}

theorem by_coherent_dyads (S T : Process C D)
    (h : ∀ x y, S.T (pure (C.chart.ket x) (C.chart.ket y)) =
      T.T (pure (C.chart.ket x) (C.chart.ket y))) : S = T := by
  let A := S.toOperation
  let B := T.toOperation
  have he (P : Op D.chart.Space) : A.adj P = B.adj P := by
    ext w
    apply C.chart.ext_kets
    intro x
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left]
    suffices (A.adj P).adjoint (C.chart.ket x) = (B.adj P).adjoint (C.chart.ket x) by rw [this]
    apply C.chart.ext_kets
    intro y
    rw [← inner_conj_symm (𝕜 := ℂ) (C.chart.ket y) _,← inner_conj_symm (𝕜 := ℂ) (C.chart.ket y) _,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,← pure_eval,
      ← pure_eval,← A.adj_eval,← B.adj_eval]
    exact congrArg (fun ρ : Trace D.chart.Space => conj (ρ.val P)) (h x y)
  have ht : S.T = T.T := LinearMap.ext fun ρ => Subtype.ext (LinearMap.ext fun P =>
    (A.adj_eval ρ P).trans ((congrArg ρ.val (he P)).trans (B.adj_eval ρ P).symm))
  cases S
  cases T
  congr

theorem Product.unique {S : Process C D} {T : Process E F}
    {R R' : Process (C.prod E) (D.prod F)}
    (h : Product C D E F S T R) (h' : Product C D E F S T R') : R = R' := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ C.chart.Space
  apply by_coherent_dyads R R'
  rintro ⟨x,z⟩ ⟨y,w⟩
  have he := (h (pure (C.chart.ket x) (C.chart.ket y))
    (pure (E.chart.ket z) (E.chart.ket w))).trans (h' _ _).symm
  rw [C.chart.product_pure E.chart b] at he
  simp only [Chart.vector,← Chart.tensor_ket,LinearIsometryEquiv.symm_apply_apply] at he
  exact he

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable (C : Modes X) (D : Modes Y)

def emptyChannel : Process Modes.unit Modes.unit where
  T := LinearMap.id
  cp _ h := h
  tp _ := rfl

/-- Fixed order. Zero slots have the trivial Hilbert space of zero
modes and each successor appends one physical channel. -/
def Power (T : Process C D) : (n : ℕ) → Process (modes C n) (modes D n) → Prop
  | 0, R => R = emptyChannel
  | n+1, R => ∃ S, Power T n S ∧ Product (modes C n) (modes D n) C D S T R

variable {C D} {T : Process C D}

theorem Power.unique {R R' : Process (modes C n) (modes D n)}
    (h : Power C D T n R) (h' : Power C D T n R') : R = R' := by
  induction n with
  | zero =>
    rw [Power] at h h'
    exact h.trans h'.symm
  | succ n ih =>
    rw [Power] at h h'
    obtain ⟨P,hP,hR⟩ := h
    obtain ⟨Q,hQ,hR'⟩ := h'
    cases ih hP hQ
    exact hR.unique hR'

theorem power_action (hv : N.Valid) (hT : IsAction C.chart D.chart N T.T) (n : ℕ) :
    ∃ R, Power C D T n R ∧ IsAction (modes C n).chart (modes D n).chart (wire N n) R.T := by
  induction n with
  | zero =>
    refine ⟨emptyChannel,by exact (show emptyChannel = emptyChannel from rfl),fun ρ => ?_⟩
    change trivial.symbol ρ = Wire.idle.act (trivial.symbol ρ)
    funext x
    simp only [Wire.act,Wire.idle,one_mul,id_eq]
  | succ n ih =>
    obtain ⟨S,hS,ha⟩ := ih
    obtain ⟨R,hR,_⟩ := channel_exists (modes C (n+1)).chart (modes D (n+1)).chart
      ((block N (n+1)).valid hv)
    refine ⟨R,?_,hR⟩
    rw [Power]
    exact ⟨S,hS,parallel_action (modes C n) (modes D n) C D ha hT hR⟩

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable (p : Purpose) (C : Modes X) (D : Modes Y)

/-- One block experiment. The private test refers to the actual
complementary output of a dilation of the channel. -/
def experiment (T : Process C D) (d : ℕ) (c : Option ℝ) (ε : ℝ) : Prop :=
  match p with
  | .quantum => Quantum T d (numberBudget C.chart d c) ε
  | .confidential => ∃ (I J : Type) (V : C.chart.Space →ₗᵢ[ℂ] Tensor I D.chart.Space)
      (b : HilbertBasis J ℂ D.chart.Space),
      marginal V = T ∧ Private b V d (numberBudget C.chart d c) ε

def code (T : Process C D) (n d : ℕ) (c : Option ℝ) (ε : ℝ) : Prop :=
  ∃ R, Power C D T n R ∧ experiment p (modes C n) (modes D n) R d c ε

/-- Every sufficiently large integer length. All slots use the same
trace-class channel. The constraint uses the spectral number expectation
and the rate is measured in bits per joint use. -/
def transmits (T : Process C D) (E : Option ℝ) (r : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 ≤ ε n ∧ 0 < d n ∧ code p C D T n (d n) (Purpose.cost E n) (ε n)) ∧
    ∀ a : ℝ, a < r → ∀ᶠ n in atTop, a*n*Real.log 2 ≤ Real.log (d n)

def capacity (T : Process C D) (E : Option ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r ∧ transmits p C D T E r}, ENNReal.ofReal (r : ℝ)

def finite (T : Process C D) : ℝ≥0∞ :=
  ⨆ E : {E : ℝ // 0 < E}, capacity p C D T (some E.val)

variable {C D} {T : Process C D} {E : Option ℝ} {r : ℝ}

theorem experiment_iff (hv : N.Valid) (hT : IsAction C.chart D.chart N T.T) (hd : 0 < d) :
    experiment p C D T d c ε ↔ p.task N d c ε := by
  cases p with
  | quantum => exact (quantum_physical C.chart C.axes D.chart hT d c ε).symm
  | confidential =>
    constructor
    · rintro ⟨I,J,V,b,rfl,h⟩
      exact (private_physical C.chart C.axes D.chart b hv hT hd c ε).mpr h
    intro h
    obtain ⟨I,V,rfl⟩ := T.stinespring
    obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ D.chart.Space
    exact ⟨I,J,V,b,rfl,(private_physical C.chart C.axes D.chart b hv hT hd c ε).mp h⟩

theorem code_iff (hv : N.Valid) (hT : IsAction C.chart D.chart N T.T) (hd : 0 < d) :
    code p C D T n d c ε ↔ p.task (wire N n) d c ε := by
  obtain ⟨R,hR,ha⟩ := power_action hv hT n
  rw [← experiment_iff p ((block N n).valid hv) ha hd]
  constructor
  · rintro ⟨S,hS,he⟩
    rwa [← hS.unique hR]
  exact fun he => ⟨R,hR,he⟩

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable (p : Purpose) (C : Modes X) (D : Modes Y) {T : Process C D}
    {E : Option ℝ} {r : ℝ}

theorem transmits_iff (hv : N.Valid) (hT : IsAction C.chart D.chart N T.T) :
    transmits p C D T E r ↔ p.achievable N E r := by
  constructor
  · rintro ⟨d,e,he,h,hr⟩
    refine ⟨d,e,he,?_,hr⟩
    filter_upwards [h] with n hn
    obtain ⟨h0,hd,ht⟩ := hn
    exact ⟨h0,hd,_,_,_,block N n,(p.physical (modes C n) (modes D n)
      ((block N n).valid hv) hd).mp ((code_iff p hv hT hd).mp ht)⟩
  rintro ⟨d,e,he,h,hr⟩
  refine ⟨d,e,he,?_,hr⟩
  filter_upwards [h] with n hn
  obtain ⟨h0,hd,Z,W,M,hm,hg⟩ := hn
  obtain ⟨⟨A⟩,⟨B⟩⟩ := Modes.grouped C D hm
  exact ⟨h0,hd,(code_iff p hv hT hd).mpr
    (fixed_order p hm ((p.physical A B (hm.valid hv) hd).mpr hg))⟩

theorem capacity_eq (hv : N.Valid) (hT : IsAction C.chart D.chart N T.T) (E : Option ℝ) :
    capacity p C D T E = p.supremum N E := by
  have he : transmits p C D T E = p.achievable N E :=
    funext fun _ => propext (transmits_iff p C D hv hT)
  unfold capacity
  rw [he]; rfl

theorem finite_eq (hv : N.Valid) (hT : IsAction C.chart D.chart N T.T) :
    finite p C D T = p.finite N := by
  simp only [finite,Purpose.finite,capacity_eq p C D hv hT]

end Parallel

end GaussianActivation.Oscillator

end
