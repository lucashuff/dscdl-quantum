module

public import GaussianActivationFull.PhysicalMoments

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

open Occupations

def attenuation {n : ℕ} (k : Fin n → ℕ) : ℝ := (1/2:ℝ) ^ (∑ i, k i)

lemma summable_attenuation (n : ℕ) : Summable (attenuation (n:=n)) := by
  induction n with
  | zero =>
    let : Fintype (Fin 0 → ℕ) := Fintype.ofSubsingleton (fun _ => 0)
    exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).summable_iff]
    have hp := summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
    have hh : Summable (fun q : ℕ × (Fin n → ℕ) => (1/2:ℝ)^q.1 * attenuation q.2) := by
      refine (summable_prod_of_nonneg
        (f := fun q : ℕ × (Fin n → ℕ) => (1/2:ℝ)^q.1 * attenuation q.2)
        (fun q => by change (0:ℝ) ≤ (1/2:ℝ)^q.1 * attenuation q.2; unfold attenuation; positivity)).mpr
        ⟨fun i => ih.mul_left ((1/2:ℝ)^i),?_⟩
      simp_rw [tsum_mul_left]
      exact hp.mul_right _
    convert hh using 1
    funext p
    simp [Function.comp_apply,Fin.consEquiv,attenuation,Fin.sum_univ_succ,pow_add]

lemma damping {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ A) :
    ∃ ρ : Trace C.Space, Positive ρ ∧ Function.Injective (operator ρ) ∧
      ∀ x, operator ρ (expVec C x) = expVec C ((1/2:ℂ) • x) := by
  obtain ⟨b,hb⟩ := Occupations.basis C e
  have hp (k : Fin n → ℕ) : 0 ≤ attenuation k := by unfold attenuation; positivity
  let u := column b attenuation hp (summable_attenuation n)
  let ρ := dyad u u
  have hd : Diagonal ρ b attenuation := diagonal_operator _ _ _ _
  have hs : (operator ρ).IsPositive := operator_positive u
  have he (k) (v : C.Space) :
      ⟪b k,operator ρ v⟫_ℂ = (attenuation k:ℂ) * ⟪b k,v⟫_ℂ := by
    refine (hs.isSymmetric (b k) v).symm.trans ?_
    change ⟪operator ρ (b k),v⟫_ℂ = _
    rw [hd,inner_smul_left,Complex.conj_ofReal]
  refine ⟨ρ,⟨_,u,rfl⟩,fun x y hxy => ?_,fun x => ?_⟩
  · apply Operation.basis_eq b
    intro k
    have hk : (attenuation k:ℂ) ≠ 0 := by unfold attenuation; positivity
    rw [← mul_right_inj' hk,← he,← he,hxy]
  apply Operation.basis_eq b
  intro k
  rw [he,hb,hb,map_smul]
  simp only [PiLp.smul_apply,smul_eq_mul,mono,mul_pow,mul_div_assoc,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,attenuation,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

open Occupations
variable [FiniteDimensional ℂ A]

/-- Coherent diagonal data suffice even for a general bounded observable. -/
theorem bounded_tomography (P Q : Op C.Space)
    (h : ∀ x, ⟪C.ket (C.test x),P (C.ket (C.test x))⟫_ℂ =
      ⟪C.ket (C.test x),Q (C.ket (C.test x))⟫_ℂ) : P = Q := by
  obtain ⟨ρ,hρ,hi,hr⟩ := damping C (stdOrthonormalBasis ℂ A)
  have hs (u v : C.Space) : ⟪u,operator ρ v⟫_ℂ = ⟪operator ρ u,v⟫_ℂ :=
    (((positive_operator ρ).mp hρ).isSymmetric u v).symm
  have hd : left ((operator ρ).comp P) ρ = left ((operator ρ).comp Q) ρ := by
    apply C.tomography
    intro x
    simp only [operator_left,ContinuousLinearMap.comp_apply,hs]
    have hb (z : A) : ⟪expVec C z,P (expVec C z)⟫_ℂ = ⟪expVec C z,Q (expVec C z)⟫_ℂ := by
      have hh := h z
      simp only [← scaled_exp,map_smul,inner_smul_left,inner_smul_right,gaussian_conj] at hh
      have hn : gaussian z ≠ 0 := Complex.exp_ne_zero _
      exact mul_left_cancel₀ hn (mul_left_cancel₀ hn hh)
    simp only [← scaled_exp,map_smul,hr,inner_smul_left,inner_smul_right,hb]
  have he (v : C.Space) : P (operator ρ v) = Q (operator ρ v) := by
    have hh := congrArg (fun σ => operator σ v) hd
    simp only [operator_left,ContinuousLinearMap.comp_apply] at hh
    exact hi hh
  have hf : P.adjoint = Q.adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    apply hi
    apply ext_inner_right ℂ
    intro y
    rw [← hs,← hs,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,he]
  simpa using congrArg (ContinuousLinearMap.adjoint (𝕜:=ℂ)) hf

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

def coherentState (x : A) := pure (C.ket (C.test x)) (C.ket (C.test x))

lemma coherent_gaussian (x : A) :
    HasGaussian C (metric A) ((2:ℝ) • omega A x) (coherentState C x) := by
  have hn : ⟪C.ket (C.test x),C.ket (C.test x)⟫_ℂ = 1 := by rw [C.ket_overlap,coh_self]
  refine ⟨⟨⟨Unit,incl () (C.ket (C.test x)),rfl⟩,(pure_tr _ _).trans hn⟩,fun y => ?_⟩
  change (coherentState C x).val (C.weyl.W (C.test y)).toContinuousLinearMap = _
  rw [coherentState,pure_eval,LinearIsometry.coe_toContinuousLinearMap,C.ket_characteristic,
    coherentIn,coh_self,one_mul,characteristic,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    show (metric A y y:ℂ) = (Form.vacuum A) y y from (Form.vacuum A).real_self _]
  have hh : Boson.moment x x y = (2:ℂ)*(omega A x y:ℂ)*Complex.I := by
    unfold Boson.moment
    rw [← (Form.vacuum A).herm x y,Complex.sub_conj,omega_eq]
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
    rfl
  rw [hh]
  congr 1
  push_cast
  ring

variable (D : Chart Y B)

def GaussianAction (N : Gaussian A B) (L : Channel C.Space D.Space) : Prop :=
  ∀ (ρ : Trace C.Space) (W : Cross A) (d : A →ₗ[ℝ] ℝ),
    GaussianLaw C ρ → Moments C ρ W d →
    GaussianLaw D (L.T ρ) ∧ Moments D (L.T ρ)
      (W.compl₁₂ N.M N.M + N.Y.reLin) (d.comp N.M + N.d)

variable [FiniteDimensional ℂ A] [FiniteDimensional ℝ B]

/-- Conversely, preservation of Gaussianity with the specified first
two moments forces the action on *all* trace-class inputs. -/
theorem action_iff (N : Gaussian A B) (L : Channel C.Space D.Space) :
    Acts C D N L ↔ GaussianAction C D N L := by
  refine ⟨fun h _ _ _ hg hm => action_on_gaussians C D h hg hm,fun h ρ y => ?_⟩
  let P := (D.weyl.W (D.test y)).toContinuousLinearMap
  let Q := (C.weyl.W (C.test (N.M y))).toContinuousLinearMap
  let z := Complex.exp (-N.Y y y / 2 + (N.d y:ℂ)*Complex.I)
  have hh : L.toOperation.adj P = z • Q := by
    apply bounded_tomography C
    intro x
    let d := (2:ℝ) • omega A x
    have hs : Short.Symmetric (metric A) := fun u v => by
      rw [metric_eq,metric_eq,← inner_conj_symm (𝕜:=ℂ) u v,Complex.conj_re]
    have hi := (gaussian_iff C).mpr ⟨hs,coherent_gaussian C x⟩
    have he := ((gaussian_iff D).mp (h _ _ d hi.1 hi.2)).2.2 y
    rw [← pure_eval,← pure_eval,← L.toOperation.adj_eval,map_smul,smul_eq_mul]
    change D.symbol (L.T (coherentState C x)) (D.test y) =
      z * C.symbol (coherentState C x) (C.test (N.M y))
    rw [he,(coherent_gaussian C x).2]
    unfold z
    rw [characteristic,characteristic,← Complex.exp_add,LinearMap.add_apply,LinearMap.add_apply,
      LinearMap.add_apply,LinearMap.comp_apply,Complex.ofReal_add,Complex.ofReal_add,
      show (N.Y.reLin y y:ℂ) = N.Y y y from N.Y.real_self y]
    change Complex.exp (-((metric A (N.M y) (N.M y):ℂ)+N.Y y y)/2 + _) = _
    unfold d
    congr 1
    ring
  change (L.toOperation.T ρ).val P = z * ρ.val Q
  rw [L.toOperation.adj_eval,hh,map_smul,smul_eq_mul]

end GaussianActivation.Oscillator.Quadrature

namespace GaussianActivation.Oscillator.Quadrature
open Boson Tensor InnerProductSpace Matrix Filter MeasureTheory Williamson
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y : System} {A B H I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Chart X A) (U : Regular X H) (x : A)

open Parallel
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (N : Gaussian A B) {E κ : ℝ}

def Describes (S : Process (finiteModes A) (finiteModes B)) :=
  GaussianAction (finiteModes A).chart (finiteModes B).chart N S

theorem equivalent (S : Process (finiteModes A) (finiteModes B)) :
    Describes N S ↔ IsAction (finiteModes A).chart (finiteModes B).chart (process N) S.T :=
  (action_iff (standard (stdOrthonormalBasis ℂ A)) (standard (stdOrthonormalBasis ℂ B)) N S).symm.trans
    (acts_iff (stdOrthonormalBasis ℂ A) (stdOrthonormalBasis ℂ B))

theorem physical_channel : N.CP ↔ ∃! S, Describes N S := by
  constructor
  · intro h
    exact ⟨optical N h,(equivalent _ _).mpr (optical_action N h),fun S hs =>
      (channel_exists _ _ (process_valid h)).unique ((equivalent _ _).mp hs) (optical_action N h)⟩
  rintro ⟨S,hs,_⟩
  exact (cp_iff_physical N (stdOrthonormalBasis ℂ A) (stdOrthonormalBasis ℂ B)).mpr
    ⟨S,(equivalent _ _).mp hs⟩

set_option maxHeartbeats 700000 in
theorem operator_criterion {S : Process (finiteModes A) (finiteModes B)}
    (h : Describes N S) (hk : 0 < κ) (he : 0 < E) (p : Purpose)
    (b : HilbertBasis I ℂ (finiteModes B).chart.Space) :
    (0 < jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
        S (helper κ hk) (some E) ↔ ¬ CP ((trans b).comp S.T)) ∧
    (0 < jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
        S ssy (some E) ↔ ¬ CP ((trans b).comp S.T)) := by
  have hi := (equivalent _ _).mp h
  have hp := (cp_iff_physical N (stdOrthonormalBasis ℂ A) (stdOrthonormalBasis ℂ B)).mpr ⟨S,hi⟩
  have hu : S = optical N hp :=
    (channel_exists (finiteModes A).chart (finiteModes B).chart (process_valid hp)).unique hi
      (optical_action N hp)
  subst S
  refine ⟨Parallel.universal_physical N hp hk he p b,?_⟩
  exact (Parallel.universal_ssy N hp he p).trans
    ((Parallel.universal N hp hk he p).symm.trans (Parallel.universal_physical N hp hk he p b))

end GaussianActivation.Oscillator.Quadrature

end
