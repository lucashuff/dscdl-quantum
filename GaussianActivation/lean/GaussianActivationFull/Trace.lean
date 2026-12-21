module

public import GaussianActivationFull.CCR

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexConjugate

variable {I J : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def pair (u v : Tensor I H) : Op H →ₗ[ℂ] ℂ where
  toFun B := ⟪u,amplify I B v⟫_ℂ
  map_add' B D := by rw [Tensor.add,_root_.add_apply,inner_add_right]
  map_smul' c B := by rw [Tensor.scale,_root_.smul_apply,inner_smul_right]; rfl

lemma pair_eval (u v : Tensor I H) (B : Op H) :
    pair u v B = ⟪u,amplify I B v⟫_ℂ := rfl

lemma pair_one (u v : Tensor I H) : pair u v 1 = ⟪u,v⟫_ℂ := by
  rw [pair_eval,Tensor.one]; rfl

lemma pair_scale (u v : Tensor I H) (c : ℂ) : pair u (c • v) = c • pair u v := by
  apply LinearMap.ext
  intro B
  rw [pair_eval,map_smul,inner_smul_right]; rfl


omit [InnerProductSpace ℂ H] in
lemma Tensor.mem {a : I → H} (h : Summable fun i => ‖a i‖^2) : Memℓp a 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

def Tensor.cat (u : Tensor I H) (v : Tensor J H) : Tensor (I ⊕ J) H :=
  ⟨Sum.elim u v, Tensor.mem
    (HasSum.sum (f := fun i => ‖Sum.elim u v i‖ ^ 2) (norm_sum u) (norm_sum v)).summable⟩

theorem pair_cat (u v : Tensor I H) (a b : Tensor J H) :
    pair (cat u a) (cat v b) = pair u v + pair a b := by
  apply LinearMap.ext
  intro B
  exact (inner_sum B (cat u a) (cat v b)).unique
    (HasSum.sum (f := fun i => ⟪cat u a i,B (cat v b i)⟫_ℂ)
      (inner_sum B u v) (inner_sum B a b))

/-- Normal linear functionals. This is the square-summable dyad description
of the predual; we use the ordering tr(B |v⟩⟨u|) = ⟪u,Bv⟫. -/
def Trace (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (Op H →ₗ[ℂ] ℂ) where
  carrier := {f | ∃ (I : Type) (u v : Tensor I H), f = pair u v}
  zero_mem' := by
    refine ⟨Unit,0,0,?_⟩
    ext B
    simp [pair_eval]
  add_mem' := by
    rintro _ _ ⟨I,u,v,rfl⟩ ⟨J,a,b,rfl⟩
    exact ⟨I ⊕ J,cat u a,cat v b,(pair_cat _ _ _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨I,u,v,rfl⟩
    exact ⟨I,u,c • v,(pair_scale _ _ _).symm⟩

def dyad (u v : Tensor I H) : Trace H := ⟨pair u v,I,u,v,rfl⟩

theorem expansion (ρ : Trace H) : ∃ (I : Type) (u v : Tensor I H), ρ = dyad u v := by
  obtain ⟨I,u,v,h⟩ := ρ.property
  exact ⟨I,u,v,Subtype.ext h⟩

def tr (ρ : Trace H) := ρ.val 1

lemma tr_dyad (u v : Tensor I H) : tr (dyad u v) = ⟪u,v⟫_ℂ := pair_one u v

def PositiveBlock {L : Type} (ρ : L → L → Trace H) : Prop :=
  ∃ (I : Type) (v : L → Tensor I H), ∀ i j, ρ i j = dyad (v i) (v j)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor
open scoped InnerProductSpace ComplexConjugate

variable {X : System} {A L : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (C : Chart X A)

def Chart.symbol : Trace C.Space →ₗ[ℂ] (X.V → ℂ) where
  toFun ρ x := ρ.val (C.weyl.W x).toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Chart.symbol_dyad {I : Type} (u v : Tensor I C.Space) (x : X.V) :
    C.symbol (dyad u v) x = ⟪u,(lifts I C.weyl).W x v⟫_ℂ := rfl

lemma Chart.symbol_zero (ρ : Trace C.Space) : C.symbol ρ 0 = tr ρ := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  rw [C.symbol_dyad,Regular.zero,tr_dyad]

variable [FiniteDimensional ℝ A]

theorem Chart.injective : Function.Injective C.symbol := by
  apply (injective_iff_map_eq_zero C.symbol).mpr
  intro ρ h
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  exact Subtype.ext (LinearMap.ext (separates C u v (fun x => congrFun h x)))

def Chart.symbols (ρ : L → L → Trace C.Space) : Family X L :=
  fun i j => C.symbol (ρ i j)

omit [FiniteDimensional ℝ A] in
theorem Chart.normal {ρ : L → L → Trace C.Space} (h : PositiveBlock ρ) :
    Normal X (C.symbols ρ) := by
  obtain ⟨I,v,hv⟩ := h
  have he : ρ = fun i j => dyad (v i) (v j) := funext fun i => funext (hv i)
  rw [he]
  exact (lifts I C.weyl).normal C.law v

/-- Matrix quantum Bochner theorem in the irreducible oscillator. The labels
need not be finite; the same multiplicity space works for the whole family. -/
theorem matrix_trace_bochner (f : Family X L) :
    Normal X f ↔ ∃! ρ : L → L → Trace C.Space, PositiveBlock ρ ∧ C.symbols ρ = f := by
  constructor
  · intro h
    obtain ⟨H,n,k,m,U,v,hv⟩ := h.represent C.law
    obtain ⟨I,T,hT⟩ := stone_von_neumann C U
    let ρ := fun i j => dyad (T (v i)) (T (v j))
    have he : C.symbols ρ = f := by
      funext i j x
      have hx : (lifts I C.weyl).W x (T (v j)) = T (U.W x (v j)) :=
        Tensor.ext fun a => (hT _ _ _).symm
      unfold Chart.symbols ρ
      rw [C.symbol_dyad,hx,T.inner_map_map,hv]
    refine ⟨ρ,⟨⟨I,T ∘ v,fun _ _ => rfl⟩,he⟩,?_⟩
    intro σ hσ
    funext i j
    exact C.injective (congrFun (congrFun (hσ.2.trans he.symm) i) j)
  · rintro ⟨ρ,⟨h,rfl⟩,_⟩
    exact C.normal h

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {I J : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

omit [CompleteSpace H] in
lemma nuclear_sum (u v : Tensor I H) :
    Summable (fun i => ‖rankOne ℂ (v i) (u i)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((norm_sum u).summable.add (norm_sum v).summable)
  intro i
  rw [norm_rankOne]
  dsimp only
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖),sq_nonneg ‖u i‖,sq_nonneg ‖v i‖]

theorem realization (ρ : Trace H) :
    ∃ D : Op H, ∀ x y, ⟪x,D y⟫_ℂ = ρ.val (rankOne ℂ y x) := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  obtain ⟨D,hD⟩ := (nuclear_sum u v).of_norm
  refine ⟨D,fun x y => ?_⟩
  have he := (hD.mapL (ContinuousLinearMap.apply ℂ H y)).mapL (innerSL ℂ x)
  have hf := inner_sum (rankOne ℂ y x) u v
  apply HasSum.unique he
  change HasSum _ ⟪u,amplify I (rankOne ℂ y x) v⟫_ℂ
  simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,innerSL_apply_apply,
    rankOne_apply,inner_smul_right,mul_comm] using hf

def operator : Trace H →ₗ[ℂ] Op H where
  toFun ρ := (realization ρ).choose
  map_add' ρ σ := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [_root_.add_apply,inner_add_right]
    simp only [(realization _).choose_spec]
    rfl
  map_smul' c ρ := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    change ⟪x,_⟫_ℂ = ⟪x,c • (realization ρ).choose y⟫_ℂ
    rw [inner_smul_right]
    simp only [(realization _).choose_spec]
    rfl

lemma matrix_element (ρ : Trace H) (x y : H) :
    ⟪x,operator ρ y⟫_ℂ = ρ.val (rankOne ℂ y x) :=
  (realization ρ).choose_spec x y

lemma dyad_elements (u v : Tensor I H) (x y : H) :
    HasSum (fun i => ⟪u i,y⟫_ℂ * ⟪x,v i⟫_ℂ) ⟪x,operator (dyad u v) y⟫_ℂ := by
  rw [matrix_element]
  change HasSum _ ⟪u,amplify I (rankOne ℂ y x) v⟫_ℂ
  simpa only [rankOne_apply,inner_smul_right,mul_comm] using inner_sum (rankOne ℂ y x) u v

open scoped ComplexOrder

omit [CompleteSpace H] in
lemma positive_iff (D : Op H) : D.IsPositive ↔ ∀ x, 0 ≤ ⟪x,D x⟫_ℂ := by
  refine ⟨fun h => h.inner_nonneg_right,fun h => ?_⟩
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  rw [← inner_conj_symm (𝕜 := ℂ) (D x) x]
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (h x)
  change ((conj ⟪x,D x⟫_ℂ).re : ℂ) = _ ∧ 0 ≤ (conj ⟪x,D x⟫_ℂ).re
  refine ⟨?_,hr⟩
  apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.conj_im,← hi,neg_zero]

lemma operator_positive (v : Tensor I H) : (operator (dyad v v)).IsPositive := by
  apply (positive_iff _).mpr
  intro x
  rw [← (dyad_elements v v x x).tsum_eq]
  apply tsum_nonneg
  intro i
  rw [← inner_conj_symm (𝕜 := ℂ) (v i) x]
  exact star_mul_self_nonneg _


omit [CompleteSpace H] in
lemma parseval (b : HilbertBasis J ℂ H) (x : H) :
    HasSum (fun j => ‖⟪b j,x⟫_ℂ‖^2) (‖x‖^2) := by
  simpa only [HilbertBasis.repr_apply_apply,LinearIsometryEquiv.norm_map]
    using norm_sum (b.repr x)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {I J : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma swap_sums {B : Type} [NormedAddCommGroup B] [CompleteSpace B] {a : B}
    {f : I → J → B} {g : I → B} {h : J → B}
    (hs : Summable (Function.uncurry f)) (hi : ∀ i, HasSum (f i) (g i))
    (hj : ∀ j, HasSum (fun i => f i j) (h j)) (hg : HasSum g a) : HasSum h a := by
  have h1 := hs.prod_symm.hasSum.prod_fiberwise hj
  have h2 := hs.hasSum.prod_fiberwise hi
  change HasSum h (∑' p : J × I, Function.uncurry f ((Equiv.prodComm J I) p)) at h1
  rwa [(Equiv.prodComm J I).tsum_eq (Function.uncurry f),h2.unique hg] at h1

omit [CompleteSpace H] in
lemma coeff_sum (b : HilbertBasis J ℂ H) (u : Tensor I H) :
    Summable (fun p : I × J => ‖⟪b p.2,u p.1⟫_ℂ‖^2) := by
  rw [summable_prod_of_nonneg (fun p => sq_nonneg _)]
  refine ⟨fun i => (parseval b (u i)).summable,?_⟩
  simp_rw [(parseval b _).tsum_eq]
  exact (norm_sum u).summable

lemma basis_pair (b : HilbertBasis J ℂ H) (u v : Tensor I H) :
    HasSum (fun j => ⟪b j,operator (dyad u v) (b j)⟫_ℂ) ⟪u,v⟫_ℂ := by
  refine swap_sums (f := fun i j => ⟪u i,b j⟫_ℂ * ⟪b j,v i⟫_ℂ) ?_
    (fun i => b.hasSum_inner_mul_inner _ _) (fun j => dyad_elements u v (b j) (b j))
    (lp.hasSum_inner u v)
  apply Summable.of_norm_bounded ((coeff_sum b u).add (coeff_sum b v))
  rintro ⟨i,j⟩
  dsimp only [Function.uncurry]
  rw [norm_mul,norm_inner_symm]
  nlinarith [sq_nonneg (‖⟪b j,u i⟫_ℂ‖ - ‖⟪b j,v i⟫_ℂ‖),
    sq_nonneg ‖⟪b j,u i⟫_ℂ‖,sq_nonneg ‖⟪b j,v i⟫_ℂ‖]

lemma left_product (B : Op H) (u v : Tensor I H) :
    operator (dyad u (amplify I B v)) = B * operator (dyad u v) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  change _ = ⟪x,B (operator (dyad u v) y)⟫_ℂ
  rw [← B.adjoint_inner_left,← (dyad_elements u (amplify I B v) _ _).tsum_eq,
    ← (dyad_elements u v _ _).tsum_eq]
  simp only [Tensor.apply_amp,B.adjoint_inner_left]

theorem basis_trace (b : HilbertBasis J ℂ H) (ρ : Trace H) (B : Op H) :
    HasSum (fun j => ⟪b j,B (operator ρ (b j))⟫_ℂ) (ρ.val B) := by
  obtain ⟨I,u,v,rfl⟩ := expansion ρ
  have h := basis_pair b u (amplify I B v)
  rw [left_product] at h
  exact h

theorem operator_injective : Function.Injective (operator (H := H)) := by
  intro ρ σ h
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ H
  apply Subtype.ext
  apply LinearMap.ext
  intro B
  have ht := basis_trace b ρ B
  rw [h] at ht
  exact ht.unique (basis_trace b σ B)

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Boson.PositiveKernel Tensor InnerProductSpace Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {I J : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma positive_kernel {D : Op H} (h : D.IsPositive) :
    PositiveKernel (fun x y => ⟪x,D y⟫_ℂ) := by
  intro I _ f
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [conjTranspose_apply,of_apply,Complex.star_def,inner_conj_symm,
      h.inner_left_eq_inner_right]
  · intro v
    have hv := h.inner_nonneg_right (∑ i, v i • f i)
    convert hv using 1
    simp only [dotProduct,Matrix.mulVec,of_apply,Pi.star_apply,Complex.star_def,
      map_sum,map_smul,sum_inner,_root_.inner_sum,inner_smul_left,inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
lemma ray_ext {g : H → H → ℂ} [Fact (PositiveKernel g)] (x y : Hilbert g)
    (he : ∀ z, ⟪ray g z,x⟫_ℂ = ⟪ray g z,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  apply by_rays (p := fun w => ⟪w,x⟫_ℂ = ⟪w,y⟫_ℂ)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (by simp) _ _ he
  · intro u v hu hv
    rw [inner_add_left,inner_add_left,hu,hv]
  · intro c v hv
    rw [inner_smul_left,inner_smul_left,hv]

theorem positive_factor {D : Op H} (h : D.IsPositive) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (S : H →L[ℂ] K), ∀ x y, ⟪S x,S y⟫_ℂ = ⟪x,D y⟫_ℂ := by
  let g := fun x y => ⟪x,D y⟫_ℂ
  let : Fact (PositiveKernel g) := ⟨positive_kernel h⟩
  let S : H →ₗ[ℂ] Hilbert g := {
    toFun := ray g
    map_add' := fun x y => by
      apply ray_ext
      intro z
      rw [inner_add_right,ray_ip,ray_ip,ray_ip]
      simp [g,inner_add_right]
    map_smul' := fun c x => by
      apply ray_ext
      intro z
      change _ = ⟪_,c • ray g x⟫_ℂ
      rw [inner_smul_right,ray_ip,ray_ip]
      simp [g,inner_smul_right] }
  have he (x y : H) : ⟪S x,S y⟫_ℂ = ⟪x,D y⟫_ℂ := ray_ip x y
  have hb (x : H) : ‖S x‖ ≤ Real.sqrt ‖D‖ * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    have hq : ‖⟪S x,S x⟫_ℂ‖ = ‖S x‖^2 := by
      rw [ip_square,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _),← hq,he]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (D.le_opNorm x)
      (norm_nonneg x)).trans_eq (by ring))
  exact ⟨Hilbert g,_,_,inferInstance,S.mkContinuous _ hb,he⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {I J : Type} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The usual finite diagonal trace condition, with respect to some
orthonormal basis. Basis independence is a conclusion. -/
def FiniteTrace (D : Op H) : Prop :=
  ∃ (J : Type) (b : HilbertBasis J ℂ H), Summable fun j => ⟪b j,D (b j)⟫_ℂ

variable [CompleteSpace H]

theorem finite_trace (ρ : Trace H) : FiniteTrace (operator ρ) := by
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ H
  exact ⟨J,b,(basis_trace b ρ 1).summable⟩

lemma adjoint_hilbert_schmidt [CompleteSpace K] (S : H →L[ℂ] K)
    (b : HilbertBasis J ℂ H) (a : HilbertBasis I ℂ K)
    (hs : Summable fun j => ‖S (b j)‖^2) :
    Summable fun i => ‖S.adjoint (a i)‖^2 := by
  have he (i : I) : HasSum (fun j => ‖⟪a i,S (b j)⟫_ℂ‖^2) (‖S.adjoint (a i)‖^2) := by
    simp_rw [← S.adjoint_inner_left,norm_inner_symm _ (b _)]
    exact parseval b _
  exact (swap_sums (f := fun j i => ‖⟪a i,S (b j)⟫_ℂ‖^2)
    (coeff_sum a (⟨fun j => S (b j),Tensor.mem hs⟩ : Tensor J K))
    (fun j => parseval a _) he hs.hasSum).summable

theorem positive_trace_class (D : Op H) :
    D.IsPositive ∧ FiniteTrace D ↔ ∃ (I : Type) (v : Tensor I H), operator (dyad v v) = D := by
  constructor
  · rintro ⟨hp,J,b,ht⟩
    obtain ⟨K,n,k,m,S,hS⟩ := positive_factor hp
    obtain ⟨I,a,_⟩ := exists_hilbertBasis ℂ K
    have hs : Summable fun j => ‖S (b j)‖^2 := by
      have he := ht.hasSum.mapL Complex.reCLM
      simp only [← hS,ip_square,Complex.reCLM_apply,Complex.ofReal_re] at he
      exact he.summable
    let v : Tensor I H := ⟨fun i => S.adjoint (a i),Tensor.mem (adjoint_hilbert_schmidt S b a hs)⟩
    refine ⟨I,v,?_⟩
    ext y
    apply ext_inner_left ℂ
    intro x
    rw [← (dyad_elements v v x y).tsum_eq,← hS,← (a.hasSum_inner_mul_inner (S x) (S y)).tsum_eq]
    apply tsum_congr
    intro i
    change ⟪S.adjoint (a i),y⟫_ℂ * ⟪x,S.adjoint (a i)⟫_ℂ = _
    rw [S.adjoint_inner_left,S.adjoint_inner_right,mul_comm]
  · rintro ⟨I,v,rfl⟩
    exact ⟨operator_positive _,finite_trace _⟩

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {I J L : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Tensor

variable [Fintype L]

def pack (v : L → Tensor I H) : Tensor I (Tensor L H) := by
  let w : I → Tensor L H := fun i => ⟨fun l => v l i, Tensor.mem (hasSum_fintype _).summable⟩
  have hw (i : I) : ‖w i‖^2 = ∑ l, ‖v l i‖^2 := by
    rw [← (norm_sum (w i)).tsum_eq,tsum_fintype]
  refine ⟨w,Tensor.mem ?_⟩
  simp_rw [hw]
  exact (hasSum_sum (fun l _ => norm_sum (v l))).summable

@[simp] lemma pack_apply (v : L → Tensor I H) (i : I) (l : L) :
    pack v i l = v l i := rfl

def cut (v : Tensor I (Tensor L H)) (l : L) : Tensor I H :=
  amplify I (coord l) v

omit [Fintype L] in
@[simp] lemma cut_apply (v : Tensor I (Tensor L H)) (l : L) (i : I) :
    cut v l i = v i l := rfl

lemma cut_pack (v : L → Tensor I H) (l : L) : cut (pack v) l = v l := ext fun _ => rfl

lemma pack_cut (v : Tensor I (Tensor L H)) : pack (cut v) = v := ext fun _ => ext fun _ => rfl

lemma pack_inner (u v : L → Tensor I H) :
    ⟪pack u,pack v⟫_ℂ = ∑ l, ⟪u l,v l⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  have he (i : I) : ⟪pack u i,pack v i⟫_ℂ = ∑ l, ⟪u l i,v l i⟫_ℂ := by
    rw [lp.inner_eq_tsum,tsum_fintype]
    rfl
  simp_rw [he]
  exact (hasSum_sum (fun l _ => lp.hasSum_inner (𝕜 := ℂ) (u l) (v l))).tsum_eq

end Tensor

variable [CompleteSpace H] [DecidableEq L]

lemma block_elements (v : Tensor I (Tensor L H)) (i j : L) (x y : H) :
    ⟪incl j x,operator (dyad v v) (incl i y)⟫_ℂ =
      ⟪x,operator (dyad (cut v i) (cut v j)) y⟫_ℂ := by
  rw [← (dyad_elements _ _ _ _).tsum_eq,← (dyad_elements (cut v i) _ _ _).tsum_eq]
  apply tsum_congr
  intro k
  rw [incl_apply,incl_apply,lp.inner_single_left,lp.inner_single_right]
  rfl

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {I L : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype L] [DecidableEq L]

def Blocks (D : Op (Tensor L H)) (ρ : L → L → Trace H) : Prop :=
  ∀ i j x y, ⟪incl j x,D (incl i y)⟫_ℂ = ⟪x,operator (ρ i j) y⟫_ℂ

omit [Fintype L] in
lemma Blocks.unique {D E : Op (Tensor L H)} {ρ : L → L → Trace H}
    (h : Blocks D ρ) (k : Blocks E ρ) : D = E := by
  apply ext_single
  intro i y
  apply Tensor.ext
  intro j
  apply ext_inner_left ℂ
  intro x
  have he := (h i j x y).trans (k i j x y).symm
  rwa [incl_apply,lp.inner_single_left,lp.inner_single_left] at he

omit [Fintype L] in
lemma Blocks.exists_columns {D : Op (Tensor L H)} {ρ : L → L → Trace H}
    (h : Blocks D ρ) (hp : D.IsPositive) (ht : FiniteTrace D) : PositiveBlock ρ := by
  obtain ⟨I,v,rfl⟩ := (positive_trace_class D).mp ⟨hp,ht⟩
  refine ⟨I,cut v,fun i j => operator_injective ?_⟩
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [← h,block_elements]

/-- A family of marginals in the predual is positive precisely if the
block operator with the reversed indices is positive and trace class. -/
theorem block_iff (ρ : L → L → Trace H) :
    PositiveBlock ρ ↔ ∃! D : Op (Tensor L H), D.IsPositive ∧ FiniteTrace D ∧ Blocks D ρ := by
  constructor
  · rintro ⟨I,v,hv⟩
    have h : Blocks (operator (dyad (pack v) (pack v))) ρ := by
      intro i j x y
      rw [block_elements,cut_pack,cut_pack,hv]
    exact ⟨_,⟨operator_positive _,finite_trace _,h⟩,fun _ h' => h'.2.2.unique h⟩
  · rintro ⟨D,⟨hp,ht,h⟩,_⟩
    exact h.exists_columns hp ht

theorem block_trace {D : Op (Tensor L H)} {ρ : L → L → Trace H}
    (h : Blocks D ρ) (hp : D.IsPositive) (ht : FiniteTrace D)
    (b : HilbertBasis I ℂ (Tensor L H)) :
    HasSum (fun i => ⟪b i,D (b i)⟫_ℂ) (∑ l, tr (ρ l l)) := by
  obtain ⟨J,v,hv⟩ := h.exists_columns hp ht
  have he : D = operator (dyad (pack v) (pack v)) := by
    apply h.unique
    intro i j x y
    rw [block_elements,cut_pack,cut_pack,hv]
  rw [he]
  simp_rw [hv,tr_dyad]
  rw [← pack_inner]
  exact basis_pair _ _ _

variable {X : System} {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℝ A] (C : Chart X A)

/-- Finite-reference operator version of the matrix test. -/
theorem operator_bochner (f : Family X L) :
    Normal X f ↔ ∃! D : Op (Tensor L C.Space), D.IsPositive ∧ FiniteTrace D ∧
      ∃ ρ, Blocks D ρ ∧ C.symbols ρ = f := by
  rw [matrix_trace_bochner C]
  constructor
  · rintro ⟨ρ,⟨hp,hf⟩,hu⟩
    obtain ⟨D,⟨hD,tD,eD⟩,_⟩ := (block_iff ρ).mp hp
    refine ⟨D,⟨hD,tD,ρ,eD,hf⟩,?_⟩
    rintro E ⟨hE,tE,σ,eE,hσ⟩
    have he := hu σ ⟨eE.exists_columns hE tE,hσ⟩
    subst σ
    exact eE.unique eD
  · rintro ⟨D,⟨hD,tD,ρ,eD,hf⟩,_⟩
    refine ⟨ρ,⟨eD.exists_columns hD tD,hf⟩,?_⟩
    intro σ hσ
    funext i j
    exact C.injective (congrFun (congrFun (hσ.2.trans hf.symm) i) j)

end GaussianActivation.Oscillator

end
