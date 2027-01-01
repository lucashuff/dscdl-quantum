module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.Ring

/-! # One suspension pivot at every depth

A row has one scalar and one deck permutation in each entry.
Test its kernel on the regular module of the fixed quotient. Nonzero
kernels lift to nonzero scalar functions, and have a nonzero fixed
vector for right translations by the finite normal two-subgroup.
-/

@[expose] public section
noncomputable section
namespace FTQC.Suspension
open scoped BigOperators Classical
open Module

variable {K G J I R M N : Type} [Field K] [Group G] [Group J]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

abbrev Action (K G M : Type) [Field K] [Group G] [AddCommGroup M] [Module K M] :=
  G →* Module.End K M

def regular (K G : Type) [Field K] [Group G] : Action K G (G → K) where
  toFun g := {
    toFun := fun f x => f (g⁻¹*x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; change f ((1:G)⁻¹ * x) = f x; rw [inv_one,one_mul]
  map_mul' a b := by
    ext f x
    change f ((a*b)⁻¹*x) = f (b⁻¹*(a⁻¹*x))
    rw [mul_inv_rev,mul_assoc]

variable [Fintype I] (c : R → I → K) (s : R → I → G)

def rows (ρ : Action K G M) : (I → M) →ₗ[K] (R → M) where
  toFun x a := ∑ i, c a i • ρ (s a i) (x i)
  map_add' x y := by
    funext a
    simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' b x := by
    funext a
    simp only [Pi.smul_apply,RingHom.id_apply,map_smul,Finset.smul_sum,smul_comm b]

theorem apply_rows (ρ : Action K G M) (x : I → M) (a : R) :
    rows c s ρ x a = ∑ i, c a i • ρ (s a i) (x i) := rfl

theorem natural (ρ : Action K G M) (τ : Action K G N) (f : M →ₗ[K] N)
    (h : ∀ g v, f (ρ g v) = τ g (f v)) (x : I → M) :
    rows c s τ (fun i => f (x i)) = fun a => f (rows c s ρ x a) := by
  funext a
  simp only [apply_rows,map_sum,map_smul,h]

theorem apply_regular (x : I → G → K) (a : R) (u : G) :
    rows c s (regular K G) x a u = ∑ i, c a i * x i ((s a i)⁻¹*u) := by
  rw [apply_rows,Finset.sum_apply]
  rfl

def orbit (ρ : Action K G M) (φ : Dual K M) : M →ₗ[K] (G → K) where
  toFun x g := φ (ρ g⁻¹ x)
  map_add' a b := by funext g; simp only [map_add,Pi.add_apply]
  map_smul' a b := by funext g; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem equivariant (ρ : Action K G M) (φ : Dual K M) (g : G) (x : M) :
    orbit ρ φ (ρ g x) = regular K G g (orbit ρ φ x) := by
  funext h
  change φ (ρ h⁻¹ (ρ g x)) = φ (ρ (g⁻¹*h)⁻¹ x)
  rw [mul_inv_rev,inv_inv,map_mul]
  rfl

theorem by_regular (ok : Function.Injective (rows c s (regular K G))) (ρ : Action K G M) :
    Function.Injective (rows c s ρ) := by
  intro x y h
  funext i
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  have a := ok (((natural c s ρ (regular K G) (orbit ρ φ) (equivariant ρ φ) x).trans
    (congrArg (fun z : R → M => fun j => orbit ρ φ (z j)) h)).trans
    (natural c s ρ (regular K G) (orbit ρ φ) (equivariant ρ φ) y).symm)
  have b : φ (ρ (1:G)⁻¹ (x i)) = φ (ρ (1:G)⁻¹ (y i)) := congrFun (congrFun a i) 1
  rw [inv_one,map_one] at b
  rw [map_sub,sub_eq_zero]
  exact b

namespace Kernel

abbrev Space := LinearMap.ker (rows c s (regular K G))

def right (g : G) (w : Space c s) : Space c s :=
  ⟨fun i x => w.val i (x*g),by
    rw [LinearMap.mem_ker]
    funext a x
    have h := congrFun (congrFun (LinearMap.mem_ker.mp w.property) a) (x*g)
    rw [apply_regular] at h ⊢
    simp only [mul_assoc]
    exact h⟩

@[instance_reducible] def action (π : G →* J) : MulAction π.ker (Space c s) where
  smul g w := right c s g.val w
  one_smul w := Subtype.ext (by funext i x; exact congrArg (w.val i) (mul_one x))
  mul_smul u v w := Subtype.ext (by funext i x; exact congrArg (w.val i) (mul_assoc _ _ _).symm)

theorem even {V : Type} [AddCommGroup V] [Module K V] [CharP K 2] {x : V} (h : x ≠ 0) :
    2 ∣ Nat.card V := by
  have a : (2:ℕ) • x = 0 := by rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat,CharTwo.two_eq_zero,zero_smul]
  have b : addOrderOf x = 2 := (Nat.dvd_prime Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr a) |>.resolve_left fun e => h (by simpa [e] using addOrderOf_nsmul_eq_zero x)
  rw [← b]
  exact addOrderOf_dvd_natCard x

variable (π : G →* J)

theorem fixed [Finite G] [Finite K] [CharP K 2] (two : IsPGroup 2 π.ker)
    (w : Space c s) (nz : w ≠ 0) :
    ∃ x : Space c s, x ≠ 0 ∧ ∀ (i : I) (u v : G), π u = π v → x.val i u = x.val i v := by
  let := action c s π
  have h : (0 : Space c s) ∈ MulAction.fixedPoints π.ker (Space c s) := fun _ => rfl
  obtain ⟨x,hx,n⟩ := two.exists_fixed_point_of_prime_dvd_card_of_fixed_point (Space c s)
    (even (K:=K) nz) h
  refine ⟨x,n.symm,?_⟩
  intro i u v e
  let g : π.ker := ⟨v⁻¹*u,by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]⟩
  have eq : x.val i (v*(v⁻¹*u)) = x.val i v :=
    congrFun (congrFun (congrArg Subtype.val (hx g)) i) v
  rwa [mul_inv_cancel_left] at eq

/-- Lift from the small regular module. The original matrix may be
rectangular and its entries need not be central. -/
theorem lift [Finite G] [Finite K] [CharP K 2] (onto : Function.Surjective π)
    (two : IsPGroup 2 π.ker)
    (base : Function.Injective (rows c (fun a i => π (s a i)) (regular K J))) :
    Function.Injective (rows c s (regular K G)) := by
  intro u v h
  by_contra ne
  let w : Space c s := ⟨u-v,LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self])⟩
  obtain ⟨x,n,hx⟩ := fixed c s π two w (fun b => ne (sub_eq_zero.mp (congrArg Subtype.val b)))
  let r := Function.surjInv onto
  have f : ∀ j, π (r j) = j := Function.surjInv_eq onto
  let y (i : I) (j : J) := x.val i (r j)
  have q : rows c (fun a i => π (s a i)) (regular K J) y = 0 := by
    funext a j
    have t := congrFun (congrFun (LinearMap.mem_ker.mp x.property) a) (r j)
    rw [apply_regular] at t ⊢
    exact Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (fun z => c a i * z)
      (hx i _ _ (by rw [f,map_mul,map_inv,f]))) t
  have z := base (q.trans (map_zero _).symm)
  apply n
  apply Subtype.ext
  funext i g
  exact (hx i g (r (π g)) (f _).symm).trans (congrFun (congrFun z i) _)

end Kernel

/-- The only finite field calculation depends on the dimension of the
fixed quotient and the pivot size. -/
theorem pencil [Fintype K] [FiniteDimensional K M] (A B : Module.End K M)
    (iso : Function.Injective A) (big : finrank K M < Fintype.card Kˣ) :
    ∃ u : Kˣ, Function.Injective (A + (u:K) • B) := by
  let e := LinearEquiv.ofBijective A ⟨iso,LinearMap.injective_iff_surjective.mp iso⟩
  let T : Module.End K M := e.symm.toLinearMap.comp B
  by_contra! h
  have bad (u : Kˣ) : ∃ v, T.HasEigenvector (-(↑u⁻¹:K)) v := by
    have a := h u
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff] at a
    push Not at a
    obtain ⟨v,hv,nv⟩ := a
    refine ⟨v,Module.End.mem_eigenspace_iff.mpr ?_,nv⟩
    have z : A v + (↑u:K) • B v = 0 := LinearMap.mem_ker.mp hv
    have eq : (↑u:K) • B v = - A v := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    apply e.injective
    change e (e.symm (B v)) = e _
    rw [e.apply_symm_apply,map_smul]
    change B v = -(↑u⁻¹:K) • A v
    rw [neg_smul,← smul_neg,← eq,smul_smul,Units.inv_mul,one_smul]
  choose v hv using bad
  have sep : Function.Injective (fun u : Kˣ => -(↑u⁻¹:K)) :=
    fun u w h => inv_injective (Units.ext (neg_injective h))
  exact big.not_ge (T.eigenvectors_linearIndependent' _ sep v hv).fintype_card_le_finrank

namespace Pivot
variable {U V : Type} [Fintype U] [Fintype V]
  (A : (U ⊕ V) → U → K) (B : (U ⊕ V) → V → K)
  (s : (U ⊕ V) → G)

def factors (u : K) : U ⊕ V → K := Sum.elim (fun _ => u) (fun _ => 1)

def coefficients (u : K) (a : U ⊕ V) : U ⊕ V → K :=
  Sum.elim (A a) (fun i => factors u a * B a i)

def vary (a : U ⊕ V) : U ⊕ V → K :=
  Sum.elim (fun _ => 0) (fun i => (Sum.elim (fun _ => (1:K)) (fun _ => 0) a) * B a i)

def move (a : U ⊕ V) : U ⊕ V → G := Sum.elim (fun _ => 1) (fun _ => s a)

def test (u : K) (ρ : Action K G M) : Module.End K ((U ⊕ V) → M) :=
  rows (coefficients A B u) (move s) ρ

theorem pencil_eq (u : K) (ρ : Action K G M) :
    test A B s u ρ = test A B s 0 ρ + u • rows (vary B) (move s) ρ := by
  have h (a i : U ⊕ V) :
      coefficients A B u a i = coefficients A B 0 a i + u * vary B a i := by
    cases a <;> cases i <;> simp [coefficients,factors,vary]
  apply LinearMap.ext
  intro x
  funext a
  simp only [test,apply_rows,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,h,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

def Minor {T : Type} [Fintype T] (a : T → T → K) : Prop :=
  ∀ x : T → K, (∀ i, ∑ j, a i j * x j = 0) → ∀ j, x j = 0

theorem formula (u : K) (ρ : Action K G M) (x : U ⊕ V → M) (a : U ⊕ V) :
    test A B s u ρ x a =
      (∑ i, A a i • x (.inl i)) +
      factors u a • ρ (s a) (∑ i, B a i • x (.inr i)) := by
  rw [test,apply_rows,Fintype.sum_sum_type]
  simp only [coefficients,move,Sum.elim_inl,Sum.elim_inr,map_one,
    Module.End.one_apply,map_sum,map_smul,mul_smul,Finset.smul_sum]

variable (hA : Minor fun i => A (.inl i)) (hB : Minor fun i => B (.inr i))

include hA hB in
theorem triangular :
    Function.Injective (test A B s 0 (regular K G)) := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro x hx
  have hz (a : U ⊕ V) := congrFun (LinearMap.mem_ker.mp hx) a
  have left (i : U) : x (.inl i) = 0 := by
    funext y
    apply hA (fun j => x (.inl j) y) _ i
    intro a
    have p := hz (.inl a)
    rw [formula,show factors (0:K) (Sum.inl a : U ⊕ V) = 0 from rfl,zero_smul,add_zero] at p
    have q := congrFun p y
    rw [Finset.sum_apply] at q
    exact q
  funext a
  cases a with
  | inl a => exact left a
  | inr j =>
    funext y
    apply hB (fun i => x (.inr i) y) _ j
    intro a
    have p := hz (.inr a)
    simp only [formula,left,smul_zero,Finset.sum_const_zero,zero_add,
      show factors (0:K) (Sum.inr a : U ⊕ V) = 1 from rfl,one_smul] at p
    have q : (∑ i, B (.inr a) i • x (.inr i)) ((s (.inr a))⁻¹*(s (.inr a)*y)) = 0 :=
      congrFun p (s (.inr a)*y)
    rw [inv_mul_cancel_left,Finset.sum_apply] at q
    exact q

include hA hB in
theorem choose [Fintype K] [Fintype G]
    (large : (Fintype.card U + Fintype.card V)*Fintype.card G < Fintype.card Kˣ) :
    ∃ u : Kˣ, Function.Injective (test A B s u (regular K G)) := by
  have dim : finrank K ((U ⊕ V) → G → K) < Fintype.card Kˣ := by
    rw [Module.finrank_pi_fintype,Module.finrank_pi,Finset.sum_const,Finset.card_univ,Fintype.card_sum,smul_eq_mul]
    exact large
  obtain ⟨u,h⟩ := pencil _ (rows (vary B) (move s) (regular K G))
    (triangular A B s hA hB) dim
  exact ⟨u,by rw [pencil_eq]; exact h⟩

theorem lift [Finite G] [Finite K] [CharP K 2]
    (π : G →* J) (onto : Function.Surjective π) (two : IsPGroup 2 π.ker)
    (t : (U ⊕ V) → J) (fixed : ∀ a, π (s a) = t a)
    {u : K} (selected : Function.Injective (test A B t u (regular K J))) (ρ : Action K G M) :
    Function.Injective (test A B s u ρ) := by
  apply by_regular
  apply Kernel.lift _ _ π onto two
  have e : (fun a i => π (move s a i)) = move t := by
    funext a i
    cases i <;> simp [move,fixed]
  rw [e]
  exact selected

end Pivot

namespace Axis

variable {a b : ℕ}
abbrev Ends (a b : ℕ) := Fin a ⊕ Fin b

def eval (a : ℕ) (z : R → K) (r : R) (i : Fin a) := z r ^ i.val

theorem minor (z : R ↪ K) (f : Fin a ↪ R) : Pivot.Minor (fun i => eval a z (f i)) := by
  intro x h j
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (z.injective.comp f.injective) (v:=x) h) j

variable (z : R ↪ K) (pick : Ends a b ↪ R)

def A (z : R ↪ K) (pick : Ends a b ↪ R) (r : Ends a b) := eval a z (pick r)
def B (z : R ↪ K) (pick : Ends a b ↪ R) (r : Ends a b) := eval b z (pick r)

theorem select [Fintype K] [Fintype J] (r : R → J)
    (big : (a+b) * Fintype.card J < Fintype.card Kˣ) :
    ∃ u : Kˣ, Function.Injective
      (Pivot.test (A z pick) (B z pick) (fun i => r (pick i)) u (regular K J)) :=
  Pivot.choose _ _ _
    (minor z ⟨fun i => pick (.inl i),fun _ _ h => Sum.inl.inj (pick.injective h)⟩)
    (minor z ⟨fun i => pick (.inr i),fun _ _ h => Sum.inr.inj (pick.injective h)⟩)
    (by simpa using big)

def mult (pick : Ends a b ↪ R) (u : Kˣ) (r : R) : Kˣ :=
  if ∃ i : Fin a, pick (.inl i) = r then u else 1

def matrix (z : R ↪ K) (pick : Ends a b ↪ R) (u : Kˣ) (r : R) : Ends a b → K :=
  Sum.elim (eval a z r) (fun i => (mult pick u r : K) * eval b z r i)

def labels (s : R → G) (r : R) : Ends a b → G :=
  Sum.elim (fun _ => 1) (fun _ => s r)

theorem picked (u : Kˣ) (i : Ends a b) :
    matrix z pick u (pick i) = Pivot.coefficients (A z pick) (B z pick) u i := by
  have h : (mult pick u (pick i) : K) = Pivot.factors (u:K) i := by
    cases i with
    | inl j => rw [mult,ite_eq_left ⟨j,rfl⟩]; rfl
    | inr j =>
      rw [mult,ite_eq_right (by rintro ⟨k,e⟩; cases pick.injective e)]
      rfl
  rw [matrix,h]
  rfl

end Axis

variable (pick : I → R)

def square (ρ : Action K G M) : Module.End K (I → M) :=
  rows (fun j => c (pick j)) (fun j => s (pick j)) ρ

def Universal : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module K M] [Finite M] (ρ : Action K G M),
    Function.Bijective (square c s pick ρ)

namespace Axis
variable {a b : ℕ} (z : R ↪ K) (pick : Ends a b ↪ R)

/-- A fixed grid, one residue list, one choice of nonzero row factors.
The group, the matching lifts and the coefficient action can all vary. -/
theorem uniform [Fintype K] [Fintype J] [CharP K 2] (r : R → J)
    (big : (a+b) * Fintype.card J < Fintype.card Kˣ) :
    ∃ u : Kˣ, ∀ (G : Type) [Group G] [Finite G] (π : G →* J),
      Function.Surjective π → IsPGroup 2 π.ker → ∀ s : R → G, (∀ i, π (s i) = r i) →
        Universal (matrix z pick u) (labels s) pick := by
  obtain ⟨u,h⟩ := select z pick r big
  refine ⟨u,?_⟩
  intro G _ _ π sur two s fixed M _ _ _ ρ
  apply Finite.injective_iff_bijective.mp
  unfold square
  simp only [picked]
  exact Pivot.lift (A z pick) (B z pick) (fun i => s (pick i)) π sur two
    (fun i => r (pick i)) (fun i => fixed _) h ρ

end Axis

def on (p : I → R) : (R → M) →ₗ[K] (I → M) where
  toFun x i := x (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {c s pick}

namespace Universal
variable (u : Universal c s pick) [Finite M] [Finite N]

def solve (u : Universal c s pick) (ρ : Action K G M) : (R → M) →ₗ[K] (I → M) :=
  (LinearEquiv.ofBijective _ (u M ρ)).symm.toLinearMap.comp (on pick)

theorem solved (u : Universal c s pick) (ρ : Action K G M) (y : R → M) :
    square c s pick ρ (u.solve ρ y) = on (K:=K) pick y :=
  (LinearEquiv.ofBijective _ (u M ρ)).apply_symm_apply _

theorem undo (u : Universal c s pick) (ρ : Action K G M) (x : I → M) :
    u.solve ρ (rows c s ρ x) = x := by
  apply (u M ρ).1
  rw [solved]
  rfl

def erase (u : Universal c s pick) (ρ : Action K G M) : Module.End K (R → M) :=
  LinearMap.id - (rows c s ρ).comp (u.solve ρ)

theorem erase_apply (u : Universal c s pick) (ρ : Action K G M) (y : R → M) :
    u.erase ρ y = y - rows c s ρ (u.solve ρ y) := rfl

theorem remove (u : Universal c s pick) (ρ : Action K G M) (x : I → M) :
    u.erase ρ (rows c s ρ x) = 0 := by
  rw [erase_apply,undo,sub_self]

theorem stays (u : Universal c s pick) (ρ : Action K G M) (y : R → M)
    (rest : ∀ i, y (pick i) = 0) : u.erase ρ y = y := by
  have h : u.solve ρ y = 0 := by
    apply (u M ρ).1
    rw [solved,map_zero]
    exact funext rest
  rw [erase_apply,h,map_zero,sub_zero]

theorem transport (u : Universal c s pick) (ρ : Action K G M) (τ : Action K G N)
    (f : M →ₗ[K] N) (h : ∀ g v, f (ρ g v) = τ g (f v)) (y : R → M) :
    u.solve τ (fun a => f (y a)) = fun i => f (u.solve ρ y i) := by
  apply (u N τ).1
  rw [solved]
  change _ = rows (fun i => c (pick i)) (fun i => s (pick i)) _ _
  rw [natural _ _ ρ τ f h]
  change _ = fun i => f (square c s pick ρ (u.solve ρ y) i)
  rw [solved]
  rfl

theorem commute (u : Universal c s pick) (ρ : Action K G M) (τ : Action K G N)
    (f : M →ₗ[K] N) (h : ∀ g v, f (ρ g v) = τ g (f v)) (y : R → M) :
    u.erase τ (fun a => f (y a)) = fun a => f (u.erase ρ y a) := by
  rw [erase_apply,transport u ρ τ f h,natural _ _ ρ τ f h,erase_apply]
  funext a
  exact (map_sub f _ _).symm

end Universal

/-- One complementary edge in the extra direction. -/
def single (t : R) : M →ₗ[K] (R → M) where
  toFun x r := if r = t then x else 0
  map_add' x y := by funext r; split <;> simp_all
  map_smul' a x := by funext r; split <;> simp_all

theorem single_at (t : R) (x : M) : single (K:=K) t x t = x := ite_eq_left rfl

theorem single_apply (t : R) (x : M) (r : R) :
    single (K:=K) t x r = if r = t then x else 0 := rfl

theorem single_comp (t : R) (x : M) (f : M →ₗ[K] N) :
    single t (f x) (K:=K) = fun r => f (single (K:=K) t x r) := by
  funext r
  simp only [single_apply]
  split <;> simp

namespace Image

variable {X Y W Z D E : Type}
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
  [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
  (d : X →ₗ[K] Y) (d' : Y →ₗ[K] D)
  (f : X →ₗ[K] Z) (b : W →ₗ[K] Z)

/-- Z can be the whole product of output blocks. The input x is
shared by all outputs. The correction w varies with the representative. -/
def Classes (z : Z) := ∃ x, d x = 0 ∧ ∃ w, z = f x + b w

variable (c : R → I → K) (s : R → I → G) (t : R)
   (τ : Action K G Y) (σ : Action K G Z)

/-- Equations for being a boundary in the triangular complex. Vertex
conditions use the old map in the next degree. -/
def Boundary (next : Y →ₗ[K] E) (out : Z →ₗ[K] E) (z : Z) :=
  ∃ (x : I → Y) (y : R → X) (v : I → Z) (w : R → W),
    (∀ i, d' (x i) = 0) ∧
    (fun r => d (y r)) = rows c s τ x ∧
    (∀ i, next (x i) = out (v i)) ∧
    single (K:=K) t z = (fun r => f (y r)) + rows c s σ v + (fun r => b (w r))

variable (next : Y →ₗ[K] E) (out : Z →ₗ[K] E)

theorem insert (z : Z) (h : Classes d f b z) :
    Boundary d d' f b c s t τ σ next out z := by
  obtain ⟨x,hx,w,rfl⟩ := h
  refine ⟨0,single (K:=K) t x,0,single (K:=K) t w,?_,?_,?_,?_⟩
  · simp
  · rw [← single_comp,hx,map_zero,map_zero]
  · simp
  rw [map_add,single_comp _ _ f,single_comp _ _ b,map_zero,add_zero]

variable [Finite X] [Finite Y] [Finite W] [Finite Z]
   (ρ : Action K G X) (ω : Action K G W)

theorem extract (u : Universal c s pick) (free : ∀ i, pick i ≠ t)
    (hd : ∀ g v, d (ρ g v) = τ g (d v))
    (hf : ∀ g v, f (ρ g v) = σ g (f v))
    (hb : ∀ g v, b (ω g v) = σ g (b v))
    (z : Z) (h : Boundary d d' f b c s t τ σ next out z) :
    Classes d f b z := by
  obtain ⟨x,y,v,w,_,close,_,eq⟩ := h
  refine ⟨u.erase ρ y t,?_,u.erase ω w t,?_⟩
  · have a := congrArg (u.erase τ) close
    rw [u.commute ρ τ d hd,u.remove] at a
    exact congrFun a t
  have rest : ∀ i, single (K:=K) t z (pick i) = 0 := fun i => ite_eq_right (free i)
  have a := congrArg (u.erase σ) eq
  rw [u.stays σ _ rest,map_add,map_add,u.remove,add_zero,
    u.commute ρ σ f hf,u.commute ω σ b hb] at a
  exact (single_at (K:=K) t z).symm.trans (congrFun a t)

end Image

/-! The same fixed-vector argument supplies interpolation on an entire
joint lift fibre. It is only used to choose sections, never to implement
a long convolution as a circuit. -/
namespace Fibre
variable [Fintype G] (f : G → K)

def mix : (G → K) →ₗ[K] (G → K) where
  toFun w x := ∑ a, f a * w (x*a⁻¹)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c w := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm c]

theorem mixture (w : G → K) (x : G) :
    mix f w x = ∑ a, w a * f (a⁻¹*x) := by
  let e := (Equiv.inv G).trans (Equiv.mulLeft x)
  refine Fintype.sum_equiv e (fun a => f a * w (x*a⁻¹)) _ ?_
  intro a
  change f a * w (x*a⁻¹) = w (x*a⁻¹) * f ((x*a⁻¹)⁻¹*x)
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,mul_comm]

abbrev Space := LinearMap.ker (mix f)

def translate (g : G) (w : Space f) : Space f :=
  ⟨fun a => w.val (g⁻¹*a),by
    apply LinearMap.mem_ker.mpr
    funext x
    change ∑ a, f a * w.val (g⁻¹*(x*a⁻¹)) = 0
    simp only [← mul_assoc]
    exact congrFun (LinearMap.mem_ker.mp w.property) (g⁻¹*x)⟩

@[instance_reducible] def action : MulAction G (Space f) where
  smul g x := translate f g x
  one_smul x := Subtype.ext (by funext a; exact congrArg x.val (by rw [inv_one,one_mul]))
  mul_smul g h x := Subtype.ext (by funext a; exact congrArg x.val (by rw [mul_inv_rev,mul_assoc]))

theorem span [Finite K] [CharP K 2] (two : IsPGroup 2 G) (aug : ∑ a, f a ≠ 0) :
    Function.Bijective (mix f) := by
  apply Finite.injective_iff_bijective.mp
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro x h
  by_contra bad
  let := action f
  let w : Space f := ⟨x,h⟩
  have m : (0 : Space f) ∈ MulAction.fixedPoints G (Space f) := fun _ => rfl
  have ne : w ≠ 0 := fun a => bad (congrArg Subtype.val a)
  obtain ⟨y,hy,n⟩ := two.exists_fixed_point_of_prime_dvd_card_of_fixed_point (Space f)
    (Kernel.even (K:=K) ne) m
  have k (a : G) : y.val 1 = y.val a := by
    have z : y.val (a⁻¹*a) = y.val a := congrFun (congrArg Subtype.val (hy a)) a
    rwa [inv_mul_cancel] at z
  have z : ∑ a, f a * y.val (1*a⁻¹) = 0 := congrFun (LinearMap.mem_ker.mp y.property) 1
  have p : (∑ a, f a) * y.val 1 = 0 := by
    rw [Finset.sum_mul]
    exact Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (f a * ·) (k _)) z
  exact n (Subtype.ext (funext fun a => (mul_eq_zero.mp p |>.resolve_left aug).symm.trans (k a)))

theorem prescribe [Finite K] [CharP K 2] (two : IsPGroup 2 G) (aug : ∑ a, f a ≠ 0)
    (y : G → K) : ∃ w : G → K, ∀ x, ∑ a, w a * f (a⁻¹*x) = y x := by
  obtain ⟨w,rfl⟩ := (span f two aug).2 y
  exact ⟨w,fun x => (mixture f w x).symm⟩

omit [Group G] [Group J] in
theorem product [Fintype J] (g : J → K) (v : K)
    (h : ∑ a, f a = v^4) (k : ∑ b, g b = v^4) :
    ∑ p : G × J, f p.1 * g p.2 = v^8 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,k,← Finset.sum_mul,h,← pow_add]

end Fibre

namespace Axis
variable {a b : ℕ}

/-- An explicit size condition on any common coefficient field.
Evaluation points may be fixed in advance to meet other grid restrictions. -/
structure Plan (z : R ↪ K) (r : R → J) (a b : ℕ) where
  pick : Ends a b ↪ R
  t : R
  free : ∀ i, pick i ≠ t
  u : Kˣ
  works : ∀ (G : Type) [Group G] [Finite G] (π : G →* J),
      Function.Surjective π → (∃ d : ℕ, Nat.card π.ker = 2^d) →
      ∀ s : R → G, (∀ i, π (s i) = r i) → Universal (matrix z pick u) (labels s) pick

theorem plan [Fintype R] [Fintype K] [Fintype J] [CharP K 2] (z : R ↪ K) (r : R → J)
    (free : a+b < Fintype.card R) (large : (a+b) * Fintype.card J + 1 < Fintype.card K) :
    Nonempty (Plan z r a b) := by
  obtain ⟨p⟩ : Nonempty (Option (Ends a b) ↪ R) :=
    Function.Embedding.nonempty_of_card_le (by simp [Ends]; omega)
  let pick : Ends a b ↪ R := ⟨fun i => p (some i), fun _ _ h => Option.some.inj (p.injective h)⟩
  have bound : (a+b) * Fintype.card J < Fintype.card Kˣ := by rw [Fintype.card_units]; omega
  obtain ⟨u,h⟩ := uniform z pick r bound
  refine ⟨⟨pick,p none,fun i hi => ?_,u,?_⟩⟩
  · cases p.injective hi
  intro G _ _ π sur two
  obtain ⟨d,eq⟩ := two
  exact h G π sur (IsPGroup.of_card eq)

theorem exists_plan [Fintype R] [Fintype J] (r : R → J)
    (free : a+b < Fintype.card R) :
    ∃ (j : ℕ) (_ : NeZero j) (z : R ↪ GaloisField 2 j), Nonempty (Plan z r a b) := by
  let j := (a+b)*Fintype.card J + 1 + Fintype.card R
  let : NeZero j := ⟨by unfold j; omega⟩
  let : Fintype (GaloisField 2 j) := Fintype.ofFinite _
  have h : j < Fintype.card (GaloisField 2 j) := by
    rw [Fintype.card_eq_nat_card,GaloisField.card 2 _ (NeZero.ne j)]
    exact Nat.lt_two_pow_self
  obtain ⟨z⟩ : Nonempty (R ↪ GaloisField 2 j) :=
    Function.Embedding.nonempty_of_card_le (by unfold j at h ⊢; omega)
  exact ⟨j,inferInstance,z,plan z r free (by unfold j at h ⊢; omega)⟩

end Axis
end FTQC.Suspension
