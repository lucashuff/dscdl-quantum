module

public import UnitaryCapacity.Context

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The cost becomes a local cost times a fixed multiplicity when
one coordinate is made free. The multiplicity comes from carrying
a redundant outcome in the context and cancels on comparison. -/
namespace UnitaryCapacity.Insertion
open Context Local Operators
open scoped ComplexOrder

variable {S : Type} [Fintype S] [DecidableEq S] {I Y : S → Type}
  [∀ s,Fintype (I s)] [∀ s,DecidableEq (I s)] [∀ s,Fintype (Y s)]

def exchange (Y : S → Type) (t : S) : Tuple Y × Y t ≃ Tuple Y × Y t where
  toFun p := (Function.update p.1 t p.2,p.1 t)
  invFun p := (Function.update p.1 t p.2,p.1 t)
  left_inv p := by simp
  right_inv p := by simp

theorem count (t : S) (f : Tuple Y → Tuple Y → ℝ) :
    (∑ y,∑ z,∑ v,∑ w,f (Function.update y t v) (Function.update z t w)) =
      (Fintype.card (Y t):ℝ)^2 * ∑ y,∑ z,f y z := by
  let g (u v : Tuple Y × Y t) := f u.1 v.1
  have h : (∑ u,∑ v,g (exchange Y t u) (exchange Y t v)) = ∑ u,∑ v,g u v := by
    simp_rw [Equiv.sum_comp (exchange Y t)]
    exact Equiv.sum_comp (exchange Y t) (fun u => ∑ v,g u v)
  simp only [Fintype.sum_prod_type,g,exchange,Equiv.coe_fn_mk] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at h
  rw [pow_two,mul_assoc,← h]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem cost_eq (c : Tuple I → ℝ) {G H : Kernel I Y} {a b : Test I Y} {t : S}
    (hg : ∀ s,s ≠ t → H s=G s) (ha : ∀ s,s ≠ t → b s=a s) :
    cost (reduce c G t) (H t) (test (marginal c a t) (b t)) (test (marginal c a t) (b t)) =
      (Fintype.card (Y t):ℝ)^2 * globalCost c H b := by
  unfold cost globalCost
  simp only [Context.integrate_eq hg,test,mean_eq ha,amplitude]
  exact count t (fun y z => bilinear c H y z*(amplitude c b y*amplitude c b z))

variable [∀ s,DecidableEq (Y s)]

omit [(s : S) → Fintype (I s)] [(s : S) → DecidableEq (I s)] in
theorem last_entry (q : Test I Y) (y z : Tuple Y) (r l : Tuple I) :
    (∏ s, terminal (q s) (r s,y s) (l s,z s)) =
    if y=z then (Fintype.card (Tuple Y):ℝ)*(∏ s,q s (y s) (r s))*
      (∏ s,q s (y s) (l s)) else 0 := by
  by_cases h : y=z
  · subst z
    simp [terminal,Tuple,Finset.prod_mul_distrib,Fintype.card_pi]
  have hh : ∃ s,y s ≠ z s := not_forall.mp (mt funext h)
  obtain ⟨s,hs⟩ := hh
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (mem_univ s) (by simp [terminal,hs])

omit [(s : S) → DecidableEq (I s)] in
theorem last_form (c : Tuple I → ℝ) (q : Test I Y) (y z : Tuple Y) :
    bilinear c (fun s => terminal (q s)) y z =
    if y=z then (Fintype.card (Tuple Y):ℝ)*mass c q y^2 else 0 := by
  simp only [bilinear,last_entry q]
  by_cases h : y=z
  · simp only [h,ite_true,mass,pow_two,Finset.sum_mul,Finset.mul_sum]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  simp [h]

omit [(s : S) → DecidableEq (I s)] in
theorem endpoint (c : Tuple I → ℝ) (q : Test I Y)
    (hp : ∀ y,0 < mass c q y) (hn : ∑ y,mass c q y = Fintype.card (Tuple Y)) :
    globalCost c (fun s => terminal (q s)) q = (Fintype.card (Tuple Y):ℝ)^2 := by
  simp only [globalCost,last_form,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,amplitude,← mul_inv,Real.mul_self_sqrt (hp _).le]
  rw [pow_two]
  refine Eq.trans ?_ (congrArg ((Fintype.card (Tuple Y):ℝ) * ·) hn)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by field_simp [(hp y).ne']

end UnitaryCapacity.Insertion

