module

public import UnitaryCapacity.Binary
public import UnitaryCapacity.Local

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Contractions leaving a single site free. The outside matrix
continues to be positive after summing correlated input coefficients. -/
namespace UnitaryCapacity.Context
open Local Operators
open scoped ComplexOrder

variable {S : Type} [Fintype S] [DecidableEq S] {I Y : S → Type}
  [∀ s,Fintype (I s)] [∀ s,DecidableEq (I s)]

abbrev Tuple (I : S → Type) := ∀ s,I s
abbrev Test (I Y : S → Type) := ∀ s,Y s → I s → ℝ
abbrev Kernel (I Y : S → Type) := ∀ s,Matrix (I s × Y s) (I s × Y s) ℝ

def mass (c : Tuple I → ℝ) (a : Test I Y) (y : Tuple Y) :=
  ∑ r,c r * ∏ s,a s (y s) (r s)

def amplitude (c : Tuple I → ℝ) (a : Test I Y) (y : Tuple Y) :=
  (Real.sqrt (mass c a y))⁻¹

def bilinear (c : Tuple I → ℝ) (G : Kernel I Y) (y z : Tuple Y) :=
  ∑ r,∑ l,c r*c l * ∏ s,G s (r s,y s) (l s,z s)

def globalCost [∀ s,Fintype (Y s)] (c : Tuple I → ℝ) (G : Kernel I Y) (a : Test I Y) :=
  ∑ y,∑ z,bilinear c G y z*(amplitude c a y*amplitude c a z)

theorem extractSite {f g : S → ℝ} (t : S) (h : ∀ s,s ≠ t → f s=g s) :
    (∏ s,f s) = (∏ s ∈ univ.erase t,g s)*f t := by
  rw [← Finset.prod_erase_mul _ _ (mem_univ t)]
  exact congrArg (· * f t) (Finset.prod_congr rfl fun _ hs => h _ (mem_erase.mp hs).1)

def marginal (c : Tuple I → ℝ) (a : Test I Y) (t : S) (y : Tuple Y) (i : I t) :=
  ∑ r,if r t=i then c r * ∏ s ∈ univ.erase t,a s (y s) (r s) else 0

theorem marginal_form (c : Tuple I → ℝ) (a : Test I Y) (t : S) (y : Tuple Y)
    (w : I t → ℝ) :
    (∑ i,marginal c a t y i*w i)=
    ∑ r,c r * ∏ s,Function.update (fun s => a s (y s)) t w s (r s) := by
  simp only [marginal,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [extractSite (g := fun s => a s (y s) (r s)) t
    (fun s hs => by rw [Function.update_of_ne hs])]
  simp [ite_mul,mul_assoc]

def outside (G : Kernel I Y) (t : S) :
    Matrix (Tuple Y × Tuple I) (Tuple Y × Tuple I) ℝ :=
  Matrix.of fun u v => ∏ s ∈ univ.erase t,G s (u.2 s,u.1 s) (v.2 s,v.1 s)

def reduce (c : Tuple I → ℝ) (G : Kernel I Y) (t : S) :
    Matrix (Tuple Y × I t) (Tuple Y × I t) ℝ :=
  Matrix.of fun u v => integrate (outside G t) u.1 v.1 fun r l =>
    (if r t=u.2 then c r else 0)*(if l t=v.2 then c l else 0)

theorem reduce_psd [∀ s,Fintype (Y s)] (c : Tuple I → ℝ) {G : Kernel I Y}
    (hg : ∀ s,(G s).PosSemidef) (t : S) : (reduce c G t).PosSemidef := by
  have h : (outside G t).PosSemidef :=
    Binary.psd_prod _ _ (fun s _ => (hg s).submatrix (fun u : Tuple Y × Tuple I => (u.2 s,u.1 s)))
  exact transport_psd h (fun _ i r => if r t=i then c r else 0)

theorem swap_four {U W : Type} [Fintype U] [Fintype W] (f : U → U → W → W → ℝ) :
    (∑ i,∑ j,∑ r,∑ l,f i j r l) = ∑ r,∑ l,∑ i,∑ j,f i j r l := by
  have h : (∑ u : U × U,∑ w : W × W,f u.1 u.2 w.1 w.2) =
      ∑ w : W × W,∑ u : U × U,f u.1 u.2 w.1 w.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem reduce_form (c : Tuple I → ℝ) (G : Kernel I Y) (t : S) (y z : Tuple Y)
    (Z : I t → I t → ℝ) :
    integrate (reduce c G t) y z Z =
    ∑ r,∑ l,c r*c l * ∏ s,Function.update (fun s => slice (G s) (y s) (z s)) t Z s
      (r s) (l s) := by
  simp only [reduce,integrate,Matrix.of_apply,Finset.sum_mul]
  rw [swap_four]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
  rw [extractSite (g := fun s => slice (G s) (y s) (z s) (r s) (l s)) t
    (fun s hs => by rw [Function.update_of_ne hs])]
  simp [ite_mul,mul_ite,outside,slice,mul_assoc,mul_comm,mul_left_comm]

theorem mean_eq {a b : Test I Y} {t : S} (ha : ∀ s,s ≠ t → b s=a s)
    (c : Tuple I → ℝ) (y : Tuple Y) (w : Y t) :
    mean (marginal c a t) (b t) y w = mass c b (Function.update y t w) := by
  rw [mean,marginal_form,mass]
  have he : Function.update (fun s => a s (y s)) t (b t w)=
      fun s => b s (Function.update y t w s) := by
    funext s
    by_cases h : s=t
    · subst s; simp
    rw [Function.update_of_ne h,Function.update_of_ne h,ha s h]
  rw [he]

theorem integrate_eq {G H : Kernel I Y} {t : S} (hg : ∀ s,s ≠ t → H s=G s)
    (c : Tuple I → ℝ) (y z : Tuple Y) (v w : Y t) :
    integrate (reduce c G t) y z (slice (H t) v w) =
    bilinear c H (Function.update y t v) (Function.update z t w) := by
  rw [reduce_form,bilinear]
  have he : Function.update (fun s => slice (G s) (y s) (z s)) t (slice (H t) v w)=
      fun s => slice (H s) (Function.update y t v s) (Function.update z t w s) := by
    funext s
    by_cases h : s=t
    · subst s; simp
    rw [Function.update_of_ne h,Function.update_of_ne h,Function.update_of_ne h,hg s h]
  rw [he]
  rfl

end UnitaryCapacity.Context

