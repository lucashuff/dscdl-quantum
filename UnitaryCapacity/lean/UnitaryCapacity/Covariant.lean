module

public import UnitaryCapacity.Transport

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A uniqueness argument for covariant channels. It uses only
coordinate phase changes and transpositions to identify the center. -/
namespace UnitaryCapacity.Covariant
open Operators Channel Exchange Stationary Optimization Transport Distance
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

theorem value {K : E → Matrix A A ℂ} {U V : Matrix A A ℂ}
    (hv : Vᴴ*V=1) (hv' : V*Vᴴ=1)
    (h : ∀ X,recv K (U*X*Uᴴ)=V*recv K X*Vᴴ)
    {ρ : Matrix A A ℂ} (hp : ρ.PosSemidef) :
    coherent K (U*ρ*Uᴴ)=coherent K ρ := by
  let L := fun e => K e * U
  have hb (X : Matrix A A ℂ) : recv L X=recv K (U*X*Uᴴ) := by
    simp only [recv,L,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have he : env L ρ=env K (U*ρ*Uᴴ) := by
    ext i j
    simp only [env,joint,Matrix.of_apply,L,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hl : recv (rotate V L)=recv K := by
    funext X
    rw [recv_rotate,hb,h,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
      Matrix.mul_assoc,hv,Matrix.mul_one]
  have hh := aligned hv hv' hl hp
  rw [coherent,hb,he] at hh
  exact hh

theorem fixed {K : E → Matrix A A ℂ} {U V : Matrix A A ℂ}
    (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) (hv' : V*Vᴴ=1)
    (h : ∀ X,recv K (U*X*Uᴴ)=V*recv K X*Vᴴ)
    {θ : Matrix A A ℂ} (hp : θ.PosSemidef) (ht : θ.trace=1)
    (hm : ∀ X : Matrix A A ℂ,X.PosSemidef → X.trace=1 →
      coherent K X=coherent K θ → X=θ) : U*θ*Uᴴ=θ := by
  refine hm _ (hp.mul_mul_conjTranspose_same U) ?_ (value hv hv' h hp)
  rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul,ht]

theorem invariant [Nonempty A] {θ : Matrix A A ℂ} (ht : θ.trace=1)
    (h : ∀ U : Matrix A A ℂ,Uᴴ*U=1 → U*Uᴴ=1 → U*θ*Uᴴ=θ) :
    θ=uniform A := by
  have he (e : A ≃ A) : θ.submatrix e e=θ := by
    let i := Equiv.refl A
    let U := (1 : Matrix A A ℂ).submatrix e i
    have hl : Uᴴ*U=1 := by
      unfold U
      rw [conjTranspose_submatrix,conjTranspose_one,submatrix_mul_equiv,
        Matrix.one_mul,submatrix_one_equiv]
    have hr : U*Uᴴ=1 := by
      unfold U
      rw [conjTranspose_submatrix,conjTranspose_one,submatrix_mul_equiv,
        Matrix.one_mul,submatrix_one_equiv]
    have hh : U*θ*Uᴴ=θ.submatrix e e := by
      have hi : θ.submatrix i i=θ := rfl
      calc
        _ = U*(θ.submatrix i i)*Uᴴ := by rw [hi]
        _ = _ := by
          unfold U
          rw [conjTranspose_submatrix,conjTranspose_one,submatrix_mul_equiv,
            submatrix_mul_equiv,Matrix.one_mul,Matrix.mul_one]
    exact hh.symm.trans (h _ hl hr)
  have hd (i j : A) : θ j j=θ i i := by
    have hh := congrArg (fun M : Matrix A A ℂ => M i i) (he (Equiv.swap i j))
    simpa using hh
  have hv (i : A) : θ i i=(Fintype.card A:ℂ)⁻¹ := by
    have hh : (Fintype.card A:ℂ)*θ i i=1 := by
      calc
        _ = ∑ _ : A,θ i i := by simp
        _ = θ.trace := Finset.sum_congr rfl fun j _ => (hd i j).symm
        _ = 1 := ht
    exact eq_inv_of_mul_eq_one_right hh
  ext i j
  by_cases hij : i=j
  · subst j
    simp [uniform,hv]
  let s := fun k : A => if i=k then (-1:ℂ) else 1
  let D := Matrix.diagonal s
  have hd₁ : Dᴴ=D := by
    ext a b
    by_cases hab : a=b
    · subst b;simp [D,s,apply_ite star]
    simp [D,hab,Ne.symm hab]
  have hd₂ : D*D=1 := by
    have h1 (k) : s k*s k=1 := by unfold s;split <;> simp
    simp [D,diagonal_mul_diagonal,h1]
  have hh := h D (by rw [hd₁,hd₂]) (by rw [hd₁,hd₂])
  rw [hd₁] at hh
  have hs : - θ i j=θ i j := by
    simpa [D,Matrix.mul_diagonal,Matrix.diagonal_mul,s,hij] using
      congrArg (fun M : Matrix A A ℂ => M i j) hh
  have hz : θ i j=0 := by
    have h₂ : (2 : ℂ)*θ i j=0 := by rw [two_mul,← neg_eq_iff_add_eq_zero];exact hs
    exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)
  simp [hz,uniform,hij]

theorem optimizer [Nonempty A] {K : E → Matrix A A ℂ}
    (hc : ∀ U : Matrix A A ℂ,Uᴴ*U=1 → U*Uᴴ=1 →
      ∃ V : Matrix A A ℂ,Vᴴ*V=1 ∧ V*Vᴴ=1 ∧
        ∀ X,recv K (U*X*Uᴴ)=V*recv K X*Vᴴ)
    (h : ∃! θ : Matrix A A ℂ,θ.PosSemidef ∧ θ.trace=1 ∧ coherent K θ=Q₁ K) :
    coherent K (uniform A)=Q₁ K := by
  obtain ⟨θ,⟨hp,ht,hv⟩,hm⟩ := h
  suffices θ=uniform A by rwa [← this]
  apply invariant ht
  intro U hu hu'
  obtain ⟨V,hV,hV',hh⟩ := hc U hu hu'
  exact fixed hu hV hV' hh hp ht fun X hx hx' he => hm X ⟨hx,hx',he.trans hv⟩

end UnitaryCapacity.Covariant

