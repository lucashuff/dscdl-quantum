module

public import Variance.Blocks
public import Variance.Decoding
public import Variance.Restriction
public import Variance.OneShot

@[expose] public section

noncomputable section
namespace Variance.Coding
open Matrix Entropy RandomCode
open scoped ComplexOrder
variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]
  {P : Op B} {F : Op A} {K : I → Matrix B A ℂ}
  {a : A → ℝ} {c : I → ℝ} {g : J → I} {α β γ z t r ε : ℝ} {n d : ℕ}

lemma align_loss {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : u ≤ 2*x^2*v) (hz : v ≤ z) (he : 2*x*y*z ≤ α^2) :
    x*y*u ≤ (x*α)^2 := by
  calc
    _ ≤ x*y*(2*x^2*z) := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left hz (by positivity))) (by positivity)
    _ = x^2*(2*x*y*z) := by ring
    _ ≤ x^2*α^2 := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

lemma aligned (D : Type*) [Fintype D] [DecidableEq D] (W : J → Matrix B A ℂ)
    (c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hf : (Entropy.diag c - reduced W).PosSemidef)
    (htr : 1-β-γ ≤ tr (reduced W))
    (hz : tr ((flat W * (flat W)ᴴ)*(flat W * (flat W)ᴴ)) ≤ z)
    (hα : 0 ≤ α) (hbound : 2*Fintype.card D*Fintype.card J*z ≤ α^2) :
    ∃ (s : D × A → Bool) (V : Matrix B (D × J) ℂ),
      (1-V*Vᴴ).PosSemidef ∧
      (Fintype.card D:ℝ)*(1-(β+γ+α)) ≤
        tr (Entropy.diag (fun ie : D × J => Real.sqrt (c ie.2)) * (Vᴴ * mix W s)) := by
  obtain ⟨s,hs⟩ := choose_signs D W
  obtain ⟨V,hv,hg,hg2⟩ := Polar.factor (mix W s)
  obtain ⟨ha,ha2⟩ := Blocks.repeat_sqrt D c hc
  have hh := Blocks.repeat_psd D hf
  rw [Blocks.repeat_sub] at hh
  have he := align_loss (Nat.cast_nonneg (α := ℝ) (Fintype.card D))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hs hz hbound
  have h' := Polar.alignment ha hg ha2 hg2 hh
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card D)) hα)
    (by rw [Fintype.card_prod,Nat.cast_mul]; exact he)
  rw [Blocks.repeat_tr] at h'
  refine ⟨s,V,hv,?_⟩
  linarith only [h',mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg (α := ℝ) (Fintype.card D))]

/-- A single finite input ensemble and pair of spectral cuts suffice.
The decoder and encoder are constructed with no classical side channel. -/
theorem finite_code [Nonempty A] (hd : 1 ≤ d) (hr : r*n*Real.log 2 ≤ Real.log d)
    (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hF : Fᴴ * F = Entropy.diag a) (ha : ∑ x, a x = 1)
    (hC : reduced (fun i => K i * F) = Entropy.diag c)
    (hc : ∀ i, 0 ≤ c i) (hcs : ∑ i, c i = 1)
    (hp : Pᴴ = P) (h2 : P*P = P)
    (hg : Function.Injective g) (hγ : 1-γ ≤ ∑ j, c (g j))
    (hB : let T := flat (fun i => K i * F)
          let R := P*(T*Tᴴ)*P
          1-β ≤ tr R ∧ tr (R*R) ≤ z)
    (hα : 0 ≤ α) (hbound : 2*((2*d:ℕ):ℝ)*Fintype.card J*z ≤ α^2)
    (ht : 0 < t) (ht' : t ≤ 1) (he : 4*t ≤ ε) (hη : 4*(β+γ+α) ≤ t^2) :
    Converse.sends K n r ε := by
  let W := fun j => P * (K (g j) * F)
  have hr' := Restriction.retain hC hcs hp h2 hg hB.1 hγ
  have hz := (Restriction.collision_le (fun i => K i*F) hg hp).trans hB.2
  obtain ⟨s,V,hv,hL⟩ := aligned (Fin (2*d)) W _ (fun j => hc (g j)) hr'.1 hr'.2
    hz hα (by rw [Fintype.card_fin]; exact hbound)
  have hd' : ∑ j, Real.sqrt (c (g j)) ^ 2 ≤ 1 := by
    simp only [Real.sq_sqrt (hc _)]
    exact (Overlap.subset_sum hg c hc).trans hcs.le
  refine OneShot.amplify hd (Fintype.card_fin (2*d)) hr hK
    (Decoding.unit_columns hF ha s) (Decoding.admissible hp h2 hv) hg hd' ?_ ht ht' he hη
  rw [Decoding.total]
  exact hL

end Variance.Coding
end
