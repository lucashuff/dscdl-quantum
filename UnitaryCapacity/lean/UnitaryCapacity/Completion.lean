module

public import UnitaryCapacity.Coding

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Trace nonincreasing success branches extend to ordinary channels.
The additional Kraus operators send the missing trace to a fixed basis
state. All omitted fidelity terms are nonnegative. -/
namespace UnitaryCapacity.Completion
open Operators Spectral Channel Coding
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B M E F G : Type*} [Fintype A] [Fintype B] [Fintype M]
    [Fintype E] [Fintype F] [Fintype G]

theorem fill [DecidableEq A] [DecidableEq B] [Nonempty B]
    {C : F → Matrix B A ℂ} (hc : ∑ i, (C i)ᴴ*C i ≤ 1) :
    ∃ L : F ⊕ A → Matrix B A ℂ, (∀ i,L (.inl i)=C i) ∧ ∑ i,(L i)ᴴ*L i=1 := by
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hc)
  obtain ⟨b⟩ := ‹Nonempty B›
  let D (a : A) := (Matrix.single b a (1:ℂ)) * W
  have h : ∑ a,(D a)ᴴ*D a=Wᴴ*W := by
    let V (a : A) : Matrix B A ℂ := Matrix.single b a 1
    have he : (∑ a,(V a)ᴴ*V a) = 1 := by
      simp only [V,conjTranspose_single,star_one,single_mul_single_same,one_mul,sum_single_one]
    calc
      _ = Wᴴ*(∑ a,(V a)ᴴ*V a)*W := by
        rw [Matrix.mul_sum,Matrix.sum_mul]
        simp only [D,V,conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [he,Matrix.mul_one]
  refine ⟨Sum.elim C D,fun _ => rfl,?_⟩
  rw [Fintype.sum_sum_type]
  change (∑ i,(C i)ᴴ*C i)+(∑ a,(D a)ᴴ*D a)=1
  rw [h,← show 1-∑ i,(C i)ᴴ*C i=Wᴴ*W from hW,add_sub_cancel]

theorem retain (K : E → Matrix B A ℂ) (C : F → Matrix A M ℂ)
    (D : G → Matrix M B ℂ) (f : F) {I J : Type*} [Fintype I] [Fintype J]
    {i : I → E} {j : J → G} (hi : Function.Injective i) (hj : Function.Injective j) :
    (∑ u : I, ∑ v : J, Complex.normSq (D (j v)*K (i u)*C f).trace) /
      (Fintype.card M:ℝ)^2 ≤ fidelity K C D := by
  classical
  let w a b c := Complex.normSq (D c*K b*C a).trace
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, w a b c)
    (fun a _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _) (mem_univ f))
  refine le_trans (b := ∑ u, ∑ c, w f (i u) c) (Finset.sum_le_sum fun u _ => ?_) ?_
  · change (∑ v,w f (i u) (j v)) ≤ _
    rw [← Finset.sum_image (f := w f (i u)) (s := univ) hj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Complex.normSq_nonneg _
  · rw [← Finset.sum_image (f := fun b => ∑ c,w f b c) (s := univ) hi.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem branches [DecidableEq A] [DecidableEq B] [DecidableEq M]
    [Nonempty M] [Nonempty A]
    {K : E → Matrix B A ℂ} {C : Matrix A M ℂ} {D : G → Matrix M B ℂ}
    (hc : Cᴴ*C ≤ 1) (hd : ∑ j,(D j)ᴴ*D j ≤ 1)
    {I : Type*} [Fintype I] {i : I → E} (hi : Function.Injective i) :
    ∃ (C' : Unit ⊕ M → Matrix A M ℂ) (D' : G ⊕ B → Matrix M B ℂ),
      (∑ u,(C' u)ᴴ*C' u=1) ∧ (∑ v,(D' v)ᴴ*D' v=1) ∧
      (∑ u : I, ∑ j, Complex.normSq (D j*K (i u)*C).trace) /
        (Fintype.card M:ℝ)^2 ≤ fidelity K C' D' := by
  obtain ⟨C',hc',ht⟩ := fill (C := fun _ : Unit => C) (by simpa using hc)
  obtain ⟨D',hd',ht'⟩ := fill hd
  refine ⟨C',D',ht,ht',?_⟩
  simpa only [hc',hd'] using retain K C' D' (.inl ()) hi
    (show Function.Injective (Sum.inl : G → G ⊕ B) from Sum.inl_injective)

end UnitaryCapacity.Completion

