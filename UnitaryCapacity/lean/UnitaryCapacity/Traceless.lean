module

public import UnitaryCapacity.Spectral

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A traceless Hermitian Hilbert--Schmidt frame in every dimension.
The real and imaginary Hermitian parts account for the dimension.
All norm choices used to construct the basis are local to that proof. -/
namespace UnitaryCapacity.Traceless
open Operators Spectral
open scoped ComplexOrder

variable (A : Type*) [Fintype A] [DecidableEq A]

def space : Submodule ℝ (Matrix A A ℂ) where
  carrier := {X | X.IsHermitian ∧ X.trace=0}
  zero_mem' := ⟨Matrix.isHermitian_zero,by simp⟩
  add_mem' := by
    rintro X Y ⟨hx,tx⟩ ⟨hy,ty⟩
    exact ⟨hx.add hy,by simp [tx,ty]⟩
  smul_mem' := by
    rintro r X ⟨hx,tx⟩
    exact ⟨hx.smul (by simp [IsSelfAdjoint]),by simp [tx]⟩

def assemble : (space A × space A × ℂ) →ₗ[ℝ] Matrix A A ℂ where
  toFun v := v.1.val + Complex.I • v.2.1.val + v.2.2 • (1 : Matrix A A ℂ)
  map_add' X Y := by simp [smul_add,add_smul]; abel
  map_smul' r X := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,smul_add,RingHom.id_apply]
    rw [smul_comm Complex.I,smul_assoc]

variable {A}

theorem assemble_inj [Nonempty A] : Function.Injective (assemble A) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨U,V,c⟩ h
  change U.val + Complex.I • V.val + c • (1 : Matrix A A ℂ) = 0 at h
  have hn : (Fintype.card A:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht := congrArg Matrix.trace h
  obtain ⟨hu,hU⟩ := U.property
  obtain ⟨hv,hV⟩ := V.property
  simp only [trace_add,trace_smul,trace_one,hU,hV,trace_zero,smul_eq_mul,
    mul_zero,zero_add,mul_eq_zero,hn,or_false] at ht
  subst c
  rw [zero_smul,add_zero] at h
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_add,hu.eq,conjTranspose_smul,hv.eq,Complex.star_def,Complex.conj_I,
    neg_smul,conjTranspose_zero] at h'
  have hu' : U.val=0 := by
    have hh : (2:ℂ) • U.val=0 := by
      rw [two_smul]
      calc
        _ = (U.val+Complex.I • V.val)+(U.val+-(Complex.I • V.val)) := by abel
        _ = _ := by rw [h,h',add_zero]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  rw [hu',zero_add] at h
  have hv' : V.val=0 := (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  exact Prod.ext (Subtype.ext hu') (Prod.ext (Subtype.ext hv') rfl)

theorem assemble_surj [Nonempty A] : Function.Surjective (assemble A) := by
  intro X
  let c := X.trace / (Fintype.card A:ℂ)
  let Z := X - c • (1 : Matrix A A ℂ)
  have hn : (Fintype.card A:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hZ : Z.trace=0 := by simp [Z,c,hn]
  have hz : (Zᴴ).trace=0 := by rw [trace_conjTranspose,hZ,star_zero]
  have hU : (2:ℂ)⁻¹ • (Z+Zᴴ) ∈ space A := by
    constructor
    · rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,
        add_comm Z]
      simp
    · simp [hZ,hz]
  have hV : (-Complex.I/2) • (Z-Zᴴ) ∈ space A := by
    constructor
    · rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
        ← neg_sub Z Zᴴ,smul_neg,← neg_smul]
      simp [neg_div]
    · simp [hZ,hz]
  refine ⟨(⟨_,hU⟩,⟨_,hV⟩,c),?_⟩
  change (2:ℂ)⁻¹ • (Z+Zᴴ) + Complex.I • ((-Complex.I/2) • (Z-Zᴴ)) + c • (1 : Matrix A A ℂ) = X
  rw [smul_smul,show Complex.I*(-Complex.I/2)=(2:ℂ)⁻¹ by
        rw [← mul_div_assoc,mul_neg,Complex.I_mul_I]; ring,
    ← smul_add,show Z+Zᴴ+(Z-Zᴴ)=Z+Z by abel,
    ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)]
  exact sub_add_cancel X _

theorem dim [Nonempty A] :
    Module.finrank ℝ (space A) + 1 = Fintype.card A ^ 2 := by
  have h := (LinearEquiv.ofBijective (assemble A) ⟨assemble_inj,assemble_surj⟩).finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_matrix,
    Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self] at h
  rw [sq]
  omega

theorem basis_exists (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] :
    ∃ F : Fin (Fintype.card A ^ 2 - 1) → Matrix A A ℂ,
      (∀ i, (F i).IsHermitian) ∧ (∀ i, (F i).trace=0) ∧
      ∀ i j, (F i*F j).trace = if i=j then 1 else 0 := by
  let core : InnerProductSpace.Core ℝ (space A) := {
    inner := fun X Y => (X.val * Y.val).trace.re
    conj_inner_symm := fun x y => by rw [Matrix.trace_mul_comm]; rfl
    re_inner_nonneg := fun x => by
      have h := hsSq_nonneg x.val
      rw [hsSq,x.property.1.eq] at h
      exact h
    add_left := fun x y z => by simp [Matrix.add_mul]
    smul_left := fun r x y => by simp
    definite := fun x h => by
      apply Subtype.ext
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [x.property.1.eq,← trace_real x.property.1 x.property.1]
      exact_mod_cast h
  }
  let : NormedAddCommGroup (space A) := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (space A) := InnerProductSpace.ofCore core.toCore
  have eq : Module.finrank ℝ (space A) = Fintype.card A ^ 2 - 1 := by
    have := dim (A := A)
    omega
  let b := (stdOrthonormalBasis ℝ (space A)).reindex (finCongr eq)
  refine ⟨fun i => (b i).val,fun i => (b i).property.1,fun i => (b i).property.2,?_⟩
  intro i j
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  change ((b i).val * (b j).val).trace.re = if i=j then 1 else 0 at h
  rw [← trace_real (b i).property.1 (b j).property.1,h]
  split <;> simp

end UnitaryCapacity.Traceless

