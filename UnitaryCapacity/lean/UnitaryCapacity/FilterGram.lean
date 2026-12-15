module

public import UnitaryCapacity.Hybrid
public import UnitaryCapacity.Frames

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Passing from tensor products of local weighted columns to the
quadratic form bounded by the comparison. -/
namespace UnitaryCapacity.FilterGram
open Operators Channel Context Expect
open scoped ComplexOrder

def column {A E I Y : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (K : E → Matrix A A ℂ) (r : E → ℝ) (R : I → Matrix A A ℂ)
    (V : Y → Matrix A A ℂ) (u : I × Y) :=
  weighted K r (R u.1) (V u.2)

variable {S : Type} [Fintype S] [DecidableEq S] {I Y A E : S → Type}
    [∀ s,Fintype (I s)] [∀ s,Fintype (Y s)] [∀ s,Fintype (A s)]
    [∀ s,Fintype (E s)] [∀ s,DecidableEq (E s)]

abbrev size (Y : S → Type) [∀ s,Fintype (Y s)] : ℝ := Fintype.card (Tuple Y)

def measure (V : Family Y A) (y : Tuple Y) :=
  (size Y:ℂ)⁻¹ • expansion V y

def block (G : Kernel I Y) : Matrix (Tuple I × Tuple Y) (Tuple I × Tuple Y) ℝ :=
  Matrix.of fun i j => ∏ s,G s (i.1 s,i.2 s) (j.1 s,j.2 s)

def allColumns (K : Family E A) (r : ∀ s,E s → ℝ) (R : Family I A)
    (V : Family Y A) (u : Tuple I × Tuple Y) :=
  tensor (fun s => column (K s) (r s) (R s) (V s) (u.1 s,u.2 s))

def sample (c : Tuple I → ℝ) (h : Tuple Y → ℝ) (u : Tuple I × Tuple Y) :=
  c u.1/size Y*h u.2

theorem reconstruct [∀ s,DecidableEq (I s)] {D R : Family I A}
    (hc : ∀ s,Fintype.card (I s)=Fintype.card (A s)^2)
    (hd : ∀ s i j,(D s i*R s j).trace=if i=j then 1 else 0)
    (hs : ∀ s i,(D s i).IsHermitian)
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.IsHermitian) :
    (∑ i,(coefficient D ρ i:ℂ) • expansion R i)=ρ := by
  have h (i) : (coefficient D ρ i:ℂ)=(expansion D i * ρ).trace :=
    trace_real (tensor_self (fun s => hs s (i s))) hp
  simp_rw [h]
  apply Frames.reconstruct
  · unfold Tuple
    rw [Fintype.card_pi,Fintype.card_pi,← Finset.prod_pow]
    exact Finset.prod_congr rfl fun s _ => hc s
  · intro i j
    rw [expansion,expansion,tensor_mul,tensor_trace]
    simp only [hd,Fintype.prod_boole,funext_iff]

theorem gram_le (K : Family E A) (r : ∀ s,E s → ℝ)
    {R : Family I A} {V : Family Y A} {G : Kernel I Y}
    (hR : ∀ s i,(R s i).IsHermitian) (hV : ∀ s y,(V s y).PosDef)
    (hg : ∀ s,hsGram (column (K s) (r s) (R s) (V s)) ≤ G s) :
    hsGram (allColumns K r R V) ≤ block G := by
  let B : Kernel I Y := fun s => hsGram (column (K s) (r s) (R s) (V s))
  have he : hsGram (allColumns K r R V)=block B := by
    ext i j
    exact tensor_hs (fun s => weighted_self (K s) (r s) (hR s (i.1 s)) (hV s (i.2 s)).1)
      (fun s => weighted_self (K s) (r s) (hR s (j.1 s)) (hV s (j.2 s)).1)
  rw [he]
  let coord (s : S) (i : Tuple I × Tuple Y) := (i.1 s,i.2 s)
  exact Packing.prod_mono univ (fun s => (B s).submatrix (coord s) (coord s))
    (fun s => (G s).submatrix (coord s) (coord s))
    (fun s => (hsGram_psd _).submatrix _) (fun s => Packing.pull_mono (hg s) _)

theorem synthesize (K : Family E A) (r : ∀ s,E s → ℝ)
    (R : Family I A) (V : Family Y A) (c : Tuple I → ℝ) (h : Tuple Y → ℝ) :
    weighted (prodK K) (prodR r) (∑ i,(c i:ℂ) • expansion R i) (avg (measure V) h)=
      ∑ u,(sample c h u:ℂ) • allColumns K r R V u := by
  have ha : avg (measure V) h=∑ y,((h y:ℂ)*(size Y:ℂ)⁻¹) • expansion V y := by
    simp [avg,measure,smul_smul]
  rw [ha,weighted_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weighted_sum_right,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [expansion,expansion,weighted_tensor,smul_smul]
  simp only [allColumns,column,sample]
  congr 1
  push_cast
  ring

theorem block_form (G : Kernel I Y) (a : Test I Y) (c : Tuple I → ℝ) :
    Packing.form (block G) (sample c (amplitude c a))=globalCost c G a/(size Y)^2 := by
  simp only [Packing.form,block,of_apply,sample,Fintype.sum_prod_type_right,globalCost,
    bilinear,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem physical [∀ s,Nonempty (Y s)] (K : Family E A) (r : ∀ s,E s → ℝ)
    {R : Family I A} {V : Family Y A} {G : Kernel I Y}
    (hR : ∀ s i,(R s i).IsHermitian) (hV : ∀ s y,(V s y).PosDef)
    (hg : ∀ s,hsGram (column (K s) (r s) (R s) (V s)) ≤ G s)
    {c : Tuple I → ℝ} {a : Test I Y} (ha : globalCost c G a ≤ (size Y)^2) :
    hsSq (weighted (prodK K) (prodR r) (∑ i,(c i:ℂ) • expansion R i)
      (avg (measure V) (amplitude c a))) ≤ 1 := by
  have h := Packing.form_le (gram_le K r hR hV hg) (sample c (amplitude c a))
  rw [block_form,Packing.form_eq,hsGram_form] at h
  rw [synthesize]
  apply h.trans
  exact (div_le_one (pow_pos (by unfold size; positivity) _)).mpr ha

end UnitaryCapacity.FilterGram

