module
public import FTQCParallel.Precision
public import FTQCParallel.Lookup

@[expose] public section
noncomputable section
namespace FTQC.Lowering
open Flagship.Converse Flagship.Converse.Online Flagship.Converse.Precision
open scoped Classical BigOperators
variable {L m n s h w d e : ℕ}

variable {X Y V : Type}

/-- Graph coordinates include the original output and *all* spectators. -/
def xorMap [Add Y] (r : Bits L ≃ X × Y × V) (f : X → Y) (x : Bits L) :=
  r.symm ((r x).1, (r x).2.1 + f (r x).1, (r x).2.2)

def ZeroSlice [Zero Y] [Zero V] (r : Bits L ≃ X × Y × V) (S : Finset (Fin L)) : Prop :=
  ∀ x, (∀ i ∉ S, x i = 0) ↔ (r x).2 = (0,0)

theorem xorMap_eq [Add Y] (r : Bits L ≃ X × Y × V) (f : X → Y) (x : Bits L) :
    r (xorMap r f x) = ((r x).1, (r x).2.1 + f (r x).1, (r x).2.2) :=
  r.apply_symm_apply _

variable {I J K : Type}

/-- A numbering includes arbitrary borrowed registers and idle wires. -/
def registers (p : I ⊕ J ⊕ K ≃ Fin L) : Bits L ≃ Word I × Word J × Word K :=
  (p.symm.arrowCongr (Equiv.refl Bit)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _)))

def inputSet [Fintype I] (p : I ⊕ J ⊕ K ≃ Fin L) :=
  Finset.univ.image (fun i => p (.inl i))

theorem registers_zero [Fintype I] (p : I ⊕ J ⊕ K ≃ Fin L) :
    ZeroSlice (registers p) (inputSet p) := by
  intro x
  change _ ↔ ((fun j : J => x (p (.inr (.inl j)))),
    fun k : K => x (p (.inr (.inr k)))) = (0,0)
  simp only [Prod.mk.injEq,funext_iff,Pi.zero_apply]
  constructor
  · intro q
    exact ⟨fun j => q _ (by simp [inputSet]), fun k => q _ (by simp [inputSet])⟩
  rintro ⟨a,b⟩ i hi
  obtain ⟨j,rfl⟩ := p.surjective i
  rcases j with j | j | j
  · exact False.elim (hi (Finset.mem_image.mpr ⟨_,Finset.mem_univ j,rfl⟩))
  · exact a j
  · exact b j

theorem xorMap_gateList [Add Y] (r : Bits L ≃ X × Y × V) (f : X → Y)
    (h : Cost d (xorMap r f)) :
    ∃ us : List (Request L), Good .cliffordT us ∧ us.length ≤ d ∧
      target us = wire (xorMap r f) := h

open Matrix in
theorem xGate (i : Fin L) : Cost 4 (put i (fun _ => 1)) := by
  let H : Request L := ⟨[.had i], by simp⟩
  let S : Request L := ⟨[.rot 2 i], by simp⟩
  have h : H.layer.logical .cliffordT := by
    intro j hj
    simp [H] at hj
    subst j; trivial
  have z : S.layer.logical .cliffordT := by
    intro j hj
    simp [S] at hj
    subst j; exact Or.inr ⟨rfl,rfl⟩
  refine ⟨[H,S,S,H],?_,le_rfl,?_⟩
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> assumption
  let v : Bits L := Pi.single i 1
  let X : Error (Fin L) := (v,0)
  let Z : Error (Fin L) := (0,v)
  have sq : rotK 2 i * rotK 2 i = pauli Z := by
    rw [rotK,diagonal_mul_diagonal]
    ext x y
    simp only [diagonal_apply,pauli,of_apply,Z,v,add_zero,pair_comm (Pi.single i 1),
      pair_single]
    by_cases he : x = y
    · subst x
      have hh : omegaPhase 2 * omegaPhase 2 = -1 := by
        rw [← pow_two,Grouped.lower 1,Grouped.minus_one]
      by_cases t : y i = 0 <;> simp [sgn,t,hh]
    · simp [he,Ne.symm he]
  have hz : hadK i * pauli Z = pauli X * hadK i := by
    change (rootHalf • (pauli X + pauli Z)) * _ = _ * (rootHalf • (pauli X + pauli Z))
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,add_comm,
      pauli_mul Z Z,pauli_mul X X]
    simp [Z,X,twiceWord]
  have hh : hadK i * hadK i = 1 := by
    simpa only [Grouped.had_adjoint] using had_iso i
  simp only [target,H,S,gatesOp,Gate.op,Matrix.one_mul]
  rw [Matrix.mul_assoc (hadK i) (rotK 2 i),sq,hz,Matrix.mul_assoc,hh,Matrix.mul_one]
  ext x y
  simp only [pauli,of_apply,wire,put,X,v,zero_pair,sgn_zero]
  have e : y = x + Pi.single i 1 ↔ x = y + Pi.single i 1 := by
    constructor <;> intro k <;> rw [k,add_twice]
  by_cases hy : y = x + Pi.single i 1
  · exact (if_pos hy).trans (if_pos (e.mp hy)).symm
  · exact (if_neg hy).trans (if_neg (mt e.mpr hy)).symm

end FTQC.Lowering
end
end
