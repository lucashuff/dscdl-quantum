module
public import FTQCParallel.Entropy.Count
public import FTQCParallel.Entropy.Cover
public import FTQCParallel.Outputs.Xor

@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC FTQC.Flagship.Converse FTQC.Flagship.Converse.Online FTQC.Outputs FTQC.Lowering
open Matrix Finset
open scoped Classical BigOperators ComplexOrder
variable {L d k p : ℕ} {ε : ℝ}

/-- Actual depth bound D, including the initial preparation layer. -/
def States (L D : ℕ) : Set (Bits L → ℂ) :=
  {x | ∃ us : List (Request L), Good .cliffordT us ∧ us.length ≤ D ∧
    (fun i => target us i 0) = x}

def Permutations (L d : ℕ) : Set ((Bits L × Bits L) → ℂ) :=
  {x | ∃ us : List (Request L), Good .cliffordT us ∧ us.length ≤ d ∧
    (∃ f : Equiv.Perm (Bits L), target us = wire f) ∧ choi (target us) = x}

theorem state_unit (us : List (Request L)) :
    energy (fun i => target us i 0) = 1 := by
  let U : Matrix.unitaryGroup (Bits L) ℂ :=
    ⟨target us,mul_eq_one_comm.mp (target_iso us),target_iso us⟩
  exact column_one U 0

theorem perm_unit (f : Bits L → Bits L) :
    energy (choi (wire f)) = 1 := by
  rw [choi_wire]
  exact graph_unit _ _

theorem state_uppers (hl : 1 ≤ L) (d : ℕ) (he : 0 < ε) :
    (sizes (States L d) ε).Nonempty ∧
    number (States L d) ε ≤ 2^(d*L*(7+3*Nat.log 2 L)) ∧
    (number (States L d) ε : ℝ) ≤ (1+2/ε)^(2*2^L) := by
  obtain ⟨s,h,e⟩ := enumerated hl d
  have a := sphere_upper (P:=States L d) he (by
    rintro _ ⟨us,_,_,rfl⟩
    exact state_unit us)
  rw [show Fintype.card (Bits L) = 2^L by simp [Bits,Word,Bit,ZMod.card]] at a
  refine ⟨a.1,le_trans ?_ h,a.2⟩
  refine exact_upper s (fun us i => target us i 0) he.le (fun us _ => state_unit us) ?_
  rintro _ ⟨us,hg,hd,rfl⟩
  exact ⟨us,(e us).mpr ⟨hg,hd⟩,rfl⟩

theorem perm_uppers (hl : 1 ≤ L) (d : ℕ) (he : 0 < ε) :
    (sizes (Permutations L d) ε).Nonempty ∧
    number (Permutations L d) ε ≤ 2^(d*L*(7+3*Nat.log 2 L)) ∧
    number (Permutations L d) ε ≤ Nat.factorial (2^L) := by
  obtain ⟨s,h,e⟩ := enumerated hl d
  have a := sphere_upper (P:=Permutations L d) he (by
    rintro _ ⟨us,_,_,⟨f,hf⟩,rfl⟩
    rw [hf]; exact perm_unit _)
  refine ⟨a.1,?_,?_⟩
  · let s' := s.filter fun us => ∃ f : Equiv.Perm (Bits L), target us = wire f
    refine le_trans (exact_upper s' (fun us => choi (target us)) he.le ?_ ?_)
      ((card_filter_le _ _).trans h)
    · intro us hu
      obtain ⟨f,hf⟩ := (mem_filter.mp hu).2
      rw [hf]; exact perm_unit _
    · rintro _ ⟨us,hg,hd,hf,rfl⟩
      exact ⟨us,mem_filter.mpr ⟨(e us).mpr ⟨hg,hd⟩,hf⟩,rfl⟩
  · let s' : Finset (Equiv.Perm (Bits L)) := univ
    have ht : s'.card = Nat.factorial (2^L) := by
      rw [card_univ,Fintype.card_perm]
      simp [Bits,Word,Bit,ZMod.card]
    refine le_trans (exact_upper s' (fun f => choi (wire f)) he.le (fun f _ => perm_unit f) ?_) ht.le
    rintro _ ⟨us,_,_,⟨f,hf⟩,rfl⟩
    exact ⟨f,mem_univ _,by rw [hf]⟩

end FTQCParallel.Entropy
end
