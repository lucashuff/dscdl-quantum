import FTQCParallel.Instruments
import FTQCParallel.Outputs
import FTQCParallel.Unified

/-! The terminal converse with the normalized spectral Choi test applied
directly to the full noiseless execution and the fixed output decoder. -/

noncomputable section
namespace FTQC.Monograph
open Matrix Flagship Flagship.Converse Flagship.Converse.Online Outputs
open scoped Classical BigOperators Kronecker ComplexConjugate
variable {l n C d t : ℕ}

theorem discard_complete (A B : Type) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    Complete (fun b : B => (attach A b)ᴴ) := by
  unfold Complete
  simp only [conjTranspose_conjTranspose]
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single u]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [attach, wire, Matrix.one_apply, eq_comm]
    · intro x _ ne
      simp [attach, wire, Ne.symm ne]
    · simp
  · intro b _ ne
    simp [attach, wire, Matrix.mul_apply, Ne.symm ne]
  · simp

theorem ends_complete (m : Installation l n) : Complete (post m) := by
  have h := discard_complete (Bits n) Unit
  unfold Complete at h
  rw [Fintype.sum_unique] at h
  have t : (wire m.splitPorts * (attach (Bits n) ())ᴴ)ᴴ *
      (wire m.splitPorts * (attach (Bits n) ())ᴴ) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wire _)ᴴ,
      wire_isometry m.splitPorts.injective, Matrix.one_mul]
    exact h
  unfold Complete post
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [m.decoder.tp.on_input]
  exact ((discard_complete (Bits m.k) (Bits m.work)).on_input _).trans t

theorem decoded_complete (m : Installation l n)
    (I : Instrument (Bits n × Unit) (Bits n × Unit) Unit) :
    Complete (fun a : I.priv () × Ends m => decoded m (I.K () a.1) a.2) := by
  have tp : Complete (I.K ()) := by
    have h := I.tp
    rw [Fintype.sum_unique] at h
    exact h
  have hi : (m.input ⊗ₖ (1 : Mat Unit))ᴴ * (m.input ⊗ₖ (1 : Mat Unit)) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, m.input_iso, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]
  have e : (pre m)ᴴ * pre m = 1 := by
    unfold pre
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ _ (attach _ ()),hi,Matrix.one_mul]
    exact wire_isometry (fun _ _ h => congrArg Prod.fst h)
  have inner : Complete (fun i => I.K () i * pre m) := (tp.on_input _).trans e
  exact inner.serial (ends_complete m)

theorem trace_exponential {m : Installation l n} (wide : 1024 ≤ l)
    (bd : m.graph.bounded C) (pos : 1 ≤ d) (lim : d ≤ 2^(l/8))
    (covers : ∀ us : List (Request l), Good .cliffordT us → us.length = d →
      ∃ π : Program (Fin n) Unit, π.Every (Layer.physical .cliffordT m.graph) ∧ π.depth ≤ t ∧
        let I := π.execute (quiet n) []
        halfTrace (choi_difference
          (fun a : I.priv () × Ends m => decoded m (I.K () a.1) a.2) (target us)) ≤ 1/16) :
    d * (l * digits l) ≤ 32768 * (price C * n * t) := by
  apply Precision.exponential (M:=m) wide bd pos lim
  intro us good len
  obtain ⟨π,legal,depth,error⟩ := covers us good len
  exact ⟨π,legal,depth,F_close (decoded_complete m (π.execute (quiet n) [])) (target_iso us) error⟩

end FTQC.Monograph
end

#check FTQC.Monograph.discard_complete
#print axioms FTQC.Monograph.discard_complete
#check FTQC.Monograph.ends_complete
#print axioms FTQC.Monograph.ends_complete
#check FTQC.Monograph.decoded_complete
#print axioms FTQC.Monograph.decoded_complete
#check FTQC.Monograph.trace_exponential
#print axioms FTQC.Monograph.trace_exponential

/-! The ensembles in the successful-operation bound can be used unchanged
for both of the physical depth bounds. Each competitor can have its own
exceptional set. The ensemble is chosen before any competing interface. -/

namespace FTQC.Monograph
open FTQCParallel.Entropy FTQC.Outputs FTQC.Instruments
open scoped Classical

theorem same_ensembles {ε : ℝ} (nn : 0 ≤ ε) (lt : ε < 1) :
    ∃ p C L₀ : ℕ, 0 < C ∧ Capacity.tol p ≤ 1-ε ∧
    ∀ L d : ℕ, L₀ ≤ L → 1 ≤ d →
      (∃ E, InFamily E (States L (d+1)) ∧ Budget E.F p E.k ∧
        stateRate L d ≤ baseC p * E.k ∧
        PhysicalLaw E (stateRate L d) (baseC p) ε ∧
        MenuLaw E (stateRate L d) (baseC p) ε ∧
        Guarantee L d (2^L) C ε E) ∧
      (∃ E, InFamily E (Permutations L d) ∧ Budget E.F p E.k ∧
        permRate L d ≤ permC p * E.k ∧
        PhysicalLaw E (permRate L d) (permC p) ε ∧
        MenuLaw E (permRate L d) (permC p) ε ∧
        Guarantee L d (L*2^L) C ε E) := by
  obtain ⟨p,C,L₀,hC,eta,all⟩ := corollaryH lt
  refine ⟨p,C,L₀,hC,eta,?_⟩
  intro L d hL hd
  obtain ⟨⟨S,s,bs,rs,gs⟩,⟨R,r,br,rr,gr⟩⟩ := all L d hL hd
  obtain ⟨ps,ms⟩ := site_layers S bs rs nn eta
  obtain ⟨pr,mr⟩ := site_layers R br rr nn eta
  exact ⟨⟨S,s,bs,rs,ps,ms,gs⟩,⟨R,r,br,rr,pr,mr,gr⟩⟩

end FTQC.Monograph

#check FTQC.Monograph.same_ensembles
#print axioms FTQC.Monograph.same_ensembles

/-! A direct fixed-error terminal lower bound up to the reversible ceiling.
One compiler per target is allowed. Only depth-d permutation targets are tested. -/

noncomputable section
namespace FTQC.Monograph
open Matrix Flagship Flagship.Converse Flagship.Converse.Online Outputs FTQCParallel.Entropy
open scoped Classical BigOperators
variable {l n C d t : ℕ} {ε : ℝ}

/-- The ordinary normalized Choi matrix of the fixed decoded output. -/
def finalChoi (m : Installation l n) (π : Program (Fin n) Unit) :=
  let I := π.execute (quiet n) []
  ∑ a : I.priv () × Ends m, Outputs.pure (choi (decoded m (I.K () a.1) a.2))

theorem accurate_of_final (m : Installation l n) (π : Program (Fin n) Unit)
    (v : Bits l × Bits l → ℂ)
    (h : Within (finalChoi m π) (Outputs.pure v) ε) :
    let I := π.execute (quiet n) []
    Accurate (fun i : I.priv () => channelOut m (I.K () i)) v ε := by
  let I := π.execute (quiet n) []
  let u := fun i : I.priv () => channelOut m (I.K () i)
  have split : ∑ i, density (u i) = finalChoi m π := by
    change _ = ∑ a : I.priv () × Ends m, Outputs.pure (choi (decoded m (I.K () a.1) a.2))
    rw [Fintype.sum_prod_type]
    rfl
  have mass : (∑ i, Outputs.weight (u i)) = 1 := by
    have tr : (∑ i, density (u i)).trace = 1 := by
      rw [split]
      exact complete_choi (decoded_complete m I)
    rw [Matrix.trace_sum] at tr
    simp_rw [trace_density] at tr
    exact_mod_cast tr
  have normed : mix u = finalChoi m π := by
    rw [mix,mass,inv_one,Complex.ofReal_one,one_smul,split]
  rw [← normed] at h
  obtain ⟨_,err⟩ := h
  exact ⟨by change 0 < ∑ i, Outputs.weight (u i); rw [mass]; exact zero_lt_one,err⟩

/-- The ports and decoder are fixed before any logical instance.
Test only unitary lists of exactly the specified length that realize a bit permutation. -/
def PermutationCoverage (m : Installation l n) (d t : ℕ) (ε : ℝ) : Prop :=
  ∀ us : List (Request l), Good .cliffordT us → us.length = d →
    (∃ f : Equiv.Perm (Bits l), target us = wire f) →
      ∃ π : Program (Fin n) Unit, π.Every (Layer.physical .cliffordT m.graph) ∧ π.depth ≤ t ∧
        Within (finalChoi m π) (Outputs.pure (choi (target us))) ε

theorem cover_member {m : Installation l n}
    (all : PermutationCoverage m d t ε) {v} (member : v ∈ Permutations l d) :
    ∃ π : Program (Fin n) Unit, π.Every (Layer.physical .cliffordT m.graph) ∧ π.depth ≤ t ∧
      Within (finalChoi m π) (Outputs.pure v) ε := by
  obtain ⟨us,ok,le,perm,rfl⟩ := member
  have pad (k : ℕ) : Good .cliffordT (List.replicate k (Offline.idle l)) ∧
      target (List.replicate k (Offline.idle l)) = 1 := by
    induction k with
    | zero => exact ⟨by simp [Good,List.replicate],rfl⟩
    | succ k ih =>
      rw [List.replicate_succ]
      constructor
      · intro u e
        rcases List.mem_cons.mp e with rfl | e
        · exact fun _ hw => by cases hw
        · exact ih.1 u e
      · rw [target,ih.2,Matrix.one_mul]; rfl
  obtain ⟨a,b⟩ := pad (d-us.length)
  have out := all (us ++ List.replicate (d-us.length) (Offline.idle l))
    (fun u hu => (List.mem_append.mp hu).elim (ok u) (a u)) (by simp; omega)
  rw [target_append,b,Matrix.one_mul] at out
  exact out perm

theorem depth_of_share {W R : Type} [Fintype W] [Fintype R]
    (π : Program (Fin n) Unit) (u : (π.execute (quiet n) []).priv () → W → R → ℂ)
    {K b c : ℕ} (depth : π.depth ≤ t)
    (live : 0 < share u (fun i => K < c * (b * ticks π [] () i))) :
    K < c * (b * t) := by
  by_contra! low
  have no (i : (π.execute (quiet n) []).priv ()) : ¬ K < c * (b * ticks π [] () i) :=
    not_lt.mpr ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((ticks_le π [] () i).trans depth))).trans low)
  simp [share,no] at live

/-- Every fixed normalized Choi error below one. One global constant and
one width threshold precede every horizon, hardware choice and depth cap. -/
theorem trace_saturation (nn : 0 ≤ ε) (lt : ε < 1) :
    ∃ B L₀ : ℕ, 0 < B ∧ ∀ l d : ℕ, L₀ ≤ l → 1 ≤ d →
      ∀ n C t : ℕ, 1 ≤ n → ∀ m : Installation l n, m.graph.bounded C →
        PermutationCoverage m d t ε →
        min (d * l * Nat.log 2 l) (l * 2^l) ≤ B * (price C * n * t) := by
  obtain ⟨p,_,law⟩ := physical_G nn lt
  refine ⟨permC p + 1,max 2 (FTQCParallel.Entropy.threshold p),Nat.succ_pos _,?_⟩
  intro l d hl hd n C t hn m bd all
  obtain ⟨_,⟨E,inside,_,pay,phys,_⟩,_,_⟩ := law l d hl hd
  change permRate l d ≤ _
  by_cases z : E.k = 0
  · rw [z,Nat.mul_zero] at pay
    exact pay.trans (Nat.zero_le _)
  obtain ⟨s,small,hard⟩ := phys n C m.graph bd hn .cliffordT (Ends m)
    (channelOut m) (channelOut_zero m)
  have outside : ∃ x, x ∉ s := by
    by_contra! full
    have eq : s = Finset.univ := Finset.eq_univ_of_forall full
    rw [eq,Finset.card_univ] at small
    have big : 1 < 2^E.k := one_lt_pow₀ (by decide) z
    exact (not_lt_of_ge small) (by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left big (Fintype.card_pos (α:=E.T)))
  obtain ⟨x,hx⟩ := outside
  obtain ⟨π,legal,depth,error⟩ := cover_member all (inside x)
  obtain ⟨pos,sharebound⟩ := hard x hx Unit π legal () (accurate_of_final m π _ error)
  exact le_of_lt (depth_of_share π _ depth (pos.trans_le sharebound))

end FTQC.Monograph
end

#print FTQC.Monograph.finalChoi
#print axioms FTQC.Monograph.finalChoi
#check FTQC.Monograph.accurate_of_final
#print axioms FTQC.Monograph.accurate_of_final
#print FTQC.Monograph.PermutationCoverage
#print axioms FTQC.Monograph.PermutationCoverage
#check FTQC.Monograph.cover_member
#print axioms FTQC.Monograph.cover_member
#check FTQC.Monograph.depth_of_share
#print axioms FTQC.Monograph.depth_of_share
#check FTQC.Monograph.trace_saturation
#print axioms FTQC.Monograph.trace_saturation
