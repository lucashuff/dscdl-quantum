module
public import FTQCParallel.Outputs.Test

@[expose] public section
noncomputable section
namespace FTQC.Outputs
open scoped Classical BigOperators ComplexConjugate
open Matrix Flagship.Converse Flagship.Converse.Online Grouped

variable {W X Y V T : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype V]
  {L d : ℕ}

/-- Input, then output. -/
def choi (U : Mat W) (p : W × W) := (amp W : ℂ) * U p.2 p.1

def stateEmbed [Zero V] (e : W ≃ X × Y × V) : X × Y ↪ W :=
  ⟨fun p => e.symm (p.1,p.2,0), by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simpa using h⟩

/-- The duplicated output labels are filled from the input, never from the target. -/
def choiEmbed (e : W ≃ X × Y × V) : ((X × Y × V) × Y) ↪ (W × W) :=
  ⟨fun p => (e.symm p.1, e.symm (p.1.1,p.2,p.1.2.2)), by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simp only [Prod.mk.injEq,e.symm.injective.eq_iff] at h
    exact Prod.ext h.1 h.2.2.1⟩

theorem choi_wire [DecidableEq W] (f : W → W) :
    choi (wire f) = graph (Function.Embedding.refl (W × W)) f := by
  funext p
  have h := graph_apply (Function.Embedding.refl (W × W)) f p.1 p.2
  change graph _ f p = _ at h
  rw [h]
  simp [choi,wire,mul_ite]

theorem choi_map [DecidableEq W] (e : W ≃ X × Y × V) (z : X × Y × V → Y) :
    choi (wire (fun x => e.symm ((e x).1,z (e x),(e x).2.2))) = graph (choiEmbed e) z := by
  funext p
  obtain ⟨a,b⟩ := p
  have h : amp W = amp (X × Y × V) := by rw [amp,amp,Fintype.card_congr e]
  simp only [choi,wire,of_apply,mul_ite,mul_one,mul_zero,graph,choiEmbed,
    Function.Embedding.coeFn_mk, Prod.mk.injEq, show ∀ z, a = e.symm z ↔ z = e a from
      fun z => by rw [eq_comm,e.symm_apply_eq], h,ite_and]
  simp

theorem choi_extend [DecidableEq W] [Add Y] (e : W ≃ X × Y × V) (E : T → X → Y) (t : T) :
    choi (wire (fun x => e.symm ((e x).1,(e x).2.1 + E t (e x).1,(e x).2.2))) =
      graph (choiEmbed e) (Capacity.extend V E t) :=
  choi_map e (Capacity.extend V E t)

omit [Fintype Y] in
theorem graph_overlap (e : X × Y ↪ W) (f g : X → Y) :
    ∑ w, conj (graph e f w) * graph e g w =
      ((Capacity.coll f g / (Fintype.card X : ℝ) : ℝ) : ℂ) := by
  rw [graph_dot, Capacity.coll, div_eq_mul_inv, ← amp_sq (X:=X)]
  simp only [graph_apply, Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp [sq]

/-- One disjoint layer, also valid on the empty set. -/
theorem uniform_layer (S : Finset (Fin L)) :
    ∃ u : Request L, u.layer.logical .cliffordT ∧ gatesOp u.ops = H S := by
  let u : Request L := ⟨S.toList.map Gate.had, List.pairwise_map.mpr
    (S.nodup_toList.imp fun {i j} ne => by simp [Gate.onSites,ne])⟩
  refine ⟨u, ?_, ?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    trivial
  have h (l : List (Fin L)) (hl : l.Nodup) : gatesOp (l.map Gate.had) = H l.toFinset := by
    induction l with
    | nil => simp [gatesOp]
    | cons i l ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp hl
      rw [List.map_cons,gatesOp,ih b,List.toFinset_cons,H_insert (by simpa using a)]
      rfl
  exact (h _ S.nodup_toList).trans (congrArg H S.toList_toFinset)

variable [Zero Y] [Zero V]

omit [Fintype Y] [Fintype V] in
theorem slice_card (e : Bits L ≃ X × Y × V) (S : Finset (Fin L)) (h : ∀ x, (∀ i ∉ S, x i = 0) ↔ (e x).2 = (0,0)) :
    Fintype.card X = Fintype.card (Word S) := by
  let extend (w : Word S) : Bits L := fun i => if hi : i ∈ S then w ⟨i,hi⟩ else 0
  have fixed (w : Word S) : (e (extend w)).2 = (0,0) :=
    (h _).mp fun i hi => by simp [extend,hi]
  let pick (x : X) := e.symm (x,0,0)
  have z (x : X) : (e (pick x)).2 = (0,0) := by simp [pick]
  let read (x : X) : Word S := fun i => pick x i
  have id₁ (x : X) : extend (read x) = pick x := by
    funext i
    dsimp [extend]
    split_ifs with hi
    · rfl
    · exact ((h _).mpr (z x) i hi).symm
  apply Fintype.card_congr
  refine ⟨read,fun w => (e (extend w)).1,?_,?_⟩
  · intro x
    change (e (extend (read x))).1 = x
    rw [id₁]; simp [pick]
  · intro w
    have hx : pick (e (extend w)).1 = extend w := by
      apply e.injective
      simp [pick,← fixed w]
    funext i
    simp [read,hx,extend]

omit [Fintype Y] [Fintype V] in
theorem uniform_input (e : Bits L ≃ X × Y × V) (S : Finset (Fin L)) (h : ∀ x, (∀ i ∉ S, x i = 0) ↔ (e x).2 = (0,0))
    (x : Bits L) : H S x 0 = if (e x).2 = (0,0) then (amp X : ℂ) else 0 := by
  have a : (amp X : ℂ) = rootHalf ^ S.card := by
    rw [amp,slice_card e S h,Complex.ofReal_inv]
    simpa [FTQC.amp] using (Grouped.amp_all (I:=↥S))
  simp [H,Agree,h x,a]

theorem apply_update (e : Bits L ≃ X × Y × V) (S : Finset (Fin L)) (h : ∀ x, (∀ i ∉ S, x i = 0) ↔ (e x).2 = (0,0))
    (f : X → Y) (g : Bits L → Bits L)
    (at_zero : ∀ x, g (e.symm (x,0,0)) = e.symm (x,f x,0)) :
    (fun w => (wire g * H S) w 0) = graph (stateEmbed e) f := by
  funext w
  simp only [Matrix.mul_apply,uniform_input e S h]
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type,Equiv.apply_symm_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [wire,at_zero,graph,stateEmbed,ite_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : w = e.symm (x,f x,0) <;> simp [hx]

theorem prepare_graph (e : Bits L ≃ X × Y × V) (S : Finset (Fin L)) (h : ∀ x, (∀ i ∉ S, x i = 0) ↔ (e x).2 = (0,0))
    (f : X → Y) (g : Bits L → Bits L)
    (at_zero : ∀ x, g (e.symm (x,0,0)) = e.symm (x,f x,0))
    (cost : Precision.Cost d g) :
    ∃ us : List (Request L), Good .cliffordT us ∧ us.length ≤ d+1 ∧
      (fun w => target us w 0) = graph (stateEmbed e) f := by
  obtain ⟨us,hg,hd,ht⟩ := cost
  obtain ⟨a,ha,he⟩ := uniform_layer S
  refine ⟨a::us,?_,by simp [hd],?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ha
    · exact hg _ hu
  simp only [Online.target,he,ht]
  exact apply_update e S h f g at_zero

end FTQC.Outputs
end
