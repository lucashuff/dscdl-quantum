module

public import GaussianActivation.ReadoutCP

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Receiver
open Matrix Fixed
open scoped InnerProductSpace ComplexOrder

structure Chart (Y : System) where
  put : Phase → Y.V
  diff : ∀ x y, put (x-y) = put x - put y
  cont : Continuous put
  phase : ∀ x y, Y.phase (put x) (put y) = cocycle x y

variable {X Y Z : System} {L I J : Type} [Fintype I] [Fintype J]
  {p : J → Point} (U : Frame (probes p)) (T : Chart Y)

lemma Chart.zero : T.put 0 = 0 := by simpa using T.diff 0 0

def Chart.pull : (Y.V → ℂ) →ₗ[ℂ] (Phase → ℂ) where
  toFun g x := g (T.put x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
theorem Chart.test {f : Family (Z.prod Y) L} (h : Normal (Z.prod Y) f)
    (a : I → L) (z : I → Z.V) :
    Input (fun i j x => Z.phase (z i) (z j) * f (a i) (a j) (z j-z i,T.put x)) := by
  refine ⟨fun i j => continuous_const.mul ((h.cont _ _).comp
    (continuous_const.prodMk T.cont)),?_⟩
  intro B _ w
  convert h.pos (fun i => a (w i).1) (fun i => (z (w i).1,T.put (w i).2)) using 1
  ext i j
  simp only [of_apply,System.prod,T.diff,T.phase]
  rw [mul_left_comm,← mul_assoc]
  rfl

theorem Chart.pos {f : Family (Z.prod Y) L} (h : Normal (Z.prod Y) f)
    (a : I → L × Option U.Idx) (z : I → Z.V) :
    (Matrix.of fun i j => Z.phase (z i) (z j) *
      (readout U (T.pull (fun y => f (a i).1 (a j).1 (z j-z i,y))) (a i).2 (a j).2)).PosSemidef := by
  convert (T.test h (fun i => (a i).1) z).psd U id (fun i => (a i).2) using 1
  ext i j
  exact (congrArg (fun M : Mat (Option U.Idx) => M (a i).2 (a j).2)
    (map_smul (readout U) (Z.phase (z i) (z j))
      (T.pull (fun y => f (a i).1 (a j).1 (z j-z i,y))))).symm

theorem Chart.read_cont {f : Family (Z.prod Y) L} (h : Normal (Z.prod Y) f)
    (hu : ∀ x y, ‖(Z.prod Y).phase x y‖ = 1) (i j : L × Option U.Idx) :
    Continuous (fun z => readout U (fun x => f i.1 j.1 (z,T.put x)) i.2 j.2) := by
  obtain ⟨C,hC⟩ := h.bounded hu i.1 j.1
  exact continuous_entry U (f := fun z x => f i.1 j.1 (z,T.put x))
    ((h.cont _ _).comp (continuous_fst.prodMk (T.cont.comp continuous_snd)))
    ⟨C,fun z x => hC (z,T.put x)⟩ i.2 j.2

end GaussianActivation.Boson.Receiver
end
