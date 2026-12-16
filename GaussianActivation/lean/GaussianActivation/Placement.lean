module

public import GaussianActivation.Gate

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder

abbrev trivialDevice : Device where
  A := Unit
  B := Unit
  I := Unit
  K _ := 1
  tp := by simp

lemma trivial_choi (a b : trivialDevice.A × trivialDevice.B) :
    choi trivialDevice.K a b = 1 := by
  change (∑ _ : Unit, star ((1 : Mat Unit) a.2 a.1) * (1 : Mat Unit) b.2 b.1) = 1
  simp

def discard (Y : System) : Decoder Y Unit where
  read := {
    toFun f := Matrix.of fun _ _ => f 0
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  tp f := by simp; rfl
  cp {Z} {L} f h := by
    refine ⟨fun i j => (h.cont i.1 j.1).comp (continuous_id.prodMk continuous_const),?_⟩
    intro I _ a x
    convert h.pos (fun i => (a i).1) (fun i => (x i,0)) using 1
    ext i j
    change Z.phase (x i) (x j) * f (a i).1 (a j).1 (x j - x i,0) =
      (Z.phase (x i) (x j)*Y.phase 0 0) * f (a i).1 (a j).1 (x j - x i,0-0)
    rw [Y.diag,mul_one,sub_self]

def HasVacuum (X : System) : Prop :=
  ∃ f : X.V → ℂ, Normal X (fun _ _ : Unit => f) ∧ f 0 = 1 ∧ HasEnergy X f 0

lemma vacant {X Y : System} {N : Wire X Y} (hv : N.Valid) (h : HasVacuum X) :
    Gate N trivialDevice 0 := by
  obtain ⟨f,hf,h0,he⟩ := h
  refine ⟨fun _ _ => f,0,discard Y,hf,?_,fun _ _ => he,?_,?_⟩
  · intro i j
    change f 0 = (1 : Mat Unit) i j
    simp [h0]
  · intro v
    simp
  · ext i j
    rw [trivial_choi]
    exact (hv.unital f).trans h0

lemma empty_vacuum : HasVacuum System.unit := by
  refine ⟨fun _ => 1,⟨fun _ _ => continuous_const,?_⟩,rfl,?_⟩
  · intro I _ a x
    change (Matrix.of fun _ _ : I => (1:ℂ)*1).PosSemidef
    simpa using psd_rank (fun _ : I => 1)
  · have hz : photon System.unit (fun _ => 1) = 0 := by
      funext t
      let : IsEmpty System.unit.Axis := (inferInstance : IsEmpty Empty)
      exact Finset.sum_of_isEmpty _
    rw [HasEnergy,hz]
    exact tendsto_const_nhds

variable {X Y Z T : System} {N : Wire X Y} {H : Wire Z T}
  {D : Device} {c : ℝ}

theorem Gate.left (h : Gate N D c) (hv : H.Valid) (hz : HasVacuum Z) :
    Gate (N.prod H) D c := by
  have ht := h.tensor (vacant hv hz)
  rw [add_zero] at ht
  refine ht.reindex (Equiv.prodUnique _ Unit).symm (Equiv.prodUnique _ Unit).symm ?_
  intro a d b e
  rw [Device.choi_prod,trivial_choi,mul_one]
  rfl

theorem Gate.right (h : Gate H D c) (hv : N.Valid) (hz : HasVacuum X) :
    Gate (N.prod H) D c := by
  have ht := (vacant hv hz).tensor h
  rw [zero_add] at ht
  refine ht.reindex (Equiv.uniqueProd _ Unit).symm (Equiv.uniqueProd _ Unit).symm ?_
  intro a d b e
  rw [Device.choi_prod,trivial_choi,one_mul]
  rfl

end GaussianActivation.Boson

namespace GaussianActivation.Boson

variable {X Y Z T : System} {N : Wire X Y} {H : Wire Z T}

/-- A coding block with a verified implementation, at the indicated
exact physical length and an upper bound on its photon form. -/
def Placed (N : Wire X Y) (D : Device) (b : ℕ) (c : ℝ) : Prop :=
  ∃ (U V : System) (M : Wire U V), Block N M b ∧ Gate M D c

namespace Placed
variable {D E : Device} {b d : ℕ} {c e : ℝ}

theorem tensor (h : Placed N D b c) (k : Placed N E d e) :
    Placed N (D.prod E) (b+d) (c+e) := by
  obtain ⟨_,_,_,ha,hb⟩ := h
  obtain ⟨_,_,_,hc,hd⟩ := k
  exact ⟨_,_,_,ha.tensor hc,hb.tensor hd⟩

theorem power (h : Placed N D b c) (n : ℕ) :
    Placed N (D.power n) (n*b) (n*c) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.cast_zero,zero_mul]
    refine ⟨_,_,_,.zero,?_⟩
    refine (vacant Wire.idle_valid empty_vacuum).reindex
      (Equiv.arrowPUnitOfIsEmpty (Fin 0) D.A) (Equiv.arrowPUnitOfIsEmpty (Fin 0) D.B) ?_
    intro a d b e
    rw [trivial_choi,Device.choi_power]
    exact Finset.prod_of_isEmpty _
  | succ n ih =>
    obtain ⟨_,_,_,hp,hg⟩ := h.tensor ih
    rw [Nat.succ_mul,Nat.add_comm (n*b) b,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*c)]
    refine ⟨_,_,_,hp,hg.reindex (Fin.consEquiv (fun _ : Fin (n+1) => D.A)).symm
      (Fin.consEquiv (fun _ : Fin (n+1) => D.B)).symm ?_⟩
    intro a d b e
    rw [Device.choi_power,Device.choi_prod,Device.choi_power,Fin.prod_univ_succ]
    rfl
end Placed

def Implements (N : Wire X Y) (S : Alphabet) := ∀ D c, S D c → Gate N D c

theorem Implements.parallel {S R : Alphabet} (h : Implements N S) (k : Implements H R)
    (hv : N.Valid) (hw : H.Valid) (ha : HasVacuum X) (hb : HasVacuum Z) :
    Implements (N.prod H) (GaussianActivation.parallel S R) := by
  rintro D c (hs|ht|⟨D,E,c,e,rfl,rfl,hs,ht⟩)
  · exact (h _ _ hs).left hw hb
  · exact (k _ _ ht).right hv ha
  · exact (h _ _ hs).tensor (k _ _ ht)

theorem Implements.place {S : Alphabet} (h : Implements N S) {D : Device} {b : ℕ} {c : ℝ}
    (hc : Circuit S D b c) : Placed N D b c := by
  induction hc with
  | one ha => exact ⟨_,_,_,.one,h _ _ ha⟩
  | tensor _ _ ha hb => exact ha.tensor hb
  | reps _ _ ha => exact ha.power _

end GaussianActivation.Boson
end
