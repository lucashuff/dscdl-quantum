module

public import GaussianActivation.HalfStrength

@[expose] public section
noncomputable section

namespace GaussianActivation.Excitation
open Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder Kronecker

/-- A block of groups. Z i is the unnormalized sum over all
configurations with i excited groups. L is summed over the sites. -/
structure Layer (D : Device) where
  E : Device
  Z : ℕ → E.In
  total : D.Obs → E.Obs

variable {D : Device} (P : Transition D) (V : Layer D)

def base (D : Device) : (D.power 0).In :=
  EuclideanSpace.single (Classical.choice inferInstance) 1

lemma base_unit (D : Device) : ‖base D‖ = 1 := by
  apply ip_norm
  simp [base]

abbrev seed (D : Device) : Layer D :=
  ⟨D.power 0,fun i => if i = 0 then base D else 0,fun _ => 0⟩

def added : ℕ → (D.prod V.E).In
  | 0 => pairKet P.u (V.Z 0)
  | i+1 => pairKet P.u (V.Z (i+1)) + pairKet P.w (V.Z i)

abbrev extend : Layer D where
  E := D.prod V.E
  Z := added P V
  total L := L ⊗ₖ (1 : V.E.Obs) + (1 : D.Obs) ⊗ₖ V.total L

def layer : ℕ → Layer D
  | 0 => seed D
  | m+1 => extend P (layer m)

lemma circuit {S : Alphabet} {b : ℕ} {c : ℝ} (h : Circuit S D b c) (m : ℕ) :
    Circuit S (layer P m).E (m*b) (m*c) := by
  induction m with
  | zero => exact .reps 0 h
  | succ m ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_comm _ b,add_comm _ c]
    exact .tensor h ih

theorem uses {S : Alphabet} (h : Uses S D) {m : ℕ} (hm : 0 < m) :
    Uses S (layer P m).E := by
  obtain ⟨b,c,hb,hc⟩ := h
  exact ⟨_,_,Nat.mul_pos hm hb,circuit P hc m⟩

lemma adjoint (L : D.Obs) (m : ℕ) :
    ((layer P m).total L)ᴴ = (layer P m).total Lᴴ := by
  induction m with
  | zero => exact conjTranspose_zero
  | succ m ih =>
    simp only [layer,extend,conjTranspose_add,conjTranspose_kronecker,conjTranspose_one,ih]

namespace Layer

def X (i : ℕ) := V.E.ev 1 (V.Z i)
def Y (L : D.Obs) (i : ℕ) := V.E.ev (V.total L) (V.Z i)

lemma X0 : (extend P V).X 0 = D.mix V.E (D.ev 1 P.u) (V.X 0) :=
  Device.ev_prod_id _ _ _ _

lemma Xs (i : ℕ) : (extend P V).X (i+1) =
    D.mix V.E (D.ev 1 P.u) (V.X (i+1)) + D.mix V.E (D.ev 1 P.w) (V.X i) := by
  change (D.prod V.E).ev 1 (added P V (i+1)) = _
  rw [added,Device.ev_vadd,Device.ev_prod_id,Device.ev_prod_id]
  rfl

lemma Y0 (L : D.Obs) : (extend P V).Y L 0 =
    D.mix V.E (D.ev L P.u) (V.X 0) + D.mix V.E (D.ev 1 P.u) (V.Y L 0) := by
  change (D.prod V.E).ev (L ⊗ₖ (1 : V.E.Obs) + (1 : D.Obs) ⊗ₖ V.total L)
    (pairKet P.u (V.Z 0)) = _
  rw [Device.ev_add,Device.ev_prod,Device.ev_prod]
  rfl

lemma Ys (L : D.Obs) (i : ℕ) : (extend P V).Y L (i+1) =
    (D.mix V.E (D.ev L P.u) (V.X (i+1)) + D.mix V.E (D.ev 1 P.u) (V.Y L (i+1))) +
    (D.mix V.E (D.ev L P.w) (V.X i) + D.mix V.E (D.ev 1 P.w) (V.Y L i)) := by
  change (D.prod V.E).ev (L ⊗ₖ (1 : V.E.Obs) + (1 : D.Obs) ⊗ₖ V.total L)
    (added P V (i+1)) = _
  rw [added,Device.ev_vadd,Device.ev_add,Device.ev_add,Device.ev_prod,Device.ev_prod,
    Device.ev_prod,Device.ev_prod]
  rfl

lemma seedY (D : Device) (L : D.Obs) (i : ℕ) : (seed D).Y L i = 0 := by
  change (D.power 0).ev 0 _ = _
  rw [← sub_self (1 : (D.power 0).Obs),Device.ev_sub,sub_self]

end Layer

open Layer

def count (m i : ℕ) : ℝ := m.choose i

@[simp] lemma count_zero (m : ℕ) : count m 0 = 1 := by simp [count]
@[simp] lemma count_zero_succ (i : ℕ) : count 0 (i+1) = 0 := by simp [count]

lemma count_succ (m i : ℕ) : count (m+1) (i+1) = count m i + count m (i+1) := by
  simp [count,Nat.choose_succ_succ']

lemma balance (m i : ℕ) : (m-(i:ℝ))*count m i = ((i:ℝ)+1)*count m (i+1) := by
  have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.add_one_mul_choose_eq m i)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.choose_succ_succ'] at h
  unfold count
  linarith

lemma balance_c (m i : ℕ) :
    ((m:ℂ)-i)*(count m i:ℂ) = ((i:ℂ)+1)*(count m (i+1):ℂ) := by
  exact_mod_cast balance m i

lemma count_pos {m i : ℕ} (hi : i ≤ m) : 0 < count m i := by
  unfold count
  exact_mod_cast Nat.choose_pos hi

theorem orth (m i j : ℕ) :
    ⟪(layer P m).X i,(layer P m).X j⟫_ℂ =
      if i=j then (count m i:ℂ) else 0 := by
  induction m generalizing i j with
  | zero =>
    rw [layer,X,X,Device.ev_id]
    cases i <;> cases j <;> simp [seed,base_unit]
  | succ m ih =>
    rw [layer]
    cases i <;> cases j <;> simp only [X0,Xs,inner_add_left,inner_add_right,Device.mix_inner,
      Device.ev_id,P.orth,ip_flip P.orth,ip_one P.unit,ip_one P.other,zero_mul,one_mul,
      zero_add,add_zero,ih]
    · simp
    · simp
    · simp
    · rename_i i j
      by_cases h : i=j <;> simp [h,count_succ,add_comm]

end GaussianActivation.Excitation
end
