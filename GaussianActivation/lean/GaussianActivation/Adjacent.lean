module

public import GaussianActivation.GroupedInputs

@[expose] public section
noncomputable section

namespace GaussianActivation.Excitation
open Matrix Layer
open scoped InnerProductSpace ComplexConjugate ComplexOrder Kronecker

variable {D : Device} (P : Transition D) (L : D.Obs)

def aa := ⟪D.ev 1 P.u,D.ev L P.w⟫_ℂ
def bb := ⟪D.ev 1 P.w,D.ev L P.u⟫_ℂ
def cc := ⟪D.ev 1 P.w,D.ev L P.w⟫_ℂ

def center := ⟪D.ev 1 P.u,D.ev L P.u⟫_ℂ = 0

lemma io (m i j : ℕ) (h : i ≠ j) : ⟪(layer P m).X i,(layer P m).X j⟫_ℂ = 0 :=
  (orth P m i j).trans (ite_eq_right h)

lemma eq_ct (m i : ℕ) : ⟪(layer P m).X i,(layer P m).X i⟫_ℂ = (count m i:ℂ) := by
  rw [orth,ite_eq_left rfl]

lemma diagonal (h : center P L) (m i : ℕ) :
    ⟪(layer P m).X i,(layer P m).Y L i⟫_ℂ = i*(count m i:ℂ)*cc P L := by
  unfold center at h
  induction m generalizing i with
  | zero => rw [layer,seedY,inner_zero_right]; cases i <;> simp
  | succ m ih =>
    rw [layer]
    cases i with
    | zero =>
      rw [X0,Y0,inner_add_right,Device.mix_inner,Device.mix_inner,h,ih]; simp
    | succ i =>
      simp only [Xs,Ys,inner_add_left,inner_add_right,Device.mix_inner,Device.ev_id,h,
        P.orth,ip_flip P.orth,ip_one P.unit,ip_one P.other,ih,
        io P m (i+1) i (by omega),io P m i (i+1) (by omega),eq_ct,Nat.cast_succ,
        count_succ,Complex.ofReal_add,cc]
      ring

lemma lower (m i : ℕ) :
    ⟪(layer P m).X i,(layer P m).Y L (i+1)⟫_ℂ =
      ((m:ℂ)-i)*(count m i:ℂ)*aa P L := by
  induction m generalizing i with
  | zero => rw [layer,seedY,inner_zero_right]; cases i <;> simp
  | succ m ih =>
    rw [layer]
    cases i with
    | zero =>
      simp only [X0,Ys,inner_add_right,Device.mix_inner,Device.ev_id,P.orth,ip_one P.unit,
        ih,io P m 0 1 (by decide),eq_ct,count_zero,Nat.cast_zero,Nat.cast_succ,aa]
      ring
    | succ i =>
      simp only [Xs,Ys,inner_add_left,inner_add_right,Device.mix_inner,Device.ev_id,
        P.orth,ip_flip P.orth,ip_one P.unit,ip_one P.other,ih,
        io P m (i+1) (i+1+1) (by omega),io P m i (i+1+1) (by omega),
        io P m i (i+1) (by omega),eq_ct,Nat.cast_succ,
        count_succ,Complex.ofReal_add,aa]
      ring

lemma upper (m i : ℕ) :
    ⟪(layer P m).X (i+1),(layer P m).Y L i⟫_ℂ =
      ((m:ℂ)-i)*(count m i:ℂ)*bb P L := by
  induction m generalizing i with
  | zero => rw [layer,seedY,inner_zero_right]; cases i <;> simp
  | succ m ih =>
    rw [layer]
    cases i with
    | zero =>
      simp only [Xs,Y0,inner_add_left,inner_add_right,Device.mix_inner,Device.ev_id,
        ip_flip P.orth,ip_one P.unit,ih,io P m 1 0 (by decide),eq_ct,count_zero,
        Nat.cast_zero,Nat.cast_succ,bb]
      ring
    | succ i =>
      simp only [Xs,Ys,inner_add_left,inner_add_right,Device.mix_inner,Device.ev_id,
        P.orth,ip_flip P.orth,ip_one P.unit,ip_one P.other,ih,
        io P m (i+1+1) (i+1) (by omega),io P m (i+1+1) i (by omega),
        io P m (i+1) i (by omega),eq_ct,Nat.cast_succ,
        count_succ,Complex.ofReal_add,bb]
      ring

end GaussianActivation.Excitation
end
