module

public import GaussianActivation.Adjacent

@[expose] public section
noncomputable section

namespace GaussianActivation.Excitation
open Matrix Layer
open scoped InnerProductSpace ComplexConjugate ComplexOrder Kronecker
variable {D : Device} (P : Transition D) (L : D.Obs)

def g := ‖D.ev L P.u‖^2
def j := ‖D.ev L P.w‖^2
def h2 := ‖aa P L‖^2 + ‖bb P L‖^2
def q2 := ‖cc P L‖^2

def exactSq (m i : ℕ) : ℝ := count m i *
  (((m:ℝ)-i)*g P L + i*j P L + i*((m:ℝ)-i)*h2 P L + i*((i:ℝ)-1)*q2 P L)

lemma recursion (m i : ℕ) :
    exactSq P L (m+1) (i+1) = exactSq P L m (i+1) + exactSq P L m i +
      count m (i+1)*g P L + count m i*j P L +
      2*(((m:ℝ)-i)*count m i*h2 P L + i*count m i*q2 P L) := by
  simp only [exactSq,count_succ,Nat.cast_succ]
  linear_combination -h2 P L * balance m i

lemma factor (z : ℂ) (r : ℝ) :
    z*conj ((r:ℂ)*z) = ((r*‖z‖^2:ℝ):ℂ) := by
  rw [map_mul,Complex.conj_ofReal,mul_left_comm,Complex.mul_conj',Complex.ofReal_mul,
    Complex.ofReal_pow]

def tailPart (V : Layer D) (i : ℕ) :=
  D.mix V.E (D.ev 1 P.u) (V.Y L (i+1)) + D.mix V.E (D.ev 1 P.w) (V.Y L i)

def headPart (V : Layer D) (i : ℕ) :=
  D.mix V.E (D.ev L P.u) (V.X (i+1)) + D.mix V.E (D.ev L P.w) (V.X i)

lemma cross_sq (hc : center P L) (m i : ℕ) :
    ⟪tailPart P L (layer P m) i,headPart P L (layer P m) i⟫_ℂ =
      ((((m:ℝ)-i)*count m i*h2 P L + i*count m i*q2 P L:ℝ):ℂ) := by
  unfold center at hc
  simp only [tailPart,headPart,inner_add_left,inner_add_right,Device.mix_inner,hc,zero_mul,
    zero_add]
  rw [← inner_conj_symm ((layer P m).Y L (i+1)) ((layer P m).X i),
    ← inner_conj_symm ((layer P m).Y L i) ((layer P m).X (i+1)),
    ← inner_conj_symm ((layer P m).Y L i) ((layer P m).X i),
    lower,upper,diagonal P L hc]
  change bb P L * _ + (aa P L * _ + cc P L * _) = _
  rw [show ((m:ℂ)-i)*(count m i:ℂ) = ((((m:ℝ)-i)*count m i:ℝ):ℂ) by push_cast; rfl,
    show (i:ℂ)*(count m i:ℂ) = ((i*count m i:ℝ):ℂ) by push_cast; rfl,
    factor,factor,factor,← Complex.ofReal_add,← Complex.ofReal_add]
  unfold h2 q2
  congr 1
  ring

lemma addSq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2*(⟪x,y⟫_ℂ).re := by
  rw [@norm_add_sq ℂ]
  change ‖x‖^2 + 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 = _
  ring

lemma X_sq (m i : ℕ) : ‖(layer P m).X i‖^2 = count m i := by
  apply Complex.ofReal_injective
  rw [← ip_square,eq_ct]

lemma tail_sq (V : Layer D) (i : ℕ) : ‖tailPart P L V i‖^2 =
    ‖V.Y L (i+1)‖^2 + ‖V.Y L i‖^2 := by
  rw [tailPart,addSq,Device.mix_inner,Device.ev_id,P.orth]
  simp [Device.mix_norm,P.unit,P.other]

lemma head_sq (m i : ℕ) : ‖headPart P L (layer P m) i‖^2 =
    count m (i+1)*g P L + count m i*j P L := by
  rw [headPart,addSq,Device.mix_inner,io P m (i+1) i (by omega)]
  simp only [Device.mix_norm,mul_pow,X_sq,g,j,mul_zero,Complex.zero_re]
  ring

/-- Exact finite-population identity before normalizing either the
    symmetric vector or the sum of receiver operators. -/
theorem sum_sq (hc : center P L) (m i : ℕ) :
    ‖(layer P m).Y L i‖^2 = exactSq P L m i := by
  induction m generalizing i with
  | zero => rw [layer,seedY,norm_zero]; cases i <;> simp [exactSq]
  | succ m ih =>
    rw [layer]
    cases i with
    | zero =>
      rw [Y0,add_comm,addSq,Device.mix_inner,show ⟪D.ev 1 P.u,D.ev L P.u⟫_ℂ = 0 from hc,
        Device.mix_norm,Device.mix_norm,Device.ev_unit,P.unit,one_mul,mul_pow,X_sq,ih]
      simp only [exactSq,g,count_zero,Nat.cast_zero,Nat.cast_succ,zero_mul,Complex.zero_re]
      ring
    | succ i =>
      have hs : (extend P (layer P m)).Y L (i+1) =
          tailPart P L (layer P m) i + headPart P L (layer P m) i := by
        rw [Ys,tailPart,headPart]
        abel
      rw [hs,addSq,cross_sq P L hc,Complex.ofReal_re,tail_sq,head_sq,ih,ih,recursion]
      ring

end GaussianActivation.Excitation
end
