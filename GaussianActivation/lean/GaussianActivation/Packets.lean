module

public import GaussianActivation.Excitations

@[expose] public section
noncomputable section

namespace GaussianActivation.Excitation
open Matrix
open scoped InnerProductSpace ComplexConjugate Kronecker

/-- M already includes the inverse weight. The states U are preimages
of the weighted packets. The adjacency relation is imposed only up to J. -/
structure Packet (H : Device) (J : ℕ) where
  U : ℕ → H.In
  aim : H.In
  L : H.Obs
  M : H.Obs
  unit : ‖aim‖ = 1
  shift : ∀ i < J, (Real.sqrt ((i:ℝ)+1):ℂ) • H.ev Mᴴ (U (i+1)) = H.ev Lᴴ (U i)

namespace Packet
variable {H E : Device} {J : ℕ} {u v : ℝ} (P : Packet H J) (A : Ladder E J u v)

def source := ∑ i ∈ Finset.range (J+1), pairKet (P.U i) (A.Z i)
def target := pairKet P.aim (A.Z 0)
def obs := P.L ⊗ₖ (1 : E.Obs) - P.M ⊗ₖ A.Tᴴ

def direct (i : ℕ) := H.mix E (H.ev P.L (P.U i)) (E.ev 1 (A.Z i))
def extra (i : ℕ) := H.mix E (H.ev P.M (P.U i)) (E.ev A.Tᴴ (A.Z i))
def back (i : ℕ) := H.mix E (H.ev P.Lᴴ (P.U i)) (E.ev 1 (A.Z i))
def residual (i : ℕ) := H.mix E (H.ev P.Mᴴ (P.U i)) (E.ev A.T (A.Z i) - lead E A.Z i)
def lowered (i : ℕ) := H.mix E (H.ev P.Mᴴ (P.U i)) (lead E A.Z i)

def rest := ∑ i ∈ Finset.range J, P.direct A (i+1)
def penalty := ∑ i ∈ Finset.range (J+1), P.extra A i
def errors := ∑ i ∈ Finset.range (J+1), P.residual A i

lemma target_unit : ‖P.target A‖ = 1 := pair_unit P.unit (A.unit 0 (Nat.zero_le _))

lemma lower_zero : P.lowered A 0 = 0 := by
  ext x
  simp [lowered,lead,Device.mix]

lemma shift_right {i : ℕ} (hi : i < J) : P.lowered A (i+1) = P.back A i := by
  rw [lowered,lead,Device.mix_smul',← Device.mix_smul,P.shift i hi,back]

lemma cancel :
    ∑ i ∈ Finset.range (J+1), P.lowered A i = ∑ i ∈ Finset.range J, P.back A i := by
  rw [Finset.sum_range_succ',lower_zero,add_zero]
  exact Finset.sum_congr rfl fun i h => P.shift_right A (Finset.mem_range.mp h)

lemma apply_range (D : Device) (T : D.Obs) (Z : ℕ → D.In) (m : ℕ) :
    D.ev T (∑ i ∈ Finset.range m, Z i) = ∑ i ∈ Finset.range m, D.ev T (Z i) := by
  induction m with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,Finset.sum_empty,← sub_self (0 : D.In),
      Device.ev_vsub,sub_self]
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,Device.ev_vadd,ih]

lemma expansion : (H.prod E).ev (P.obs A) (P.source A) =
    P.direct A 0 + P.rest A - P.penalty A := by
  rw [source,apply_range]
  have h (i : ℕ) : (H.prod E).ev (P.obs A) (pairKet (P.U i) (A.Z i)) =
      P.direct A i - P.extra A i := by
    rw [obs,Device.ev_sub,Device.ev_prod,Device.ev_prod]; rfl
  rw [Finset.sum_congr rfl (fun i _ => h i),Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' (f := P.direct A),add_comm _ (P.direct A 0)]
  rfl

lemma adjoint_action (i : ℕ) :
    (H.prod E).ev (P.obs A)ᴴ (pairKet (P.U i) (A.Z i)) =
      P.back A i - P.lowered A i - P.residual A i := by
  rw [obs,conjTranspose_sub,conjTranspose_kronecker,conjTranspose_kronecker,
    conjTranspose_one,conjTranspose_conjTranspose,Device.ev_sub,Device.ev_prod,Device.ev_prod,
    back,lowered,residual,Device.mix_sub']
  abel

/-- Cancellation occurs as a vector identity, before any norm estimates. -/
theorem adjoint_expansion : (H.prod E).ev (P.obs A)ᴴ (P.source A) = P.back A J - P.errors A := by
  rw [source,apply_range]
  rw [Finset.sum_congr rfl (fun i _ => P.adjoint_action A i),Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  rw [P.cancel A,Finset.sum_range_succ]
  unfold errors
  abel

lemma rest_zero : ⟪(H.prod E).ev 1 (P.target A),P.rest A⟫_ℂ = 0 := by
  rw [target,Device.ev_prod_id,rest,inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [direct,Device.mix_inner,Device.ev_id,A.orth 0 (i+1) (by omega),mul_zero]

lemma leading : ⟪(H.prod E).ev 1 (P.target A),P.direct A 0⟫_ℂ =
    ⟪H.ev 1 P.aim,H.ev P.L (P.U 0)⟫_ℂ := by
  rw [target,Device.ev_prod_id,direct,Device.mix_inner,Device.ev_id,
    ip_one (A.unit 0 (Nat.zero_le _)),mul_one]

lemma direct_norm {i : ℕ} (hi : i ≤ J) : ‖P.direct A i‖ = ‖H.ev P.L (P.U i)‖ := by
  rw [direct,Device.mix_norm,Device.ev_unit,A.unit i hi,mul_one]

end Packet
end GaussianActivation.Excitation
end
