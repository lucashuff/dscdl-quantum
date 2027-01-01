module
public import FTQCParallel.Instruments.Physical

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open scoped Classical BigOperators ComplexConjugate ComplexOrder
open Matrix Finset FTQC.Outputs

variable {n q r : ℕ} {A B H W : Type} [Fintype A] [Fintype B] [Fintype H] [Fintype W]

/-- Local action in the matrix convention of the physical library. -/
def placed (s : Ports n r) (K : Block q r) : Mat (Board n q) :=
  Matrix.of fun y x => if sameOff s y x then K (view s y) (view s x) else 0

omit [Fintype A] in
theorem gram (u : A → H → ℂ) : density u = Matrix.of u * (Matrix.of u)ᴴ := by
  ext i j
  simp [density, Outputs.pure, Matrix.sum_apply, Matrix.mul_apply]

omit [Fintype B] in
theorem transformed (K : Op B A) (v : A → H → ℂ) :
    density (fun i h => ∑ j, K i j * v j h) = FTQC.act K (density v) := by
  have eq : Matrix.of (fun i h => ∑ j, K i j * v j h) = K * Matrix.of v := rfl
  rw [gram, eq, gram, act_apply, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem local_action (s : Ports n r) (K : Block q r) (v : Ket n q H) :
    density (act s K v) = FTQC.act (placed s K) (density v) := by
  rw [← transformed]
  congr 1
  funext y h
  simp [act, placed, ite_mul]

theorem coin_action (c : ℝ) (v : Ket n q H) :
    density (c • v) = ((c:ℂ)^2) • density v := by
  ext i j
  simp only [density, Matrix.sum_apply, Outputs.pure, of_apply, Pi.smul_apply,
    Complex.real_smul, map_mul, Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro h _
  ring

/-- Coarse evolution. Sum hidden alternatives before applying the
continuation, which depends only on the reported outcome. -/
def process : Plan n q r → Process (Board n q) (Board n q)
  | .accept => LinearMap.id
  | .reject => 0
  | .coin _ c t => ∑ i, ((c i : ℂ)^2) • process (t i)
  | .op s _ _ K t => ∑ i, (process (t i)).comp (kraus (fun j => placed s (K i j)))

theorem coarse (P : Plan n q r) (v : Ket n q H) :
    process P (density v) = Plan.evaluate density P v := by
  induction P generalizing v with
  | accept => rfl
  | reject => rfl
  | coin m c t ih =>
    simp only [process, LinearMap.sum_apply, LinearMap.smul_apply, Plan.evaluate,
      ← ih, coin_action, map_smul]
  | op s m k K t ih =>
    simp only [process, LinearMap.sum_apply, LinearMap.comp_apply, kraus_apply,
      map_sum, Plan.evaluate, ← ih, local_action]

theorem refine_density (P : Plan n q r) (v : Ket n q H) :
    process P (density v) = ∑ i, density (P.branch v i) := by
  rw [coarse, Plan.refine_sum]

/-- A fixed output channel. Private labels of the source and the channel
become hidden indices, never reports or control inputs. -/
def decode (D : Channel (Board n q) W) : Readout n q H W (D.index × H) where
  toFun u w j := ∑ x, D.K j.1 w x * u x j.2
  map_add' := by
    intro u v
    funext w j
    simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro c v
    funext w j
    simp [Complex.real_smul, mul_sum, mul_left_comm]

theorem decoded (D : Channel (Board n q) W) (v : Ket n q H) :
    density (decode D v) = D.run (density v) := by
  rw [Channel.run, kraus_apply]
  simp_rw [← transformed]
  rw [density, Fintype.sum_prod_type]
  rfl

theorem reported (D : Channel (Board n q) W) (P : Plan n q r) (v : Ket n q H) :
    D.run (process P (density v)) = ∑ i, density (output v (decode D) P i) := by
  rw [refine_density, map_sum]
  simp_rw [output, decoded]


def accepted (D : Channel (Board n q) W) (P : Plan n q r) (ρ : Mat (Board n q)) :=
  D.run (process P ρ)

def conditioned (σ : Mat W) := (σ.trace)⁻¹ • σ

theorem probability (D : Channel (Board n q) W) (P : Plan n q r) (v : Ket n q H) :
    (accepted D P (density v)).trace = ((∑ i, weights v (decode D) P i : ℝ) : ℂ) := by
  simp [accepted, reported, Matrix.trace_sum, trace_density, weights]

theorem conditional (D : Channel (Board n q) W) (P : Plan n q r) (v : Ket n q H) :
    conditioned (accepted D P (density v)) = mix (output v (decode D) P) := by
  rw [conditioned, probability, accepted, reported, mix, Complex.ofReal_inv]
  rfl

/-- One purification of the fixed mixed source works simultaneously for all
request-specific trees. Its hidden basis is never given to the controller. -/
theorem mixed_input {ρ : Mat (Board n q)} (pos : ρ.PosSemidef) (unit : ρ.trace = 1)
    (D : Channel (Board n q) W) (r : ℕ) :
    ∃ v : Ket n q (Board n q), Outputs.weight v = 1 ∧ density v = ρ ∧
      ∀ P : Plan n q r,
        (accepted D P ρ).trace.re = ∑ i, weights v (decode D) P i ∧
        conditioned (accepted D P ρ) = mix (output v (decode D) P) := by
  obtain ⟨v,hv,rfl⟩ := purify pos unit
  exact ⟨v,hv,rfl,fun P => ⟨by rw [probability, Complex.ofReal_re],conditional D P v⟩⟩

end FTQC.Instruments
end

