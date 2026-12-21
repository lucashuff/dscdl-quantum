module

public import GaussianActivationFull.BitIntervals

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Oscillator
variable {T : Triad} {W : Cross Three}

structure OutputPair (κ η : ℝ) (W : Cross Three) : Prop where
  recov : Covers (output (received κ η) (middle κ η) W) (omega Three)
  encov : Covers (output (middle κ η) (reflected κ η) W) (omega Three)

lemma pair_cov (hk : 0 < κ) (h : 0 < η) (h' : η < 1) (hw : Covers W (omega Three)) :
    OutputPair κ η W :=
  ⟨output_cover (M := (device κ η).M) (combined hk h h').receiver hw,
    output_cover (combined hk h h').env hw⟩

def difference (g : OutputPair κ η W) := spectralEntropy g.recov - spectralEntropy g.encov

lemma same_entropy {W V : Cross Three} (hw : Covers W (omega Three))
    (hv : Covers V (omega Three)) (e : W = V) : spectralEntropy hw = spectralEntropy hv := by
  subst V
  rfl

theorem computed (hk : 0 < κ) (h : 0 < η) (h' : η < 1) (hw : Covers W (omega Three))
    {ρ : Trace chart.Space} (hρ : HasGaussian chart W 0 ρ)
    {L : Channel chart.Space chart.Space} (hl : Acts chart chart (device κ η) L) :
    Information L ρ (difference (pair_cov hk h h' hw)) := by
  let p := combined hk h h'
  have hi := p.dil.physical chart chart chart chart hw hl hρ
  have he : p.dil.environment W = output (middle κ η) (reflected κ η) W := by
    rw [Dilation.environment,p.ports.1,p.ports.2]
  rw [Dilation.info,same_entropy (p.dil.ec hw) (pair_cov hk h h' hw).encov he] at hi
  exact hi

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Oscillator
variable {T : Triad} {W : Cross Three}

structure Parameters (e : Example) : Prop where
  kp : 0 < (e.k:ℝ)
  lp : 0 < (e.l:ℝ)
  lu : (e.l:ℝ) < 1
  sp : 0 ≤ (e.s:ℝ)
  std : (e.s:ℝ)^2 = 1-(e.l:ℝ)^2
  thermal : 1 ≤ (e.r:ℝ)

lemma locate {D : Data} {M Z : Three →ₗ[ℝ] Three} {e : Example} {f : Bool} {b : Row}
    (g : UnitGain D M Z) (h : D = e.data f) (p : Parameters e) (c : Checked e f b)
    (hw : Covers (output M Z (exampleInput (basisAt p.lp p.lu) e.r)) (omega Three)) :
    Isolated hw b.left := by
  have hh : (Real.sqrt (e.l:ℝ))^2 = (e.l:ℝ) := Real.sq_sqrt p.lp.le
  have hd : (Real.sqrt (1+(e.l:ℝ)))⁻¹ ^ 2 * (1+(e.l:ℝ)) = 1 := by
    rw [inv_pow,Real.sq_sqrt (by linarith [p.lp]),inv_mul_cancel₀ (by linarith [p.lp])]
  have he : basisAt p.lp p.lu = triad p.std hh hd := by
    unfold basisAt
    congr 1
    exact (Real.sqrt_eq_iff_mul_self_eq (by nlinarith [p.lp,p.lu]) p.sp).mpr
      (by rw [← pow_two,p.std])
  revert hw
  rw [he]
  intro hw
  have H : ∀ t, even (e.data f) e.l e.s e.r t =
      ((D.a^2+D.b^2)*D.k)^2 * discriminant hw t := by
    intro t
    rw [← h]
    exact example_det g p.thermal p.std hh hd hw t
  exact isolate hw H c.ord c.roots

def VerifiedExample (κ l r photons lo hi : ℝ) :=
  ∃ (hl : 0 < l) (hu : l < 1) (L : Channel chart.Space chart.Space)
      (ρ : Trace chart.Space) (s : ℝ),
    Acts chart chart (device κ (1/2)) L ∧ HasGaussian chart (exampleInput (basisAt hl hu) r) 0 ρ ∧
    chart.Mean ρ photons ∧ Information L ρ s ∧ lo < s / Real.log 2 ∧ s / Real.log 2 < hi

theorem checked_table {e : Example} {a b : Row} {u v : ℚ} (p : Parameters e)
    (ha : Checked e false a) (hb : Checked e true b) (hbits : WithinBits a b u v) :
    VerifiedExample e.k e.l e.r ((e.r:ℝ)-3/2+1/(2*e.r)) u v := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hu : (1:ℝ)/2 < 1 := by norm_num
  let T := basisAt p.lp p.lu
  have hw := input_physical T (zero_lt_one.trans_le p.thermal) (thermal_parameter p.thermal)
  have g := pair_cov p.kp hp hu hw
  obtain ⟨L,hl,_⟩ := physical_device p.kp hp hu
  obtain ⟨ρ,⟨hρ,hm⟩,_⟩ := example_state T p.thermal
  have hi := computed p.kp hp hu hw hρ hl
  have ia := locate (receiver_gain p.kp hp hu) rfl p ha g.recov
  have ib := locate (other_gain p.kp hp hu) rfl p hb g.encov
  exact ⟨p.lp,p.lu,L,ρ,_,hl,hρ,hm,hi,hbits.evaluate ha.ord hb.ord ia ib⟩

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Oscillator
variable {T : Triad} {W : Cross Three}

theorem half_loss_first : VerifiedExample (1/2) (3/5) 4 2.625 0.05154 0.05156 := by
  have h := checked_table (e := ex1) (by constructor <;> norm_num [ex1])
    rec1_ok env1_ok ex1_bits
  norm_num [ex1] at h ⊢
  exact h

theorem half_loss_second : VerifiedExample (1/2) (20/29) 8 6.5625 0.09068 0.09069 := by
  have h := checked_table (e := ex2) (by constructor <;> norm_num [ex2])
    rec2_ok env2_ok ex2_bits
  norm_num [ex2] at h ⊢
  exact h

theorem half_loss_original : VerifiedExample 1 (7/25) 8 6.5625 0.02231 0.02233 := by
  have h := checked_table (e := ex3) (by constructor <;> norm_num [ex3])
    rec3_ok env3_ok ex3_bits
  norm_num [ex3] at h ⊢
  exact h

end GaussianActivation.Loss

end
