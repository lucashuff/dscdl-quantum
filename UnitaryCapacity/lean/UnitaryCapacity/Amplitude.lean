module

public import UnitaryCapacity.Choi
public import UnitaryCapacity.Optimization

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Qubit amplitude damping. The parameter is the probability of
decay, so the surviving population has coefficient 1-p. -/
namespace UnitaryCapacity.Amplitude
open Operators Channel Spectral Stationary Optimization
open scoped ComplexOrder

abbrev Bit := Fin 2
abbrev Sq := Matrix Bit Bit ℂ

def block (a b c d : ℂ) : Sq :=
  Matrix.of fun i j => if i=0 then if j=0 then a else b else if j=0 then c else d

def K (p : ℝ) (i : Bit) : Sq :=
  if i=0 then block 1 0 0 (Real.sqrt (1-p)) else block 0 (Real.sqrt p) 0 0

def state (r : ℝ) : Sq := diagR fun i => if i=0 then 1-r else r
def H (r : ℝ) := -((1-r)*Real.log (1-r)+r*Real.log r)
def Z : Sq := block 1 0 0 (-1)

theorem norm_sq {p : ℝ} (hp : 0 ≤ p) : (Real.sqrt p:ℂ)^2=p := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt hp]

theorem receiver {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (X : Sq) :
    recv (K p) X=block (X 0 0+p*X 1 1)
      ((Real.sqrt (1-p):ℂ)*X 0 1) ((Real.sqrt (1-p):ℂ)*X 1 0) ((1-(p:ℂ))*X 1 1) := by
  have ha := norm_sq hp
  have hb := norm_sq (sub_nonneg.mpr hq)
  rw [Complex.ofReal_sub,Complex.ofReal_one] at hb
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K,recv,block,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def]
  all_goals
    first | ring1 | linear_combination (X 1 1)*ha | linear_combination (X 1 1)*hb

theorem complement {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (X : Sq) :
    env (K p) X=recv (K (1-p)) X := by
  have ha := norm_sq hp
  have hb := norm_sq (sub_nonneg.mpr hq)
  rw [Complex.ofReal_sub,Complex.ofReal_one] at hb
  rw [receiver (sub_nonneg.mpr hq) (sub_le_self _ hp),sub_sub_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K,env,joint,block,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.star_def]
  all_goals
    first | ring1 | linear_combination (X 1 1)*ha | linear_combination (X 1 1)*hb

theorem tp {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) : ∑ i,(K p i)ᴴ*K p i=1 := by
  apply Choi.trace_preserving
  intro X
  rw [receiver hp hq]
  norm_num [Matrix.trace,Matrix.diag,block,Fin.sum_univ_two]
  ring

theorem normalized (r : ℝ) : (state r).trace=1 := by
  norm_num [state,diagR,Matrix.trace,Matrix.diag,Fin.sum_univ_two]

theorem valid {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) : (state r).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  apply Complex.zero_le_real.mpr
  dsimp only
  split <;> linarith

theorem faithful {r : ℝ} (hr : 0 < r) (hs : r < 1) : (state r).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  apply Complex.zero_lt_real.mpr
  dsimp only
  split <;> linarith

theorem acts {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (r : ℝ) :
    recv (K p) (state r)=state ((1-p)*r) := by
  rw [receiver hp hq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [state,diagR,block]
  ring

theorem other {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (r : ℝ) :
    env (K p) (state r)=state (p*r) := by
  rw [complement hp hq,acts (sub_nonneg.mpr hq) (sub_le_self _ hp),sub_sub_cancel]

theorem binary (r : ℝ) : entropy (state r)=H r := by
  rw [state,entropy_diagonal,Fin.sum_univ_two]
  simp [H]

theorem value {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (r : ℝ) :
    coherent (K p) (state r)=H ((1-p)*r)-H (p*r) := by
  rw [coherent,acts hp hq,other hp hq,binary,binary]

theorem sign_adj : Zᴴ=Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z,block]

theorem sign_unit : Z*Z=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Z,block,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem sign_action (X : Sq) :
    Z*X*Zᴴ=block (X 0 0) (-X 0 1) (-X 1 0) (X 1 1) := by
  rw [sign_adj]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z,block,Matrix.mul_apply,Fin.sum_univ_two]

theorem phase {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (X : Sq) :
    recv (K p) (Z*X*Zᴴ)=Z*recv (K p) X*Zᴴ := by
  rw [receiver hp hq,receiver hp hq,sign_action,sign_action]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [block]

theorem diagonal {θ : Sq} (hθ : θ.PosDef) (ht : θ.trace=1)
    (hz : Z*θ*Zᴴ=θ) : ∃ r : ℝ,0 < r ∧ r < 1 ∧ θ=state r := by
  rw [sign_action] at hz
  have hx : -θ 0 1=θ 0 1 := congrArg (fun M : Sq => M 0 1) hz
  have hy : -θ 1 0=θ 1 0 := congrArg (fun M : Sq => M 1 0) hz
  have ha : θ 0 1=0 := by linear_combination (-1/2:ℂ)*hx
  have hb : θ 1 0=0 := by linear_combination (-1/2:ℂ)*hy
  have h₀ : 0 < θ 0 0 := hθ.diag_pos
  have h₁ : 0 < θ 1 1 := hθ.diag_pos
  have ht' : θ 0 0+θ 1 1=1 := by simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_two] using ht
  have htr := congrArg Complex.re ht'
  rw [Complex.add_re,Complex.one_re] at htr
  have he : ((θ 1 1).re:ℂ)=θ 1 1 := by
    apply Complex.ext <;> simp [(Complex.nonneg_iff.mp h₁.le).2]
  refine ⟨(θ 1 1).re,(Complex.pos_iff.mp h₁).1,by linarith [(Complex.pos_iff.mp h₀).1],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [state,diagR,ha,hb,he]
  linear_combination ht'

theorem half : state (1/2)=Optimization.uniform Bit := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [state,diagR,Optimization.uniform,Bit,Matrix.one_apply]

end UnitaryCapacity.Amplitude

