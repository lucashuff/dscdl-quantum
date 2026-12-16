module

public import GaussianActivation.FullTwin

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix Filter
open scoped Topology ENNReal

/-- In vacuum-I units the photon observable is the sum of squared
quadratures less the number of axes, divided by four. Use second symmetric
differences of the characteristic so infinite means cannot be truncated. -/
def photon (X : System) (f : X.V → ℂ) (t : ℝ) : ℂ :=
  ∑ i, ((2 * f 0 - f (X.line i t) - f (X.line i (-t))) / (t:ℂ)^2 - f 0)/4

def HasEnergy (X : System) (f : X.V → ℂ) (z : ℂ) : Prop :=
  Tendsto (photon X f) (𝓝[>] 0) (𝓝 z)

def Within (X : System) {d : ℕ} (f : Fin d → X.V → ℂ) (c : ℝ) : Prop :=
  ∃ z : ℂ, HasEnergy X (fun x => ∑ i, f i x) z ∧ z.re ≤ d * c

variable {X Y Z T : System}

/-- Reparenthesizations of parallel use only. A zero-fold product
carries no modes. Unused slots can always be filled with vacuum. -/
inductive Block (N : Wire X Y) : {U V : System} → Wire U V → ℕ → Prop where
  | zero : Block N Wire.idle 0
  | one : Block N N 1
  | tensor {A B C D : System} {J : Wire A B} {K : Wire C D} {m n : ℕ} :
      Block N J m → Block N K n → Block N (J.prod K) (m+n)

theorem Block.valid {N : Wire X Y} {M : Wire Z T} {n : ℕ} (h : Block N M n) (hv : N.Valid) :
    M.Valid := by
  induction h with
  | zero => exact Wire.idle_valid
  | one => exact hv
  | tensor _ _ ha hb => exact ha.prod hb

theorem idle_twin (t : Bool) : Twin Wire.idle t := by
  let J : Wire System.unit (System.unit.prod (System.unit.twist t)) :=
    ⟨fun _ => (),fun _ => 1⟩
  refine ⟨J,⟨fun _ _ => rfl,continuous_const,continuous_const,rfl,fun _ _ => 1,?_,?_⟩,
    fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  · intro u v
    cases t <;> change (1 : ℂ) * 1 * 1 = 1 * 1 <;> simp
  · intro I _ _
    simpa using psd_rank (fun _ : I => 1)

theorem Block.twin {N : Wire X Y} {M : Wire Z T} {n : ℕ} (h : Block N M n)
    {t : Bool} (hv : Twin N t) : Twin M t := by
  induction h with
  | zero => exact idle_twin t
  | one => exact hv
  | tensor _ _ ha hb => exact ha.prod hb

def Budget (X : System) {d : ℕ} (f : Fin d → X.V → ℂ) : Option ℝ → Prop
  | none => True
  | some c => Within X f c

def QuantumCode (N : Wire X Y) (d : ℕ) (c : Option ℝ) (ε : ℝ) : Prop :=
  ∃ (f : Family X (Fin d)) (R : Decoder Y (Fin d)),
    Normal X f ∧ (∀ i j, f i j 0 = (1 : Mat (Fin d)) i j) ∧
    Budget X (fun i => f i i) c ∧ 1-ε ≤ fidelity (R.output (N.run f))

def PrivateCode (N : Wire X Y) (d : ℕ) (c : Option ℝ) (ε : ℝ) : Prop :=
  ∃ (f : Fin d → X.V → ℂ) (R : Decoder Y (Fin d)),
    (∀ i, Normal X (fun _ _ : Unit => f i)) ∧ (∀ i, f i 0 = 1) ∧
    Budget X f c ∧ Correct N f R ε ∧ Secret N f ε

abbrev Task := ∀ {X Y : System}, Wire X Y → ℕ → Option ℝ → ℝ → Prop

def Rate (game : Task) (N : Wire X Y) (E r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (U V : System) (M : Wire U V) (b d : ℕ),
      Block N M b ∧ b ≤ n ∧ 1 ≤ d ∧ r*n*Real.log 2 ≤ Real.log d ∧ game M d (some (n*E)) ε

def FreeRate (game : Task) (N : Wire X Y) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (U V : System) (M : Wire U V) (b d : ℕ),
      Block N M b ∧ b ≤ n ∧ 1 ≤ d ∧ r*n*Real.log 2 ≤ Real.log d ∧ game M d none ε

def capacity (game : Task) (N : Wire X Y) (E : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r ∧ Rate game N E r}, ENNReal.ofReal (r : ℝ)

abbrev Q (N : Wire X Y) := capacity (@QuantumCode) N
abbrev P (N : Wire X Y) := capacity (@PrivateCode) N

theorem capacity_pos {game : Task} {N : Wire X Y} {E : ℝ} :
    0 < capacity game N E ↔ ∃ r, 0 < r ∧ Rate game N E r := by
  rw [capacity,lt_iSup_iff]
  constructor
  · rintro ⟨⟨r,h⟩,_⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h,h'⟩
    exact ⟨⟨r,h,h'⟩,ENNReal.ofReal_pos.mpr h⟩

end GaussianActivation.Boson

namespace GaussianActivation.Boson
open Filter
open scoped ENNReal
variable {X Y : System} {N : Wire X Y} {t : Bool}

lemma positive_dimension {d n : ℕ} {r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hs : r*n*Real.log 2 ≤ Real.log d) : 2 ≤ d := by
  have hp : 0 < Real.log (d:ℝ) := lt_of_lt_of_le
    (mul_pos (by positivity) (Real.log_pos (by norm_num))) hs
  by_contra! h
  exact hp.not_ge (Real.log_nonpos (by positivity) (by exact_mod_cast (show d ≤ 1 by omega)))

theorem Twin.no_transmission (h : Twin N t) (hv : N.Valid) {d : ℕ} (hd : 2 ≤ d) (c : Option ℝ) :
    ¬QuantumCode N d c (1/16) := by
  rintro ⟨f,R,hf,hu,_,hf'⟩
  have hq := h.fidelity_bound hv hf hu R (by simpa using hd)
  linarith

theorem Twin.no_secret (h : Twin N t) (hv : N.Valid) {d : ℕ} (hd : 2 ≤ d) (c : Option ℝ) :
    ¬PrivateCode N d c (1/16) := by
  rintro ⟨f,R,_,hu,_,hc,hs⟩
  rcases h.privacy_bound hv f R hu hc hs with hp|hp
  · linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  · omega

def Obstructed (N : Wire X Y) (game : Task) := ∀ {r : ℝ}, 0 < r → ¬ FreeRate game N r

lemma no_rate {game : Task}
    (hh : ∀ {U V : System} {M : Wire U V} {b d : ℕ},
      Block N M b → 2 ≤ d → ∀ c, ¬ game M d c (1/16)) :
    Obstructed N game ∧ ∀ E, capacity game N E = 0 := by
  constructor
  · intro r hr h
    obtain ⟨n,hn,U,V,M,b,d,hb,_,_,hd,hg⟩ :=
      ((eventually_gt_atTop 0).and (h (1/16) (by norm_num))).exists
    exact hh hb (positive_dimension hn hr hd) _ hg
  intro E
  by_contra he
  obtain ⟨r,hr,h⟩ := capacity_pos.mp (pos_iff_ne_zero.mpr he)
  obtain ⟨n,hn,U,V,M,b,d,hb,_,_,hd,hg⟩ :=
    ((eventually_gt_atTop 0).and (h (1/16) (by norm_num))).exists
  exact hh hb (positive_dimension hn hr hd) _ hg

/-- Uniform obstruction at all budgets and even for codes without finite
second moments. The encoder and decoder are joint across the entire block. -/
theorem Twin.zero (h : Twin N t) (hv : N.Valid) :
    (Obstructed N (@QuantumCode) ∧ ∀ E, Q N E = 0) ∧
    (Obstructed N (@PrivateCode) ∧ ∀ E, P N E = 0) :=
  ⟨no_rate (fun hB hd => (hB.twin h).no_transmission (hB.valid hv) hd),
   no_rate (fun hB hd => (hB.twin h).no_secret (hB.valid hv) hd)⟩

end GaussianActivation.Boson
end
