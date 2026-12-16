module

public import GaussianActivation.ExactShift

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Matrix Face Filter Topology
open scoped InnerProductSpace ComplexConjugate

/-- X is sampleX (2κθ) p in the two-level coordinate convention.
    The common packet displacement is RX/κ. -/
def move (κ θ p : ℝ) : Point := (p/κ,-θ*p)
def angle (κ θ : ℝ) := 2*κ*θ
def lambda (κ θ p d : ℝ) := sq (move κ θ p) - d

theorem geometry {κ : ℝ} (hk : 0 < κ) (θ p : ℝ) :
    let g := move κ θ p
    let x := sampleX (angle κ θ) p
    g = κ⁻¹ • rot x ∧ κ • rot g = -x ∧ dotR g (κ • rot (aim p)) = p^2 ∧
      dotR g x = 0 ∧ sq x = (1+θ^2*κ^2)*p^2 := by
  simp [move,angle,sampleX,aim,rot,dotR,sq,Prod.ext_iff]
  repeat' first | constructor | (field_simp; done) | (field_simp; ring)

def bankCost (κ θ p d : ℝ) (s : ℝ × Point) (o : Offset) :=
  let g := move κ θ p
  raw (lambda κ θ p d) g (s.1⁻¹ • act s.2 g)
    (sampleX (angle κ θ) p + o.1) (s.1⁻¹ • (sampleY s.2 (angle κ θ) p + o.2))

def cost (κ θ p d : ℝ) (s : ℝ × Point) (o : Offset) (i : ℕ) (t : Face) :=
  normal s.1 (angle κ θ) p + bankCost κ θ p d s o i t

def rise (κ θ p : ℝ) := θ^2*κ^2*p^2
def miss (κ θ p : ℝ) := (1-θ)^2*κ^2*p^2

def table (κ θ p d : ℝ) (i : ℕ) : Face → ℝ
  | left => rise κ θ p - i*(2*p^2+d)
  | right => -p^2 + d - i*(2*p^2+d)
  | leftAdj => miss κ θ p - i*d
  | rightAdj => miss κ θ p + (1-(i:ℝ))*d

set_option maxHeartbeats 850000 in
theorem table_identity {κ : ℝ} (hk : 0 < κ) (θ p d : ℝ) (i : ℕ) (t : Face) :
    cost κ θ p d (edge κ) 0 i t = table κ θ p d i t := by
  cases t <;> simp [cost,bankCost,normal,raw,rateAt,positionAt,table,miss,rise,
    edge,move,angle,lambda,sq,dotR,sampleY,sampleX,aim,act,rot] <;> field_simp <;> ring

set_option maxHeartbeats 750000 in
theorem table_continuous (κ θ p d : ℝ) (i : ℕ) (t : Face) :
    ContinuousAt (fun u : (ℝ × Point) × Offset =>
      cost κ θ p d u.1 u.2 i t) (edge κ,0) := by
  have hz : (edge κ).1 ≠ 0 := one_ne_zero
  have h₁ : 1 + (edge κ).1 ≠ 0 := by norm_num [edge]
  cases t <;>
    simp only [cost,bankCost,normal,raw,rateAt,sq,dotR,sampleY,act,rot,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> fun_prop

theorem table_near {κ : ℝ} (hk : 0 < κ) (θ p d : ℝ) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (edge κ), ∀ᶠ o in 𝓝 (0:Offset),
      ∀ i ≤ J, ∀ t, cost κ θ p d s o i t < table κ θ p d i t + ε := by
  have h (i : ℕ) (t : Face) : ∀ᶠ u in 𝓝 (edge κ,(0:Offset)),
      cost κ θ p d u.1 u.2 i t < table κ θ p d i t + ε :=
    (table_continuous κ θ p d i t).eventually
      (gt_mem_nhds (by simp only [table_identity hk]; exact lt_add_of_pos_right _ hε))
  have hf : ∀ᶠ u in 𝓝 (edge κ,(0:Offset)), ∀ i : Fin (J+1),
      ∀ t, cost κ θ p d u.1 u.2 i t < table κ θ p d i t + ε := by
    rw [eventually_all]
    intro i
    filter_upwards [h i left,h i right,h i leftAdj,h i rightAdj] with u h1 h2 h3 h4 t
    cases t <;> assumption
  apply Eventually.curry_nhds (p := fun u =>
    ∀ i ≤ J, ∀ t, cost κ θ p d u.1 u.2 i t < table κ θ p d i t + ε)
  filter_upwards [hf] with u hu i hi t
  exact hu ⟨i,by omega⟩ t

/-- Choose one strictly positive width for all levels and both filters.
The finite offset list is quantified after that choice. -/
theorem common_width {κ : ℝ} (hk : 0 < κ) (θ p d : ℝ) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ {I : Type} [Finite I] (o : I → Offset),
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ j, ∀ i ≤ J, ∀ t,
        cost κ θ p d (setting κ w) (smallOffset (z κ w) (o j) n) i t <
          table κ θ p d i t + ε := by
  obtain ⟨w,hw,ho⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w)
    ((squeezing_limit κ).eventually (table_near hk θ p d J hε))).exists
  refine ⟨w,hw,?_⟩
  intro I _ o
  obtain ⟨hz,hu⟩ := z_range hk hw
  apply (eventually_gt_atTop 0).and
  rw [eventually_all]
  exact fun j => (offsets_vanish hz hu (o j)).eventually ho

end GaussianActivation.Strength
end
