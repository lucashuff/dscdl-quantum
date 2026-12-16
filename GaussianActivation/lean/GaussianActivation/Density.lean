module

public import GaussianActivation.Gain

@[expose] public section
noncomputable section
namespace GaussianActivation.Fock
open Filter Topology
open scoped InnerProductSpace

/-- Uniqueness of a real power series from positive real arguments.
Only absolute convergence at one and the stated sums are used. -/
theorem vanish {a : ℕ → ℝ} (h : ∀ x : ℝ, 0 < x → HasSum (fun i => a i*x^i) 0) :
    ∀ i, a i = 0 := by
  have hsum : Summable a := by simpa using (h 1 one_pos).summable
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨M,hM⟩ := (hsum.norm.comp_injective (i := fun k => k+(n+1))
      (fun _ _ hh => Nat.add_right_cancel hh))
    have ht : Tendsto (fun x : ℝ => x*M) (𝓝[>] 0) (𝓝 0) := by
      have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_mul] using hx.mul_const M
    suffices ‖a n‖ ≤ 0 by exact norm_le_zero_iff.mp this
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hu
    change 0 < x at hx
    change x < 1 at hu
    have htail := (hasSum_nat_add_iff' (n+1)).mpr (h x hx)
    rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun k hk => by
      rw [ih k (Finset.mem_range.mp hk),zero_mul]),zero_add,zero_sub] at htail
    have hm := htail.norm_le_of_bounded (hM.mul_left (x^n*x)) (by
      intro i
      simp only [Function.comp_apply,norm_mul,Real.norm_eq_abs,abs_pow,abs_of_pos hx]
      rw [pow_add,pow_succ,mul_comm (|a _|),mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hx.le hu.le))
    rw [norm_neg,norm_mul,Real.norm_of_nonneg (pow_nonneg hx.le n),mul_comm ‖a n‖,mul_assoc] at hm
    exact le_of_mul_le_mul_left hm (pow_pos hx n)

/-- This separation property tensors directly by unconditional summation.
A single strictly nonzero member recovers the inner fiber sums. -/
structure Total {X I : Type} (f : X → I → ℝ) : Prop where
  nonzero : ∃ x, ∀ i, f x i ≠ 0
  separates : ∀ d : I → ℝ, (∀ x, HasSum (fun i => d i * f x i) 0) → ∀ i, d i = 0

def tensor {X Y I J : Type} (f : X → I → ℝ) (g : Y → J → ℝ)
    (x : X × Y) (i : I × J) := f x.1 i.1 * g x.2 i.2

theorem Total.prod {X Y I J : Type} {f : X → I → ℝ} {g : Y → J → ℝ}
    (hf : Total f) (hg : Total g) : Total (tensor f g) := by
  obtain ⟨x₀,hx⟩ := hf.nonzero
  obtain ⟨y₀,hy⟩ := hg.nonzero
  refine ⟨⟨(x₀,y₀),fun i => mul_ne_zero (hx i.1) (hy i.2)⟩,?_⟩
  rintro d h ⟨i,j⟩
  refine hg.separates (fun j => d (i,j)) ?_ j
  intro y
  let u := fun i j => d (i,j) * g y j
  have hs (k) : Summable (u k) := by
    have hc := ((h (x₀,y)).summable.prod_factor k).mul_right (f x₀ k)⁻¹
    apply hc.congr
    intro l
    change d (k,l) * (f x₀ k * g y l) * _ = d (k,l) * g y l
    field_simp [hx k]
  have hz : ∀ k, (∑' j, u k j) = 0 := by
    apply hf.separates
    intro x
    apply (h (x,y)).prod_fiberwise
    intro k
    convert (hs k).hasSum.mul_right (f x k) using 1
    funext l
    change d (k,l) * (f x k * g y l) = d (k,l) * g y l * f x k
    ring
  exact (hz i) ▸ (hs i).hasSum

end GaussianActivation.Fock

namespace GaussianActivation.Fock
open Fixed
open scoped InnerProductSpace

def atom (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-x^2/2) * (x^n / Real.sqrt n.factorial)
def pair : Point → ℕ × ℕ → ℝ := tensor atom atom
abbrev Index := (ℕ × ℕ) × (ℕ × ℕ)
def probe : Offset → Index → ℝ := tensor pair pair

theorem total_atom : Total atom := by
  constructor
  · exact ⟨1,fun n => by unfold atom; positivity⟩
  intro d h
  let a := fun n => d n / Real.sqrt n.factorial
  have hz : ∀ x : ℝ, 0 < x → HasSum (fun i => a i * x^i) 0 := by
    intro x _
    have hh := (h x).mul_right (Real.exp (-x^2/2))⁻¹
    rw [zero_mul] at hh
    convert hh using 1
    funext i
    unfold a atom
    field_simp
  intro i
  have hh : d i / Real.sqrt i.factorial = 0 := vanish hz i
  exact (div_eq_zero_iff.mp hh).resolve_right (by positivity)

theorem total_probe : Total probe :=
  (total_atom.prod total_atom).prod (total_atom.prod total_atom)

lemma prod_sum {I J : Type} {f : I → ℝ} {g : J → ℝ} {s t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun i : I × J => f i.1 * g i.2) (s*t) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

lemma exponential_sum (x : ℝ) :
    HasSum (fun n : ℕ => x^n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma atom_sum (x y z : ℝ) :
    HasSum (fun n : ℕ => z^n * (atom x n * atom y n))
      (Real.exp ((-x^2-y^2)/2+z*x*y)) := by
  rw [Real.exp_add,show (-x^2-y^2)/2 = -x^2/2 + -y^2/2 by ring,Real.exp_add]
  convert (exponential_sum (z*x*y)).mul_left (Real.exp (-x^2/2)*Real.exp (-y^2/2)) using 1
  funext n
  unfold atom
  rw [mul_pow,mul_pow,← mul_mul_mul_comm (Real.exp _) (Real.exp _)]
  have hf : Real.sqrt (n.factorial : ℝ) ^ 2 = n.factorial := Real.sq_sqrt (by positivity)
  field_simp
  ring_nf
  all_goals rw [hf]

lemma pair_sum (x y : Point) (z : ℝ) :
    HasSum (fun i : ℕ × ℕ => z^(i.1+i.2) * (pair x i * pair y i))
      (Real.exp ((-sq x-sq y)/2+z*dotR x y)) := by
  convert prod_sum (atom_sum x.1 y.1 z) (atom_sum x.2 y.2 z) using 1
  · funext i
    simp only [pair,tensor,pow_add]
    ring
  · rw [← Real.exp_add]
    congr 1
    unfold sq dotR
    ring

lemma pair_coherent (x y : Point) :
    HasSum (fun i => pair x i * pair y i) (coherent x y) := by
  have h := pair_sum x y 1
  simp only [one_pow,one_mul] at h
  rw [coherent,show -sq (x-y)/2 = (-sq x-sq y)/2+dotR x y by
    simp only [sq,dotR,Prod.fst_sub,Prod.snd_sub]; ring]
  exact h

lemma probe_gram (o p : Offset) :
    HasSum (fun i => probe o i * probe p i) (kernel o p) := by
  unfold kernel
  convert prod_sum (pair_coherent o.1 p.1) (pair_coherent o.2 p.2) using 1
  funext i
  exact mul_mul_mul_comm _ _ _ _

end GaussianActivation.Fock

namespace GaussianActivation.Fock
open Fixed
open scoped InnerProductSpace

/-- Normalized two-pair Schmidt vector. This is a square summable real
vector at every fixed width, including widths arbitrarily close to zero. -/
def bell (z : ℝ) (i : Index) :=
  if i.1 = i.2 then q0 z * z^(i.1.1+i.1.2) else 0

lemma on_diagonal {f : Index → ℝ} {s : ℝ} (h : ∀ i, i.1 ≠ i.2 → f i = 0)
    (g : HasSum (fun i => f (i,i)) s) : HasSum f s := by
  have hi : Function.Injective (fun i : ℕ × ℕ => (i,i)) :=
    fun _ _ e => congrArg Prod.fst e
  apply (hi.hasSum_iff ?_).mp g
  intro i hn
  exact h i (fun e => hn ⟨i.1,Prod.ext rfl e⟩)

theorem bell_unit {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    HasSum (fun i => bell z i * bell z i) 1 := by
  have hq : 0 < 1-z^2 := sq_gap hz hu
  have hs := hasSum_geometric_of_lt_one (sq_nonneg z) (by linarith : z^2 < 1)
  apply on_diagonal (fun i hi => by simp [bell,hi])
  convert (prod_sum hs hs).mul_left ((q0 z)^2) using 1
  · funext i
    simp only [bell,ite_true,pow_add,← pow_mul,mul_comm 2]
    ring
  · unfold q0
    field_simp

theorem bell_hit (z : ℝ) (o : Offset) :
    HasSum (fun i => bell z i * probe o i) (hit z o) := by
  apply on_diagonal (fun i hi => by simp [bell,hi])
  convert (pair_sum o.1 o.2 z).mul_left (q0 z) using 1
  · funext i
    simp only [bell,ite_true,probe,tensor,mul_assoc]
  · rw [hit,amp,coherent,mul_assoc,← Real.exp_add]
    congr 2
    simp only [q0,sq,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,dotR]
    ring

abbrev Space := lp (fun _ : Index => ℝ) 2

def vector (f : Index → ℝ) {s : ℝ} (h : HasSum (fun i => f i * f i) s) : Space := by
  refine ⟨f,(memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr ?_⟩
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofNat,Real.rpow_two,sq_abs,← pow_two] using h.summable

lemma ip_sum (v w : Space) :
    HasSum (fun i => v i * w i) ⟪v,w⟫_ℝ := by
  simpa only [RCLike.inner_apply,conj_trivial,mul_comm] using lp.hasSum_inner (𝕜 := ℝ) v w

def ket (o : Offset) := vector (probe o) (probe_gram o o)
def state {z : ℝ} (hz : 0 < z) (hu : z < 1) := vector (bell z) (bell_unit hz hu)

lemma ket_inner (o p : Offset) : ⟪ket o,ket p⟫_ℝ = kernel o p :=
  (ip_sum (ket o) (ket p)).unique (probe_gram o p)

lemma state_inner {z : ℝ} (hz : 0 < z) (hu : z < 1) (o : Offset) :
    ⟪state hz hu,ket o⟫_ℝ = hit z o :=
  (ip_sum (state hz hu) (ket o)).unique (bell_hit z o)

lemma state_norm {z : ℝ} (hz : 0 < z) (hu : z < 1) : ‖state hz hu‖ = 1 := by
  have h := (ip_sum (state hz hu) (state hz hu)).unique (bell_unit hz hu)
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (state hz hu)]

theorem dense : (Submodule.span ℝ (Set.range ket)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply bot_unique
  intro v hv
  rw [Submodule.mem_bot]
  apply lp.ext
  funext i
  refine total_probe.separates (fun j => v j) ?_ i
  intro o
  have hh := (Submodule.mem_orthogonal' _ _).mp hv (ket o)
    (Submodule.subset_span (Set.mem_range_self o))
  rw [← hh]
  exact ip_sum v (ket o)

end GaussianActivation.Fock

namespace GaussianActivation.Fock
open Fixed
open scoped InnerProductSpace

lemma finite_span {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} {f : X → V} {v : V} (h : v ∈ Submodule.span ℝ (Set.range f)) :
    ∃ (I : Type) (_ : Fintype I) (o : I → X) (c : I → ℝ),
      ∑ i, c i • f (o i) = v := by
  classical
  obtain ⟨d,hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨↥d.support,inferInstance,Subtype.val,fun i => d i.val,?_⟩
  exact (Finset.sum_attach d.support (fun i => d i • f i)).trans hd

lemma square_norm {I : Type} [Fintype I] (o : I → Offset) (c : I → ℝ) :
    square o c = ‖∑ i, c i • ket (o i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner,square]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left,inner_smul_right,ket_inner,mul_assoc]

theorem approximation (z : ℝ) (hz : 0 < z) (hu : z < 1) :
    ∃ (I : Type) (_ : Fintype I) (o : I → Offset) (c : I → ℝ),
      19/20 ≤ ∑ i, c i * hit z (o i) ∧ square o c ≤ (21/20)^2 := by
  let v := state hz hu
  have hv : ‖v‖ = 1 := state_norm hz hu
  have h : v ∈ closure (Submodule.span ℝ (Set.range ket) : Set Space) := by
    change v ∈ (Submodule.span ℝ (Set.range ket)).topologicalClosure
    rw [dense]
    trivial
  obtain ⟨u,hu',hd⟩ := Metric.mem_closure_iff.mp h (1/20) (by norm_num)
  rw [dist_eq_norm] at hd
  obtain ⟨I,inst,o,c,he⟩ := finite_span hu'
  refine ⟨I,inst,o,c,?_,?_⟩
  · have hi := real_inner_le_norm v (v-u)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hv,one_mul] at hi
    have hh : ⟪v,u⟫_ℝ = ∑ i, c i * hit z (o i) := by
      rw [← he,inner_sum]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [inner_smul_right]; exact congrArg (c i * ·) (state_inner hz hu (o i)))
    linarith only [hd,hi,hh]
  · rw [square_norm,he]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hb := norm_sub_norm_le u v
    rw [norm_sub_rev u] at hb
    linarith only [hv,hb,hd]

end GaussianActivation.Fock
end
