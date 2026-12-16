module

public import GaussianActivation.Projected

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Receiver
open Fixed Filter MeasureTheory Topology
open scoped ComplexConjugate

def Bounded (g : Phase → ℂ) := ∃ C, ∀ x, ‖g x‖ ≤ C

def testSpace : Submodule ℂ (Phase → ℂ) where
  carrier := {f | Continuous f ∧ Bounded f}
  zero_mem' := ⟨continuous_const,0,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,C,hC⟩ ⟨hg,D,hD⟩
    exact ⟨hf.add hg,C+D,fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  smul_mem' := by
    rintro c f ⟨hf,C,hC⟩
    refine ⟨continuous_const.smul hf,‖c‖*C, fun x => ?_⟩
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

lemma test_integrable (a b : Point) {f : Phase → ℂ} (hf : f ∈ testSpace) :
    Integrable (fun x => weight a b x * f (x+move a b)) := by
  obtain ⟨h,C,hC⟩ := hf
  refine (base_integrable.mul_const C).mono'
    ((weight_cont a b).mul (h.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    (.of_forall (fun x => ?_))
  rw [norm_mul,weight_norm]
  exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le

def observable (a b : Point) : testSpace →ₗ[ℂ] ℂ where
  toFun f := unitValue a b f
  map_add' f g := by
    simp only [unitValue,Submodule.coe_add,Pi.add_apply,mul_add,
      integral_add (test_integrable a b f.property) (test_integrable a b g.property)]
  map_smul' c f := by
    simp only [unitValue,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_left_comm (weight a b _) c,integral_const_mul,mul_left_comm normalizer c]

/-- A linear map on the entire ambient function space. Its values on
physical matrix entries are determined by the convergent integral. -/
def unitRead (a b : Point) := Classical.choose (observable a b).exists_extend

lemma unit_exact (a b : Point) {f : Phase → ℂ} (h : Continuous f) (hb : Bounded f) :
    unitRead a b f = unitValue a b f :=
  LinearMap.congr_fun (Classical.choose_spec (observable a b).exists_extend) ⟨f,h,hb⟩

theorem unit_continuous {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
    (a b : Point) {f : Z → Phase → ℂ}
    (hf : Continuous (Function.uncurry f)) (hb : ∃ C, ∀ z x, ‖f z x‖ ≤ C) :
    Continuous (fun z => unitRead a b (f z)) := by
  obtain ⟨C,hC⟩ := hb
  have hc (z : Z) : Continuous (f z) := hf.comp (continuous_const.prodMk continuous_id)
  have ht (z : Z) := unit_exact a b (hc z) ⟨C,hC z⟩
  simp_rw [ht,unitValue]
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_integral_filter_of_dominated_convergence (fun x => base x * C)
  · exact .of_forall fun z => (test_integrable a b ⟨hc z, C,hC z⟩).aestronglyMeasurable
  · refine .of_forall fun w => .of_forall fun x => ?_
    rw [norm_mul,weight_norm]
    exact mul_le_mul_of_nonneg_left (hC w _) (Real.exp_pos _).le
  · exact base_integrable.mul_const C
  · exact .of_forall fun x =>
      (continuous_const.mul (hf.comp (continuous_id.prodMk continuous_const))).continuousAt

end GaussianActivation.Boson.Receiver

namespace GaussianActivation.Boson.Receiver
open Matrix Fixed WaveSpace
open scoped ComplexConjugate ComplexOrder InnerProductSpace

variable {J : Type} [Fintype J] {p : J → Point} (U : Frame (probes p))

def entry (f : Phase → ℂ) (i j : U.Idx) :=
  ∑ a, ∑ b, U.Y a i * (conj (U.Y b j) * unitRead (p a) (p b) f)

def flagged (f : Phase → ℂ) : Mat (Option U.Idx) :=
  Matrix.of fun i j => match i,j with
  | some k,some l => entry U f k l
  | none,none => f 0 - ∑ k, entry U f k k
  | _,_ => 0

def readout : (Phase → ℂ) →ₗ[ℂ] Mat (Option U.Idx) where
  toFun := flagged U
  map_add' f g := by
    ext i j
    cases i <;> cases j <;>
      simp [flagged,entry,map_add,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    have ht (i j : U.Idx) : entry U (c • f) i j = c * entry U f i j := by
      simp only [entry,map_smul,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    ext i j
    cases i <;> cases j <;> simp [flagged,ht,Finset.mul_sum,mul_sub]

@[simp] lemma read_trace (f : Phase → ℂ) : ∑ i, readout U f i i = f 0 := by
  change ∑ i, flagged U f i i = f 0
  rw [Fintype.sum_option]
  simp [flagged]

theorem continuous_entry {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
    {f : Z → Phase → ℂ} (hf : Continuous (Function.uncurry f)) (hb : ∃ C, ∀ z x, ‖f z x‖ ≤ C)
    (i j : Option U.Idx) : Continuous (fun z => readout U (f z) i j) := by
  have he (k l : U.Idx) : Continuous (fun z => entry U (f z) k l) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (continuous_const.mul (unit_continuous _ _ hf hb))
  cases i <;> cases j
  · exact (hf.comp (continuous_id.prodMk continuous_const)).sub
      (continuous_finsetSum _ fun k _ => he k k)
  · exact continuous_const
  · exact continuous_const
  · exact he _ _

end GaussianActivation.Boson.Receiver
end
