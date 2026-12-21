module

public import GaussianActivationFull.Strip

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Strong
open Variance Variance.Channel

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma pure_sum (v : Fin d → ℂ) :
    Converse.pure v = ∑ i, ∑ j, (star (v i) * v j) • Matrix.single j i (1:ℂ) := by
  ext k l
  simp [Converse.pure,Matrix.vecMulVec,Matrix.sum_apply,Matrix.single_apply,ite_and,mul_comm]

lemma vector_symbol (C : Chart X H) (E : Encoder C.Space (Fin d)) (v : Fin d → ℂ) :
    vectorInput (C.symbols (units E.E)) v = C.symbol (E.E (Converse.pure v)) := by
  funext x
  simp only [pure_sum,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    vectorInput,Chart.symbols,units]

lemma vector_pos (E : Encoder H (Fin d)) (v : Fin d → ℂ) : Positive (E.E (Converse.pure v)) := by
  let a := fun p : Unit × Fin d => star (v p.2)
  obtain ⟨I,u,he⟩ := E.cp _ (psd_rank a)
  refine ⟨I,u (),?_⟩
  have hh := he () ()
  simp only [a,star_star] at hh
  exact hh

lemma dual_vector (M : Mat (Fin d) →ₗ[ℂ] Mat (Fin d)) (Φ : Heis (Fin d) (Fin d))
    (h : (choiMatrix M)ᵀ = GaussianActivation.Private.ofMap Φ) (v : Fin d → ℂ) :
    star v ⬝ᵥ (Φ (Converse.pure v) *ᵥ v) = star v ⬝ᵥ (M (Converse.pure v) *ᵥ v) := by
  have he (i j k l : Fin d) :
      Φ (Matrix.single l k 1) i j = M (Matrix.single j i 1) k l :=
    congrArg (fun A => A (i,l) (j,k)) h.symm
  have hh (P : Mat (Fin d) →ₗ[ℂ] Mat (Fin d)) :
      star v ⬝ᵥ (P (Converse.pure v) *ᵥ v) = ∑ i, ∑ j, ∑ k, ∑ l,
        (star (v i) * v j) * (star (v k) * v l) * P (Matrix.single l k 1) i j := by
    simp only [pure_sum,map_sum,map_smul,dotProduct,mulVec,Finset.mul_sum,Finset.sum_mul,
      Pi.star_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hh,hh]
  simp_rw [he]
  conv_lhs =>
    rw [← Fintype.sum_prod_type',Finset.sum_comm]
    arg 2
    ext k
    rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type,mul_comm]
end Strong

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Strong
open Variance
variable (C : Modes X) (D : Modes Y) {T : Parallel.Process C D}

def experiment (T : Parallel.Process C D) (d : ℕ) (c : Option ℝ) (ε : ℝ) : Prop :=
  ∃ (E : Encoder C.chart.Space (Fin d)) (R : Readout D.chart.Space (Fin d)),
    numberBudget C.chart d c (fun i => units E.E i i) ∧
    1-ε ≤ entanglementFidelity (R.D.comp (T.T.comp E.E)) ∧
    ∀ v : Fin d → ℂ, star v ⬝ᵥ v = 1 →
      1-ε ≤ (star v ⬝ᵥ R.D (T.T (E.E (Converse.pure v))) *ᵥ v).re ∧
      ∀ e, c = some e → ∃ z : ℝ, C.chart.Mean (E.E (Converse.pure v)) z ∧ z ≤ e

theorem realize (ht : IsAction C.chart D.chart N T.T)
    (h : UniformCode N d c ε) : experiment C D T d c ε := by
  obtain ⟨f,S,Φ,hp,h0,hb,hf,hc,hu⟩ := h
  obtain ⟨E,rfl⟩ := (encoder_equivalence C.chart _).mp ⟨hp,h0⟩
  let R := readout D.chart S
  have hr : Agrees D.chart R S.read := readout_of_decoder D.chart S
  have hh := (full_transpose C.chart D.chart ht E R S hr).symm.trans hc
  obtain ⟨I,u,hi⟩ := encoder_units E
  refine ⟨E,R,(budget_iff C.chart C.axes _ _ (fun i => ⟨I,u i,hi i i⟩)).mp hb,
    hf.trans_eq (fidelity_eq C.chart D.chart ht E R S hr),fun v hv => ?_⟩
  refine ⟨(hu v hv).1.trans_eq (congrArg Complex.re (dual_vector _ Φ hh v)),fun e he => ?_⟩
  obtain ⟨z,hz,hle⟩ := (hu v hv).2 e he
  rw [vector_symbol] at hz
  exact ⟨z.re,((C.chart.photon_criterion C.axes (vector_pos E v) z).mp hz).1,hle⟩

end Strong

end GaussianActivation.Oscillator

end
