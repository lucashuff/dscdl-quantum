module

public import GaussianActivationFull.UniformKeys

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator.KeyModel
open Boson Tensor MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal

variable {I J H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    {d : ℕ} {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)

omit [CompleteSpace H] [CompleteSpace K] [IsProbabilityMeasure μ] in
lemma uniform_secrecy (E : Channel H K) (v : H) (hd : 0 < d) :
    integratedError (d:=d) E (fun _ _ => fraction v d) μ = 0 := by
  have he (ρ : Trace K) : average (fun _ : Fin d => ρ) = ρ := by
    rw [average,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')]
  simp only [integratedError,keyDistance,he,sub_self,← trace_norm,norm_zero]
  simp

omit [FiniteDimensional ℝ B] in
lemma uniform_success (V : H ≃ₗᵢ[ℂ] Tensor I D.Space)
    (v : H) (h : ‖v‖ = 1) (j : Fin d) :
    success D V (alwaysGuess D.Space T j) (fun _ _ => fraction v d) μ = 1 / d := by
  rw [success,Finset.sum_eq_single j]
  · simp only [alwaysGuess, ite_true, integral_const, probReal_univ, one_smul]
    change (tr ((marginal _).T _)).re = _
    rw [Channel.tp,fraction_trace _ h,Complex.ofReal_re]
  · intro i _ hi
    simp [alwaysGuess,hi,zeroEffect]
  simp

include μ in
theorem attains_equality {f : (X.prod Y).V → ℂ} (h : OneWay.State (X.prod Y) f)
    (hd : 0 < d) : OperatorProtocol C D f d (1 - 1/d) 0 := by
  obtain ⟨H,_,_,_,R,v,hv⟩ := h.purifies (C.prod D).law
  obtain ⟨I,V,hV⟩ := multiplicity C R.left
  obtain ⟨J,W,hW⟩ := multiplicity D R.right
  obtain ⟨L,Z,hZ⟩ := multiplicity (C.prod D) R
  obtain ⟨F,b,_⟩ := exists_hilbertBasis ℂ (C.prod D).Space
  obtain ⟨hn,hf⟩ := (reduced_purification _ Z hZ v _).mp hv
  let j : Fin d := ⟨0,hd⟩
  refine ⟨hd,H,_,_,inferInstance,R,v,I,J,L,F,V,W,Z,b,C.Space,_,_,inferInstance,
    T,_,randomKey μ C.Space hd,alwaysGuess D.Space T j,μ,fun _ _ => fraction v d,
    hV,hW,hZ,hn,hf,inferInstance,uniform_outcomes μ C R.left V v hn hd,?_,?_⟩
  · rw [uniform_success μ D W v hn j]
  rw [uniform_secrecy _ _ _ hd]

end GaussianActivation.Oscillator.KeyModel

namespace GaussianActivation.Oscillator.KeyModel
open Boson Tensor MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate TraceTopology ENNReal

variable {I J H K T : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    {d : ℕ} {X Y : System} {A B : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (C : Chart X A) (D : Chart Y B)

variable {f : (X.prod Y).V → ℂ}
open Matrix
open scoped ComplexOrder

theorem copies (h : OneWay.State (X.prod Y) f) (n : ℕ) :
    OneWay.State ((OneWay.copies X n).prod (OneWay.copies Y n)) (OneWay.iid X Y f n) := by
  refine ⟨⟨fun _ _ => ?_,?_⟩,?_⟩
  · exact continuous_finsetProd _ (fun i _ => (h.1.cont () ()).comp
      (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)))
  · intro L _ a z
    let w (i : Fin n) (l : L) : (X.prod Y).V := ((z l).1 i,(z l).2 i)
    let M (i : Fin n) := Matrix.of fun l m =>
      (X.prod Y).phase (w i l) (w i m) * f (w i m - w i l)
    have hp (i) : (M i).PosSemidef := h.1.pos a (w i)
    convert OneWay.psd_finite_prod Finset.univ M hp using 1
    ext l m
    simp only [M,of_apply,w,OneWay.iid,OneWay.copies,System.prod,Finset.prod_mul_distrib]
    rfl
  change ∏ _ : Fin n, f 0 = 1
  simp [h.2]

theorem block_equality (h : OneWay.State (X.prod Y) f) (n : ℕ) (hd : 0 < d) :
    Block C D f n d (1 - 1/d) 0 :=
  attains_equality (Measure.dirac ()) _ _ (copies h n) hd

theorem zero_achievable (h : OneWay.State (X.prod Y) f) :
    KeyAchievable C D f 0 := by
  refine ⟨id,fun _ => 1,fun _ => 0,fun _ => 0,tendsto_id,fun n => ?_,
    tendsto_const_nhds,tendsto_const_nhds,?_⟩
  · simpa using block_equality C D h n Nat.one_pos
  simp [OneWay.bitsPerCopy]

end GaussianActivation.Oscillator.KeyModel

end
