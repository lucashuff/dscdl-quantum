module

public import GaussianActivationFull.VectorFidelity

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Strong

theorem transfer (h : Transfer N M) (hc : UniformCode N d c ε) : UniformCode M d c ε := by
  obtain ⟨A,B,hg⟩ := h
  obtain ⟨f,R,Φ,hf,h0,hb,hq,hi,hw⟩ := hc
  let F := fun i j => A.pull (f i j)
  have hh : (B.decoder R).output (M.run F) = R.output (N.run f) := by
    ext i j
    exact congrArg (fun z => z i.2 j.2) (Transfer.read A B hg R (f i.1 j.1))
  refine ⟨F,B.decoder R,Φ,A.normal hf,fun i j => by simp [F,Layout.pull_eval,A.zero,h0],
    A.budget hb,by rwa [hh],hh.trans hi,fun v hv => ⟨(hw v hv).1,?_⟩⟩
  intro e he
  obtain ⟨z,hz,hle⟩ := (hw v hv).2 e he
  refine ⟨z,?_,hle⟩
  change HasEnergy Z (A.pull (vectorInput f v)) z
  unfold HasEnergy
  rw [funext (A.photon _)]
  exact hz

theorem pad (hm : M.Valid) (hz : HasVacuum Z) (h : UniformCode N d c ε) :
    UniformCode (N.prod M) d c ε := by
  obtain ⟨g,hg,h0,he⟩ := hz
  obtain ⟨f,R,Φ,hf,ht,hc,hr,hi,hw⟩ := h
  let F := fun i j => fill X (Z := Z) g (f i j)
  have hh : (padding R W).output ((N.prod M).run F) = R.output (N.run f) := by
    ext i j
    exact congrArg (fun z => z i.2 j.2) (pad_read (N := N) R hm h0 (f i.1 j.1))
  refine ⟨F,padding R W,Φ,fill_normal hg hf,?_,fill_cost h0 he hc,by rwa [hh],hh.trans hi,
    fun v hv => ⟨(hw v hv).1,?_⟩⟩
  · intro i j
    change f i j 0 * g 0 = _
    rw [ht,h0,mul_one]
  intro e hx
  obtain ⟨z,hz,hle⟩ := (hw v hv).2 e hx
  refine ⟨z,?_,hle⟩
  have ha := hz.prod he
  rw [h0,mul_one,mul_zero,add_zero] at ha
  have hu : vectorInput (X := X.prod Z) F v = fun p => vectorInput f v p.1 * g p.2 := by
    funext x
    simp only [vectorInput,F,Finset.sum_mul,mul_assoc]
    rfl
  rw [hu]
  exact ha
end Strong

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Strong

variable (C : Modes X) (D : Modes Y) {T : Parallel.Process C D}
    {E r : ℝ}

def Sends (T : Parallel.Process C D) (E r : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    0 ≤ ε n ∧ 0 < d n ∧ r*n*Real.log 2 ≤ Real.log (d n) ∧
    ∃ J, Parallel.Power C D T n J ∧ experiment (Parallel.modes C n) (Parallel.modes D n)
      J (d n) (some (n*E)) (ε n)

theorem strong_sequence (hv : N.Valid) (ht : IsAction C.chart D.chart N T.T)
    (h : Rate (@UniformCode) N E r) : Sends C D T E r := by
  let t (i : ℕ) := (1:ℝ) / (i+1)
  have ht' (i : ℕ) : 0 < t i := by unfold t; positivity
  let G (i n d : ℕ) := 0 < d ∧ r*n*Real.log 2 ≤ Real.log d ∧
    ∃ J, Parallel.Power C D T n J ∧ experiment (Parallel.modes C n) (Parallel.modes D n)
      J d (some (n*E)) (t i)
  have hh (i : ℕ) : ∀ᶠ n in atTop, ∃ d, G i n d := by
    filter_upwards [h _ (ht' i)] with n hn
    obtain ⟨U,V,M,b,d,hb,hl,hd,hr,hg⟩ := hn
    have hj := hb.tensor (Parallel.block N (n-b))
    rw [Nat.add_sub_of_le hl] at hj
    have hp := pad ((Parallel.block N (n-b)).valid hv) (Parallel.modes C _).vacuum hg
    obtain ⟨J,hJ,ha⟩ := Parallel.power_action hv ht n
    exact ⟨d,hd,hr,J,hJ,realize _ _ ha (transfer (Parallel.regroup hj) hp)⟩
  obtain ⟨k,hk,hg⟩ := Purpose.diagonal (fun n i => ∃ d, G i n d) hh
  classical
  let d (n : ℕ) := if hd : ∃ j, G (k n) n j then hd.choose else 1
  have he : ∀ᶠ n in atTop, G (k n) n (d n) := by
    filter_upwards [hg] with n hn
    simp only [d,dite_eq_left hn]
    exact hn.choose_spec
  exact ⟨d,t ∘ k,tendsto_one_div_add_atTop_nhds_zero_nat.comp hk,
    he.mono fun n hn => ⟨(ht' (k n)).le,hn⟩⟩

theorem to_transmits (h : Sends C D T E r) : Parallel.transmits .quantum C D T (some E) r := by
  obtain ⟨d,e,he,hg⟩ := h
  refine ⟨d,e,he,?_,?_⟩
  · filter_upwards [hg] with n hn
    obtain ⟨h0,hd,_,J,hJ,A,B,hb,hi,_⟩ := hn
    exact ⟨h0,hd,J,hJ,A,B,hb,hi⟩
  intro a ha
  filter_upwards [hg] with n hn
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg n))
    (Real.log_nonneg (by norm_num))).trans hn.2.2.1
end Strong

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel
open Module
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {E κ : ℝ} (G : Gaussian A B)

theorem positive_of_strong (C : Modes X) (D : Modes Y) {T : Process C D}
    (h : ∃ r, 0 < r ∧ Strong.Sends C D T E r) :
    0 < capacity .quantum C D T (some E) := by
  obtain ⟨r,hr,hg⟩ := h
  exact (ENNReal.ofReal_pos.mpr hr).trans_le
    (le_iSup (fun z : {z : ℝ // 0 < z ∧ transmits .quantum C D T (some E) z} =>
      ENNReal.ofReal z.val) ⟨r,hr,Strong.to_transmits C D hg⟩)

theorem universal_strong (h : G.CP) (hk : 0 < κ) (he : 0 < E) :
    (∃ r, 0 < r ∧ Strong.Sends ((finiteModes A).prod pairModes) ((finiteModes B).prod pairModes)
      (tensor (finiteModes A) (finiteModes B) pairModes pairModes (optical G h) (helper κ hk))
        E r) ↔ ¬ G.PPT := by
  refine ⟨fun hs => (universal G h hk he .quantum).mp (positive_of_strong _ _ hs),fun ht => ?_⟩
  obtain ⟨r,hr,hs⟩ := capacity_pos.mp ((universal_uniform G hk h he).mpr ht)
  have hv := process_valid h
  have hm := Strength.wire_valid hk
  have ha := tensor_acts _ _ _ _ hv hm (optical_action G h) (helper_action hk)
    (tensor_product _ _ _ _ _ _)
  exact ⟨r,hr,Strong.strong_sequence _ _ (hv.prod hm) ha hs⟩

theorem ssy_strong (h : G.CP) (he : 0 < E) :
    (∃ r, 0 < r ∧ Strong.Sends ((finiteModes A).prod pairModes) ((finiteModes B).prod pairModes)
      (tensor (finiteModes A) (finiteModes B) pairModes pairModes (optical G h) ssy) E r) ↔
    ¬ G.PPT := by
  refine ⟨fun hs => (universal_ssy G h he .quantum).mp (positive_of_strong _ _ hs),fun ht => ?_⟩
  obtain ⟨r,hr,hs⟩ := capacity_pos.mp ((ssy_uniform G h he).mpr ht)
  have hv := process_valid h
  have hm := smithSmolinYard_valid
  have ha := tensor_acts _ _ _ _ hv hm (optical_action G h) ssy_action
    (tensor_product _ _ _ _ _ _)
  exact ⟨r,hr,Strong.strong_sequence _ _ (hv.prod hm) ha hs⟩

end Parallel

end GaussianActivation.Oscillator

end
