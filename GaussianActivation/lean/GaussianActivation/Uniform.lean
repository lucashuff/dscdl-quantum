module

public import GaussianActivation.ZooOperational

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Matrix Variance Variance.Channel Private Filter
open scoped ENNReal

variable {X Y : System} {N : Wire X Y} {d n : ℕ} {r c e ε E : ℝ} {D : Device}

/-- The characteristic of a pure logical input after joint encoding. -/
def vectorInput (f : Family X (Fin d)) (v : Fin d → ℂ) : X.V → ℂ :=
  fun x => ∑ i, ∑ j, star (v i) * v j * f i j x

lemma vector_energy {f : Family X (Fin d)} {M : Mat (Fin d)}
    (hm : ∀ i j, HasEnergy X (f i j) (M i j)) (hc : Ceiling M c)
    (he : c ≤ e) (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ z : ℂ, HasEnergy X (vectorInput f v) z ∧ z.re ≤ e := by
  refine ⟨_,HasEnergy.sum (fun i => HasEnergy.sum (fun j => (hm i j).scale (star (v i)*v j))),?_⟩
  have h := hc v
  rw [hv,Complex.one_re,mul_one] at h
  refine le_trans (le_of_eq ?_) (h.trans he)
  apply congrArg Complex.re
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The very same encoder and decoder have high entanglement fidelity,
high overlap on every unit vector and the energy guarantee on every unit
vector. The logical Heisenberg map is identified on all matrix units. -/
def UniformCode (N : Wire X Y) (d : ℕ) (b : Option ℝ) (ε : ℝ) : Prop :=
  ∃ (f : Family X (Fin d)) (R : Decoder Y (Fin d)) (Φ : Heis (Fin d) (Fin d)),
    Normal X f ∧ (∀ i j, f i j 0 = (1 : Mat (Fin d)) i j) ∧
    Budget X (fun i => f i i) b ∧ 1-ε ≤ fidelity (R.output (N.run f)) ∧
    R.output (N.run f) = ofMap Φ ∧
    ∀ v : Fin d → ℂ, star v ⬝ᵥ v = 1 →
      1-ε ≤ (star v ⬝ᵥ (Φ (Converse.pure v) *ᵥ v)).re ∧
      ∀ e, b = some e → ∃ z : ℂ, HasEnergy X (vectorInput f v) z ∧ z.re ≤ e

theorem uniform_quantum (h : UniformCode N d (some c) ε) : QuantumCode N d (some c) ε := by
  obtain ⟨f,R,_,hf,h0,hb,hh,_⟩ := h
  exact ⟨f,R,hf,h0,hb,hh⟩

set_option maxHeartbeats 600000 in
theorem Gate.uniform (h : Gate N D c) (he : c ≤ e) (hp : 0 < ε)
    (hs : Converse.sends D.K n r (ε/2)) :
    ∃ d : ℕ, 1 ≤ d ∧ r*n*Real.log 2 ≤ Real.log d ∧ UniformCode N d (some e) ε := by
  obtain ⟨f,M,R,hf,h0,hm,hc,hr⟩ := h
  obtain ⟨d,a,b,U,V,hu,hv,hd,hl,hq⟩ := hs
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let Φ := (pull U).comp ((pull D.K).comp (pull V))
  rw [← map_choi] at hr
  have hi : (R.post V hv).output (N.run (encode U f)) = ofMap Φ :=
    Decoder.before _ N (R.after (.pullback _) hr V hv) U
  refine ⟨d,hd,hl,encode U f,R.post V hv,Φ,encode_normal hf U,encode_zero h0 hu,
    encode_budget hm hc hu he,?_,hi,?_⟩
  · rw [hi]
    change 1-ε ≤ Fe Φ
    have h1 : Φ 1 = 1 := by
      simp only [Φ,LinearMap.comp_apply,pull_one _ hv,pull_one _ D.tp,pull_one _ hu]
    refine (by linarith : 1-ε ≤ 1-2*(ε/2)).trans (fidelity_of_worst Φ h1
      (fun _ ht => pull_positive U (pull_positive D.K (pull_positive V ht))) ?_ (by positivity) hq)
    intro T
    simp only [Φ,LinearMap.comp_apply,pull_star]
  intro v hv'
  refine ⟨le_trans (by linarith) (hq v hv'),?_⟩
  intro c' hc'
  obtain rfl := Option.some.inj hc'
  refine vector_energy (M := ∑ i, (U i)ᴴ * M * U i) ?_ (hc.encode hu) he _ hv'
  intro i j
  rw [Matrix.sum_apply]
  exact encode_energy hm U i j

theorem Implements.uniform {S : Alphabet} (h : Implements N S)
    (hp : GaussianActivation.Positive S E) : 0 < capacity (@UniformCode) N E := by
  obtain ⟨r,hr,hh⟩ := hp
  refine capacity_pos.mpr ⟨r,hr,fun ε he => ?_⟩
  filter_upwards [hh (ε/2) (by positivity)] with n hn
  obtain ⟨D,b,c,hd,hb,hc,hs⟩ := hn
  obtain ⟨_,_,_,hB,hg⟩ := h.place hd
  obtain ⟨d,h1,h2,h3⟩ := hg.uniform hc he hs
  exact ⟨_,_,_,b,d,hB,hb,h1,h2,h3⟩

set_option maxHeartbeats 700000 in
theorem Related.uniform : Related.Stable (@UniformCode) := by
  rintro U V F G ⟨R,hg,ha⟩ d c ε ⟨f,D,Φ,hf,h0,hb,hq,hi,hw⟩
  have hr : G.run (fun i j => R.pull (f i j)) = F.run f := by
    funext i j
    exact Related.acted R hg ha (f i j)
  refine ⟨fun i j => R.pull (f i j),D,Φ,R.normal hf,fun i j => by simp [h0],R.budget hb,
    by rwa [hr],by rwa [hr],fun v hv => ⟨(hw v hv).1,?_⟩⟩
  intro e he
  obtain ⟨z,hz,hle⟩ := (hw v hv).2 e he
  refine ⟨z,?_,hle⟩
  change HasEnergy U (R.pull (vectorInput f v)) z
  exact R.energy hz

theorem positive_uniform_quantum (h : 0 < capacity (@UniformCode) N E) : 0 < Q N E := by
  obtain ⟨r,hr,hh⟩ := capacity_pos.mp h
  refine capacity_pos.mpr ⟨r,hr,fun ε he => ?_⟩
  filter_upwards [hh ε he] with n hn
  obtain ⟨U,V,M,b,d,hB,hb,hd,hs,hc⟩ := hn
  exact ⟨U,V,M,b,d,hB,hb,hd,hs,uniform_quantum hc⟩

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (G : Gaussian A B)

theorem universal_uniform {κ : ℝ} (hk : 0 < κ) (h : G.CP) (he : 0 < E) :
    0 < capacity (@UniformCode) ((process G).prod (Hκ κ)) E ↔ ¬G.PPT :=
  ⟨fun hp => (universal_quantum G hk h he).mp (positive_uniform_quantum hp),
   fun ht => (physical_alphabet G hk h).uniform (Strength.finite_code hk G h ht he)⟩

theorem ssy_uniform (h : G.CP) (he : 0 < E) :
    0 < capacity (@UniformCode) ((process G).prod smithSmolinYard) E ↔ ¬G.PPT := by
  rw [((Related.refl _).prod smithSmolinYard_phase).capacity_eq Related.uniform]
  exact universal_uniform G one_pos h he

end GaussianActivation.Boson
end
