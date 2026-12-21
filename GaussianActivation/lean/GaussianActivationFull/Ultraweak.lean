module

public import GaussianActivationFull.Divergence

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Observables
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Preservation of the limits of arbitrary ultraweakly convergent nets. -/
def UltraContinuous (Φ : Op K →ₗ[ℂ] Op H) : Prop :=
  ∀ {I : Type} {l : Filter I} (B : I → Op K) (A : Op K),
    (∀ σ : Trace K, Tendsto (fun i => σ.val (B i)) l (𝓝 (σ.val A))) →
      ∀ ρ : Trace H, Tendsto (fun i => ρ.val (Φ (B i))) l (𝓝 (ρ.val (Φ A)))

lemma finite_probes (f : Op K →ₗ[ℂ] ℂ) (s : Finset ↥(Trace K))
    (h : ∀ B, (∀ σ ∈ s, σ.val B = 0) → f B = 0) : f ∈ Trace K := by
  classical
  let F : Op K →ₗ[ℂ] (↥s → ℂ) := LinearMap.pi (fun i => i.val.val)
  have hk : F.rangeRestrict.ker ≤ f.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro B hB
    exact h B (fun σ hσ => congrFun (LinearMap.mem_ker.mp hB) ⟨σ,hσ⟩)
  have hs : Function.Surjective F.rangeRestrict := by
    rintro ⟨_,B,rfl⟩
    exact ⟨B,rfl⟩
  obtain ⟨g,hg⟩ := LinearMap.exists_extend ((LinearMap.liftOfSurjective hs) ⟨f,hk⟩)
  have he (B) : g (F B) = f B :=
    (LinearMap.congr_fun hg (F.rangeRestrict B)).trans (LinearMap.equivOfSurjective_apply hs hk)
  have hh (x : ↥s → ℂ) : ∑ i : ↥s, x i • Pi.single i (1:ℂ) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have eq : f = ∑ i : ↥s, g (Pi.single i 1) • i.val.val := by
    apply LinearMap.ext
    intro B
    rw [← he B,← hh (F B), map_sum]
    simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [eq]
  exact (Trace K).sum_mem fun i _ => (Trace K).smul_mem _ i.val.property

theorem ultraweak_iff (Φ : Op K →ₗ[ℂ] Op H) :
    UltraContinuous Φ ↔ ∀ ρ : Trace H, ∃ σ : Trace K, ∀ B, σ.val B = ρ.val (Φ B) := by
  classical
  constructor
  · intro h ρ
    let f := ρ.val.comp Φ
    suffices ht : f ∈ Trace K from ⟨⟨f,ht⟩,fun _ => rfl⟩
    by_contra hn
    have branches (s : Finset ↥(Trace K)) :
        ∃ B, (∀ σ ∈ s, σ.val B = 0) ∧ f B = 1 := by
      have he : ¬ ∀ B, (∀ σ ∈ s, σ.val B = 0) → f B = 0 :=
        fun hh => hn (finite_probes f s hh)
      push Not at he
      obtain ⟨B,hB,hf⟩ := he
      exact ⟨(f B)⁻¹ • B,fun σ hσ => by rw [map_smul,hB σ hσ,smul_zero],
        by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hf]⟩
    choose B hB he using branches
    have h0 := h (l := atTop) B 0 (by
      intro σ
      rw [map_zero]
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop {σ}).mono
        fun s hs => (hB s σ (hs (Finset.mem_singleton_self σ))).symm)) ρ
    rw [map_zero,map_zero] at h0
    have h1 : Tendsto (fun s => ρ.val (Φ (B s))) atTop (𝓝 1) :=
      tendsto_const_nhds.congr (fun s => (he s).symm)
    exact zero_ne_one (tendsto_nhds_unique h0 h1)
  intro hn I l B A h ρ
  obtain ⟨σ,hσ⟩ := hn ρ
  simpa only [hσ] using h σ

variable [CompleteSpace H] [CompleteSpace K]

theorem ultraweak_duality (Φ : Op K →ₗ[ℂ] Op H) :
    ((∀ {L : Type} [Fintype L] (F : L → L → Op K), PositiveMatrix F →
        PositiveMatrix (fun i j => Φ (F i j))) ∧
      (∀ x : H, (⟪x,Φ 1 x⟫_ℂ).re ≤ ‖x‖^2) ∧ UltraContinuous Φ) ↔
      ∃! S : Operation H K, S.adj = Φ := by
  rw [← duality,ultraweak_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.cp,h.sub,h.normal⟩⟩

end Observables

end GaussianActivation.Oscillator

end
