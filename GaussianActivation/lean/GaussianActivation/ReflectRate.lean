module

public import GaussianActivation.ReflectCode

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson.Related
open Filter
open scoped ENNReal

variable {X Y : System} {N M : Wire X Y} {game : Task} {E r : ℝ}

theorem rate (h : Related N M) (hg : Stable game) (hr : Rate game N E r) :
    Rate game M E r := by
  intro ε he
  filter_upwards [hr ε he] with n hn
  obtain ⟨U,V,J,b,d,hB,hb,hd,hs,hc⟩ := hn
  obtain ⟨K,hK,ht⟩ := h.blocks hB
  exact ⟨U,V,K,b,d,hK,hb,hd,hs,hg ht hc⟩

theorem freeRate (h : Related N M) (hg : Stable game) (hr : FreeRate game N r) :
    FreeRate game M r := by
  intro ε he
  filter_upwards [hr ε he] with n hn
  obtain ⟨U,V,J,b,d,hB,hb,hd,hs,hc⟩ := hn
  obtain ⟨K,hK,ht⟩ := h.blocks hB
  exact ⟨U,V,K,b,d,hK,hb,hd,hs,hg ht hc⟩

theorem capacity_eq (h : Related N M) (hg : Stable game) (E : ℝ) :
    capacity game N E = capacity game M E := by
  have he : Rate game N E = Rate game M E :=
    funext fun _ => propext ⟨h.rate hg,h.symm.rate hg⟩
  rw [capacity,capacity,he]

theorem same_budget (h : Related N M) (E : ℝ) : Q N E = Q M E ∧ P N E = P M E :=
  ⟨h.capacity_eq quantum E,h.capacity_eq privateCode E⟩

theorem zeros (h : Related N M) (hN : ZeroRates N) : ZeroRates M := by
  refine ⟨⟨fun hr hg => hN.1.1 hr (h.symm.freeRate quantum hg),fun E => ?_⟩,
    ⟨fun hr hg => hN.2.1 hr (h.symm.freeRate privateCode hg),fun E => ?_⟩⟩
  · exact (h.same_budget E).1.symm.trans (hN.1.2 E)
  · exact (h.same_budget E).2.symm.trans (hN.2.2 E)

end GaussianActivation.Boson.Related
end
