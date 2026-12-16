module

public import GaussianActivation.Reflection

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open Matrix Filter
open scoped Topology ENNReal

variable {X Y Z W : System}
def Related (N M : Wire X Y) :=
  ∃ R : Reflection X, (∀ y, R.turn (M.gain y) = N.gain y) ∧ M.amp = N.amp

namespace Related
variable {N M : Wire X Y} {J K : Wire Z W}

theorem refl (N : Wire X Y) : Related N N := ⟨Reflection.identity _,fun _ => rfl,rfl⟩

theorem symm (h : Related N M) : Related M N := by
  obtain ⟨R,hg,ha⟩ := h
  exact ⟨R,fun y => by rw [← hg,R.invol],ha.symm⟩

theorem prod (h : Related N M) (k : Related J K) : Related (N.prod J) (M.prod K) := by
  obtain ⟨R,hg,ha⟩ := h
  obtain ⟨S,kg,ka⟩ := k
  exact ⟨R.prod S,fun y => Prod.ext (hg y.1) (kg y.2),by simp only [Wire.prod,ha,ka]⟩

theorem blocks (h : Related N M) {n : ℕ} (b : Block N J n) :
    ∃ K : Wire Z W, Block M K n ∧ Related J K := by
  induction b with
  | zero => exact ⟨_,.zero,refl _⟩
  | one => exact ⟨_,.one,h⟩
  | tensor _ _ ih ik =>
    obtain ⟨_,bj,hj⟩ := ih
    obtain ⟨_,bk,hk⟩ := ik
    exact ⟨_,bj.tensor bk,hj.prod hk⟩

theorem acted (R : Reflection X) (hg : ∀ y, R.turn (M.gain y) = N.gain y) (ha : M.amp = N.amp)
    (f : X.V → ℂ) : M.act (R.pull f) = N.act f := by
  funext y
  rw [Wire.act,Reflection.pull_apply,hg,ha,Wire.act]

theorem split (R : Reflection X) (hg : ∀ y, R.turn (M.gain y) = N.gain y) (ha : M.amp = N.amp)
    {U : (X.V → ℂ) →ₗ[ℂ] (Y.V → ℂ)} (h : Split M U) : Split N (U.comp R.pull) := by
  intro L f hf
  obtain ⟨h1,h2⟩ := h _ (R.normal hf)
  simp only [acted R hg ha] at h2
  exact ⟨h1,h2⟩

/-- A local phase preserves the logical dimension, both budget conventions,
and the attainable error at every block length. -/
def Stable (game : Task) := ∀ {A B : System} {J K : Wire A B}, Related J K →
  ∀ {d c ε}, game J d c ε → game K d c ε

theorem quantum : Stable (@QuantumCode) := by
  rintro U V F G ⟨R,hg,ha⟩ d c ε ⟨f,D,hf,h0,hb,hq⟩
  refine ⟨fun i j => R.pull (f i j),D,R.normal hf,fun i j => by simp [h0],R.budget hb,?_⟩
  have hr : G.run (fun i j => R.pull (f i j)) = F.run f := by
    funext i j
    exact acted R hg ha (f i j)
  rwa [hr]

theorem privateCode : Stable (@PrivateCode) := by
  rintro U V F G ⟨R,hg,ha⟩ d c ε ⟨f,D,hf,h0,hb,hc,hs⟩
  refine ⟨fun i => R.pull (f i),D,fun i => R.normal (hf i),fun i => by simp [h0],R.budget hb,?_,?_⟩
  · simpa only [Correct,acted R hg ha] using hc
  · intro T hT
    exact hs (fun i => (T i).comp R.pull) (fun i => split R hg ha (hT i))

end Related
end GaussianActivation.Boson
end
