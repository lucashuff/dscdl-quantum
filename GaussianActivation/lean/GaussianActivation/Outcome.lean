module

public import GaussianActivation.Estimates

@[expose] public section
noncomputable section

namespace GaussianActivation.Excitation.Outcome
open Matrix
open scoped InnerProductSpace

variable {D : Device} {n : ℕ} {m s f l c b o : ℝ} (R : Outcome D n m s f l c b o)
include R

theorem improve (hm : m = 1) (hl : l ≤ f) (hc : c ≤ f)
    (hb : growth n b ≤ 1/4) (ho : growth n o ≤ 1/4) :
    ∃ Q : Transition D, ‖D.ev Q.F Q.u‖ ≤ growth n b ∧ ‖D.ev Q.Fᴴ Q.u‖ ≤ growth n f := by
  exact Transition.amplify (T := R.O) (x := R.x) R.unit (by linarith only [R.hit,hm,ho])
    (by linarith only [R.rev,hb]) (by linarith only [R.rev,growth_pos n b])
    (by linarith only [R.fwd,R.size,growth_mono n hl,growth_mono n hc,growth_pos n f])

theorem finish (hm : 19/20 ≤ m) (hs : s ≤ (21/20)^2)
    (hl : growth n l ≤ 1/4) (hc : growth n c ≤ 1/4) (hb : growth n b ≤ 1/4)
    (ho : growth n o ≤ 1/4) : D.Strict R.x R.w R.O := by
  have hs' := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 21/20)).mp (R.main.le.trans hs)
  refine ⟨R.unit,strict_test ?_ (norm_nonneg _) ?_ (norm_nonneg _) ?_⟩
  · linarith only [R.hit,hm,ho]
  · linarith only [R.fwd,hs',hl,hc]
  · linarith only [R.rev,hb]

end GaussianActivation.Excitation.Outcome
end
