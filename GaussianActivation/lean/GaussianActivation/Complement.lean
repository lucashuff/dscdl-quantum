module

public import GaussianActivation.Simulator

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open scoped InnerProductSpace

variable {A H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X Y : System} {N : Wire X Y} {t : Bool} {U : Regular X A}
    {R : Regular Y H} {V : A →ₗᵢ[ℂ] H}

theorem Twin.minimal_simulator (h : Twin N t) (hx : Law X) (hy : Law Y)
    (hd : Dilates N U R V) (hm : Minimal R V) :
    ∃ M : Simulator R (Y.twist t), ∀ a b y,
      ⟪V a,M.obs y (V b)⟫_ℂ = N.act (matrixInput U a b) (orient Y t y) := by
  obtain ⟨J,hj,hl,hr⟩ := h
  obtain ⟨K,_,_,_,W,B,hw,_⟩ := stinespring hj hx (hy.prod (hy.twist t)) U
  have hL : Dilates N U W.left B := by
    intro i j y
    refine (hw i j (y,0)).trans ?_
    exact congrArg₂ (fun (c : ℂ) z => c * matrixInput U i j z) (hl y).2 (hl y).1
  obtain ⟨T,hT,hwT⟩ := Minimal.embed hy hd hm hL
  refine ⟨compressTwin T W hy (hy.twist t) hwT,fun a b y => ?_⟩
  rw [compressTwin_eval,hT,hT]
  refine (hw a b (0,y)).trans ?_
  exact congrArg₂ (fun (c : ℂ) z => c * matrixInput U a b z) (hr y).2 (hr y).1

end GaussianActivation.Boson
end
