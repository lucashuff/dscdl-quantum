module

public import GaussianActivation.StatePurification

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Matrix Boson.PositiveKernel
variable {X Y Z : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {R : Regular X H} {S : Regular X K}

/-- Complete the compression on the orthogonal complement by preparing
a fixed normalized state. In particular, the resulting map is unital. -/
def inflate (T : H →ₗᵢ[ℂ] K) (hx : Law X)
    (ht : ∀ x w, T (R.W x w) = S.W x (T w)) (M : Simulator R Z)
    {c : Z.V → ℂ} (hc : State Z c) : Simulator S Z where
  obs z := T.toContinuousLinearMap.comp ((M.obs z).comp (retract T)) + c z • outside T
  unital w := by
    change T (M.obs 0 (retract T w)) + c 0 • outside T w = _
    rw [M.unital,hc.2,one_smul,outside_apply,add_sub_cancel]
  cp {L} v := by
    have h (i j : L) (z : Z.V) :
        ⟪v i,T (M.obs z (retract T (v j))) + c z • outside T (v j)⟫_ℂ =
        ⟪retract T (v i),M.obs z (retract T (v j))⟫_ℂ +
          c z * ⟪outside T (v i),outside T (v j)⟫_ℂ := by
      rw [inner_add_right,inner_smul_right,outside_inner,← inner_conj_symm,← inner_retract,
        inner_conj_symm]
    change Normal Z (fun i j z => ⟪v i,T (M.obs z (retract T (v j))) +
      c z • outside T (v j)⟫_ℂ)
    simp_rw [h]
    have hm := M.cp (fun i => retract T (v i))
    refine ⟨fun i j => (hm.cont i j).add ((hc.1.cont () ()).mul continuous_const),?_⟩
    intro I _ a x
    convert (hm.pos a x).add (psd_prod (hc.1.pos (fun _ => ()) x)
      ((Form.vacuum_positive K).gram (fun i => outside T (v (a i))))) using 1
    ext i j
    simp only [Matrix.add_apply,Matrix.of_apply,mul_add,mul_assoc]
    rfl
  commutes x z w := by
    change T (M.obs z (retract T (S.W x w))) + c z • outside T (S.W x w) =
      S.W x (T (M.obs z (retract T w)) + c z • outside T w)
    rw [outside_apply,outside_apply,adjoint_intertwine T hx ht,M.commutes,ht,ht,
      map_add,map_smul,map_sub]

lemma inflate_apply (T : H →ₗᵢ[ℂ] K) (hx : Law X)
    (ht : ∀ x w, T (R.W x w) = S.W x (T w)) (M : Simulator R Z)
    {c : Z.V → ℂ} (hc : State Z c) (z : Z.V) (w : H) :
    (inflate T hx ht M hc).obs z (T w) = T (M.obs z w) := by
  change T (M.obs z (retract T (T w))) + c z • outside T (T w) = _
  rw [outside_apply,retract_apply,sub_self,smul_zero,add_zero]

omit [CompleteSpace H] in
lemma regular_pair (W : Regular (X.prod Z) H) (hx : Law X) (hz : Law Z)
    (x : X.V) (z : Z.V) (w : H) :
    W.left.W x (W.right.W z w) = W.W (x,z) w := by
  refine (W.mul (x,0) (0,z) w).trans ?_
  change (X.phase 0 x * Z.phase z 0) • W.W (x+0,(0:Z.V)+z) w = _
  rw [hx.left_zero,hz.right_zero,mul_one,one_smul,add_zero,zero_add]

theorem State.simulator {g : (X.prod Z).V → ℂ} (hg : State (X.prod Z) g)
    (hx : Law X) (hz : Law Z) {v : H} (hv : Purifies R v (fun x => g (x,0))) :
    ∃ M : Simulator R Z, ∀ x z, ⟪v,R.W x (M.obs z v)⟫_ℂ = g (x,z) := by
  obtain ⟨L,_,_,_,W,w,hw⟩ := hg.purifies (hx.prod hz)
  have hl : Purifies W.left w (fun x => g (x,0)) :=
    ⟨hw.unit,fun x => hw.coeff (x,0)⟩
  have hr : Purifies W.right w (fun z => g (0,z)) :=
    ⟨hw.unit,fun z => hw.coeff (0,z)⟩
  let f (x : X.V) := g (x,0)
  have hf : Normal X (fun _ _ : Unit => f) := (hv.state hx).1
  let : Fact (PositiveKernel (gram X f)) := ⟨hf.positiveKernel⟩
  obtain ⟨P,hp⟩ := hf.translation hx
  obtain ⟨T,ht,htw⟩ := hv.embed hx P hp
  obtain ⟨J,hj,hjw⟩ := hl.embed hx P hp
  let u := ray (gram X f) ((),0)
  let M := compressTwin J W hx hz hjw
  refine ⟨inflate T hx htw M (hr.state hz),fun x z => ?_⟩
  have htu : T u = v := ht
  have hju : J u = w := hj
  rw [← htu,inflate_apply,← htw,T.inner_map_map]
  change ⟪u,P.W x (retract J (W.right.W z (J u)))⟫_ℂ = _
  rw [← adjoint_intertwine J hx hjw,inner_retract,hju,regular_pair W hx hz]
  exact hw.coeff _

end GaussianActivation.OneWay
end
