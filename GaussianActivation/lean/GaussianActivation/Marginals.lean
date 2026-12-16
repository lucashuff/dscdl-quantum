module

public import GaussianActivation.Intertwining

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open scoped InnerProductSpace

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {X Y Z : System}

def Regular.left (W : Regular (Y.prod Z) H) : Regular Y H where
  W y := W.W (y,0)
  zero := W.zero
  mul x y v := by
    refine (W.mul (x,0) (y,0) v).trans ?_
    change (Y.phase y x * Z.phase 0 0) • W.W (x+y,(0:Z.V)+0) v = _
    rw [Z.diag,mul_one,zero_add]
  cont v := (W.cont v).comp (continuous_id.prodMk continuous_const)

def Regular.right (W : Regular (Y.prod Z) H) : Regular Z H where
  W z := W.W (0,z)
  zero := W.zero
  mul x y v := by
    refine (W.mul (0,x) (0,y) v).trans ?_
    change (Y.phase 0 0 * Z.phase y x) • W.W ((0:Y.V)+0,x+y) v = _
    rw [Y.diag,one_mul,zero_add]
  cont v := (W.cont v).comp (continuous_const.prodMk continuous_id)

lemma Regular.commute (W : Regular (Y.prod Z) H) (hy : Law Y) (hz : Law Z)
    (x : Y.V) (z : Z.V) (v : H) :
    W.right.W z (W.left.W x v) = W.left.W x (W.right.W z v) := by
  change W.W (0,z) (W.W (x,0) v) = W.W (x,0) (W.W (0,z) v)
  refine (W.mul (0,z) (x,0) v).trans (Eq.trans ?_ (W.mul (x,0) (0,z) v).symm)
  change (Y.phase x 0 * Z.phase 0 z) • W.W ((0:Y.V)+x,z+0) v =
    (Y.phase 0 x * Z.phase z 0) • W.W (x+0,(0:Z.V)+z) v
  rw [hy.right_zero,hz.left_zero,hy.left_zero,hz.right_zero,zero_add,add_zero,add_zero,zero_add]

end GaussianActivation.Boson
end
