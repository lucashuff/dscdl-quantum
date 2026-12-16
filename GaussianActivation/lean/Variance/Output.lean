module

public import Variance.Receiver
public import Variance.Windows
public import Variance.Words

@[expose] public section

noncomputable section
namespace Variance.Output

open Real Scales Budget MeasureTheory Windows Variance.Normal Receiver Entropy
variable {p l b e : Type*} [Fintype p] [Fintype l] [Fintype b] [Fintype e]
    [DecidableEq p] [DecidableEq l] [DecidableEq b] [DecidableEq e]
    {F : p → Matrix b b ℂ} {E : l → Matrix b b ℂ}
    {M η a y z j r d v : ℝ}

/-- The two finite resolutions are those of momentum and position, in that order. -/
def sample (η j : ℝ) (P : p → ℝ) (L : l → ℝ) :=
  modulate (fun i => P i/(2*j)) (fun i => pulse η (L i))

def read (η j : ℝ) (F : p → Matrix b b ℂ) (E : l → Matrix b b ℂ)
    (P : p → ℝ) (L : l → ℝ) (X : Matrix b e ℂ) :=
  field (sample η j P L) (pieces F E) X

/-- A finite pair of coefficient matrices, before receiver processing.
The hypotheses compare only their mass and three scalar kernels. -/
theorem finite_gap (h : 10000 ≤ M) (hη : 0 < η)
    (ha : 0 ≤ a) (ha' : a ≤ M) (hy : 0 < y) (hy' : y ≤ 1)
    (hr : 1/M ≤ r) (he : r = 1-a*y) (hj : 1/M ≤ j)
    (ht : 1/M ≤ y/r) (ht' : y/r ≤ M)
    (hd : d = (a-z)/(2*j^2)) (hv : v = (a/r-(a-z)/j^2)/4)
    (hd₁ : 1/M ≤ d) (hd₂ : d ≤ M) (hv₁ : 1/M ≤ v) (hv₂ : v ≤ M)
    (hF : Resolution F) (hE : Resolution E) (P : p → ℝ) (L : l → ℝ)
    (X Y : Matrix b e ℂ)
    (hw : |weight X Y - ∫ q, density 1 q * (Words.joint M a q)^2| ≤ error M)
    (hX : Words.conforms M y z j (Words.plus M a) (read η j F E P L X))
    (hY : Words.conforms M y z j (Words.minus M a) (read η j F E P L Y))
    (hZ : Words.conforms M y z j (Words.joint M a) (read η j F E P L (X+Y))) :
    ∃ hp : 0 < weight X Y, 1 / size M < coherent X Y hp := by
  have hm : 0 < M := by linarith
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hvp : 0 < v := lt_of_lt_of_le (by positivity) hv₁
  have hb := Words.bounds h ha ha' hw
  have hp : 0 < weight X Y := by linarith [hb.1]
  let w := fun i => P i/(2*j)
  let g := fun i => pulse η (L i)
  have hg (i) : Continuous (g i) := pulse_cont _ _
  have hc (i) : Continuous (sample η j P L i) := mod_continuous w hg i
  have hL : 0 ≤ 4*reach M := by unfold reach; linarith [cutoff_ge M]
  refine ⟨hp, original_gap h hd₁ hd₂ hv₁ hv₂ hrp (by nlinarith) hL
    (mod_sq w hg fun _ => pulse_int hη _) hc (pieces F E)
    (modulated_complete hF hE w (g := g) fun _ => pulse_mass hη _)
    X Y hp hb.2 ?_ ?_⟩
  · exact Words.ideal h hr hj hy ht ht' he hd hv hd₂ hv₂ hvp hZ
  · exact Words.correct h hy hy' hrp ht' he hw
      (continuous_field hc (pieces F E) X) (continuous_field hc (pieces F E) Y) hX hY

end Variance.Output
end
