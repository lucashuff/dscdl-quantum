module

public import GaussianActivation.CodeTransfer

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Matrix
open scoped ComplexOrder InnerProductSpace ComplexConjugate

variable {A I L : Type} [Fintype I]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def moment (a b t : A) := (Form.vacuum A) a t - (Form.vacuum A) t b

def coherentIn (a b t : A) :=
  coh a b * Complex.exp (moment a b t - (Form.vacuum A) t t / 2)

@[simp] lemma coherentIn_zero (a b : A) : coherentIn a b 0 = coh a b := by
  simp [coherentIn,moment]

lemma coherentIn_line (a b x : A) :
    (fun t : ℝ => coherentIn a b (t • x)) =
      gaussianLine (coh a b) (moment a b x) ((Form.vacuum A) x x) := by
  funext t
  simp only [coherentIn,moment,gaussianLine,Form.smul,Form.smul_right]
  congr 2
  ring

lemma coherentIn_ctrl (a b x y : A) :
    Complex.exp (skew (Form.vacuum A) x y) * coherentIn a b (y-x) =
      ctrl (LinearMap.id (R := ℝ)) (Form.vacuum A) a b x y := by
  simp only [skew,coherentIn,coh,moment,Form.corr,ctrl,Form.delta,Form.sub,
    Form.sub_right,LinearMap.id_apply,← Complex.exp_add]
  congr 1
  ring

theorem coherentIn_normal (e : I → A) (a : L → A) :
    Normal (modes e) (fun i j x => coherentIn (a i) (a j) x) := by
  refine ⟨?_,?_⟩
  · intro i j
    change Continuous (coherentIn (a i) (a j) : A → ℂ)
    unfold coherentIn moment
    change Continuous (fun t : A => coh (a i) (a j) * Complex.exp
      (⟪a i,t⟫_ℂ - ⟪t,a j⟫_ℂ - ⟪t,t⟫_ℂ / 2))
    fun_prop
  intro T _ u x
  have h : ((Form.vacuum A).minus ((Form.vacuum A).pull (LinearMap.id (R := ℝ)))).Positive := by
    intro p q
    simp [Form.minus_apply,Form.pull_apply]
  convert ctrl_psd _ _ h (fun i => a (u i)) x using 1
  ext i j
  exact coherentIn_ctrl _ _ _ _

lemma axis_pair (a b e : A) (he : ‖e‖ = 1) :
    (coh a b * ((Form.vacuum A) e e - moment a b e ^ 2 - 1) / 4) +
    (coh a b * ((Form.vacuum A) (Complex.I • e) (Complex.I • e) -
      moment a b (Complex.I • e) ^ 2 - 1) / 4) =
    (⟪a,e⟫_ℂ * ⟪e,b⟫_ℂ) * coh a b := by
  have hz : (Form.vacuum A) e e = 1 := ip_one he
  have hi : (Form.vacuum A) (Complex.I • e) (Complex.I • e) = 1 :=
    ip_one (by rw [norm_smul,Complex.norm_I,he,one_mul])
  have hu : moment a b (Complex.I • e) = Complex.I * (⟪a,e⟫_ℂ + ⟪e,b⟫_ℂ) := by
    change ⟪a,Complex.I • e⟫_ℂ - ⟪Complex.I • e,b⟫_ℂ = _
    rw [inner_smul_left,inner_smul_right,Complex.conj_I]
    ring
  rw [hz,hi,hu,mul_pow,Complex.I_sq]
  change coh a b * (1-(⟪a,e⟫_ℂ - ⟪e,b⟫_ℂ)^2-1)/4 + _ = _
  ring

theorem coherentIn_energy (e : OrthonormalBasis I ℂ A) (a b : A) :
    HasEnergy (modes e) (coherentIn (A := A) a b) (photons a b) := by
  let v : I ⊕ I → A := Sum.elim e (fun i => Complex.I • e i)
  let l : (modes e).Axis → ℂ := fun i => moment a b (v i)
  let q : (modes e).Axis → ℂ := fun i => (Form.vacuum A) (v i) (v i)
  have he := energy_gaussian (X := modes e) (f := coherentIn (A := A) a b)
    (l := l) (q := q) (coherentIn_zero a b) (fun i => by
      change I ⊕ I at i
      cases i <;> exact coherentIn_line _ _ _)
  have hsum : ∑ i : I ⊕ I, coh a b * (q i-l i^2-1)/4 = photons a b := by
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib,photons,
      ← e.sum_inner_mul_inner a b,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => axis_pair _ _ _ (e.orthonormal.norm_eq_one i))
  exact Eq.mp (congrArg (HasEnergy (modes e) (coherentIn (A := A) a b)) hsum) he

theorem vacuum (e : OrthonormalBasis I ℂ A) : HasVacuum (modes e) := by
  refine ⟨coherentIn (A := A) 0 0,coherentIn_normal e (fun _ : Unit => 0),
    (coherentIn_zero (0:A) 0).trans (coh_self _),?_⟩
  simpa [photons] using coherentIn_energy e 0 0

end GaussianActivation.Boson
end
