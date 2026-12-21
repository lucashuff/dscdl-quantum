module

public import GaussianActivationFull.GaussianState

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    {X Y : System} (C : Chart X A) (D : Chart Y B)

variable {n : ℕ}

def quadChart (n : ℕ) := standard (stdOrthonormalBasis ℂ (Quad n))
def oneChart := standard (fun _ : Unit => (1:ℂ))

def splitModes (n : ℕ) : Quad (n+1) ≃ₗ[ℝ] WithLp 2 (ℂ × Quad n) :=
  (((unpack (n+1)).trans prepend.symm).trans
    ((LinearEquiv.refl ℝ ℂ).prodCongr (unpack n).symm)).trans
    (WithLp.linearEquiv 2 ℝ (ℂ × Quad n)).symm

lemma split_zero (x : Quad (n+1)) : (splitModes n x).ofLp.1 = x 0 := rfl

lemma split_succ (x : Quad (n+1)) (i : Fin n) : (splitModes n x).ofLp.2 i = x i.succ := rfl

lemma split_omega (x y : Quad (n+1)) :
    omega _ (splitModes n x) (splitModes n y) = omega _ x y := by
  rw [omega_eq,WithLp.prod_inner_apply,Complex.add_im,split_zero,split_zero,
    PiLp.inner_apply,Complex.im_sum,omega_quad,Fin.sum_univ_succ]
  rfl

def thermalValue (ν : Fin n → ℝ) (x : Quad n) :=
  Complex.exp (-(↑(∑ i, ν i * ‖x i‖^2):ℂ) / 2)

lemma thermal_split (ν : Fin (n+1) → ℝ) (x : Quad (n+1)) :
    thermalValue ν x = Thermal.exponent (ν 0) (splitModes n x).ofLp.1 *
      thermalValue (fun i => ν i.succ) (splitModes n x).ofLp.2 := by
  rw [thermalValue,Thermal.exponent,thermalValue,← Complex.exp_add,Fin.sum_univ_succ,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,split_zero]
  simp_rw [split_succ]
  congr 1
  ring

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    {X Y : System} (C : Chart X A) (D : Chart Y B)

variable {n : ℕ}

omit [FiniteDimensional ℝ A] in
lemma vacuum_entropy : HasEntropy C.vacuum 0 :=
  pure_entropy (C.ket 0) (C.ket_self 0)

omit [FiniteDimensional ℝ A] in
lemma vacuum_characteristic (x : A) :
    C.symbol C.vacuum (C.test x) = gaussian x := by
  change (pure _ _).val (C.weyl.W (C.test x)).toContinuousLinearMap = _
  rw [pure_eval]
  exact (C.vac_eval _).trans (congrArg gaussian (C.test.symm_apply_apply x))

def Diag {Z : System} (E : Chart Z (Quad n)) (ν : Fin n → ℝ) :=
  ∃ ρ : Trace E.Space, HasEntropy ρ (∑ i, Thermal.entropy (ν i)) ∧
      ∀ x, E.symbol ρ (E.test x) = thermalValue ν x

lemma diag_step {Z : System} (E : Chart X ℂ) (F : Chart Y (Quad n))
    (G : Chart Z (Quad (n+1))) (ν : Fin (n+1) → ℝ) (h : 1 ≤ ν 0)
    (ih : Diag F (fun i => ν i.succ)) : Diag G ν := by
  obtain ⟨ρ,hρ,he⟩ := thermal_state E h
  obtain ⟨σ,hσ,hs⟩ := ih
  have hp := E.product_entropy F hρ hσ
  obtain ⟨τ,hτ,ht⟩ := entropy_move G (E.prod F) (splitModes n) split_omega 0 hp
  refine ⟨τ,?_,fun x => ?_⟩
  · rw [Fin.sum_univ_succ]
    exact hτ
  rw [ht,Chart.prod_test,Chart.product_symbol,LinearMap.zero_apply,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_mul,thermal_split]
  exact congrArg₂ (· * ·) (he _) (hs _)

lemma empty_diag (E : Chart X (Quad 0)) (ν : Fin 0 → ℝ) : Diag E ν := by
  have hz : (∑ i, Thermal.entropy (ν i)) = 0 := by simp
  refine ⟨E.vacuum,hz.symm ▸ vacuum_entropy E,fun x => ?_⟩
  change E.symbol E.vacuum (E.test x) = _
  rw [show x = 0 from Subsingleton.elim _ _,map_zero,E.symbol_zero,E.tr_vacuum]
  simp [thermalValue]

theorem diagonal_exists (ν : Fin n → ℝ) (h : ∀ i, 1 ≤ ν i) : Diag (quadChart n) ν := by
  induction n with
  | zero => exact empty_diag _ ν
  | succ n ih => exact diag_step oneChart (quadChart n) _ ν (h 0) (ih _ (fun i => h i.succ))

theorem entropy_of_reduction {W : Cross A} (R : Reduction W (omega A) n)
    (h : ∀ i, 1 ≤ R.ν i) {ρ : Trace C.Space} {d : A →ₗ[ℝ] ℝ}
    (hρ : HasGaussian C W d ρ) :
    HasEntropy ρ (∑ i, Thermal.entropy (R.ν i)) := by
  obtain ⟨σ,hs,he⟩ := diagonal_exists R.ν h
  obtain ⟨τ,ht,hτ⟩ := entropy_move C (quadChart n) R.quad R.canonical d hs
  have hh : ρ = τ := by
    apply C.injective
    funext x
    obtain ⟨x,rfl⟩ := C.test.surjective x
    rw [hρ.2 x,hτ,he,characteristic,thermalValue,← Complex.exp_add,add_comm,R.real]
    simp only [ip_square,Complex.ofReal_re]
    rfl
  rwa [hh]

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    {X Y : System} (C : Chart X A) (D : Chart Y B)

variable {n : ℕ}

lemma pure_change (E : Chart Y B) (F : A ≃ₗ[ℝ] B) (hc : ∀ x y,
    omega B (F x) (F y) = omega A x y) :
    ∃ v : C.Space, HasGaussian C ((metric B).compl₁₂ F.toLinearMap F.toLinearMap) 0 (pure v v) := by
  let G := change C E F hc 0
  obtain ⟨U,hU⟩ := C.implement E G
  let v := U.symm (E.ket 0)
  have hv : ⟪v,v⟫_ℂ = 1 := (U.symm.inner_map_map (E.ket 0) (E.ket 0)).trans (E.ket_self 0)
  refine ⟨v,(pure_entropy v hv).1,fun x => ?_⟩
  have he := C.implemented_symbol E G hU E.vacuum (C.test x)
  unfold G at he
  rw [change_gain,change_shift,vacuum_characteristic,LinearMap.zero_apply,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,one_mul,Chart.vacuum,push_pure] at he
  refine he.trans ?_
  rw [characteristic,LinearMap.zero_apply,Complex.ofReal_zero,
    zero_mul,add_zero,gaussian]
  change _ = Complex.exp (-((metric B (F x) (F x)):ℂ)/2)
  rw [metric_self,Complex.ofReal_pow]

theorem pure_floor {W : Cross A} (R : Reduction W (omega A) n) :
    ∃ v : C.Space, HasGaussian C R.floor 0 (pure v v) :=
  pure_change C (quadChart n) R.quad R.canonical

theorem smaller_pure {W : Cross A} (h : Covers W (omega A)) :
    ∃ (F : Cross A) (v : C.Space), Covers F (omega A) ∧
      (∀ x, F x x ≤ W x x) ∧ HasGaussian C F 0 (pure v v) := by
  obtain ⟨n,R,hr⟩ := williamson (omega_canonical A) h
  obtain ⟨v,hv⟩ := pure_floor C R
  exact ⟨R.floor,v,R.floor_cover,R.floor_le hr,hv⟩

end GaussianActivation.Williamson

end
