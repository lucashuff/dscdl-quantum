module

public import GaussianActivation.Exponents

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Matrix Fixed
open scoped InnerProductSpace ComplexConjugate

/-- All finite auxiliary experiments allowed here have an actual
energy-bounded preparation and a physical referenced readout. -/
def alphabet (κ : ℝ) : Alphabet := Boson.Gate (wire κ)

theorem implements (κ : ℝ) : Boson.Implements (wire κ) (alphabet κ) := fun _ _ h => h

structure Collection {I : Type} (H : Device) (κ w θ p d : ℝ) (n J : ℕ) (o : I → Offset) where
  U : ℕ → H.In
  ref : H.In
  unit : ‖ref‖ = 1
  filters : ∀ j : I, Dyad H n J U
    (bankCost κ θ p d (setting κ w) (smallOffset (z κ w) (o j) n))
  hit : ∀ j, ⟪H.ev 1 ref,H.ev (filters j).L (U 0)⟫_ℂ =
      (GaussianActivation.hit (z κ w) (near (z κ w) (angle κ θ) p n (o j)):ℂ)
  gram : ∀ j l, ⟪H.ev (filters j).L (U 0),H.ev (filters l).L (U 0)⟫_ℂ =
      (kernel (o j) (o l):ℂ)

set_option maxHeartbeats 1200000 in
/-- All levels and all dyads are realized in the same finite device.
The extra input label is the translated target at t b. -/
theorem collect {I : Type} [Fintype I] (T : Alphabet) {κ w : ℝ} (hk : 0 < κ) (hw : 0 < w)
    (θ p d : ℝ) {n : ℕ} (hn : 0 < n) (J : ℕ) (o : I → Offset) :
    ∃ H, Uses (parallel T (alphabet κ)) H ∧ Nonempty (Collection H κ w θ p d n J o) := by
  let Z := z κ w
  let M := D κ w
  let t := scale Z n
  let α := angle κ θ
  let g := move κ θ p
  let Λ := lambda κ θ p d
  let x (j : I) := sampleX α p + (smallOffset Z (o j) n).1
  let y (j : I) := sampleY M α p + (smallOffset Z (o j) n).2
  let r : Option (Fin (J+1)) → Point
    | none => t • aim p
    | some i => t • positionAt g i
  let f (i : ℕ) : Option (Fin (J+1)) := if h : i ≤ J then some ⟨i,by omega⟩ else none
  have hf (i : ℕ) (hi : i ≤ J) : r (f i) = t • positionAt g i := by
    simp only [f,dite_eq_left hi,r]
  let P (j : I × Fin 3) : Point :=
    ![t • x j.1,t • (Z⁻¹ • y j.1),t • (x j.1+g-Z⁻¹ • act M g)] j.2
  obtain ⟨S⟩ := Setup.make hk hw r P
  let : Nonempty S.A.Idx := S.A.nonempty none (by simp [Fixed.input])
  have hS := realize S ((Boson.Lab.chart (viewScale_pos hk hw)).decoder S.B) (fun _ => rfl)
  let F (j : I) := S.observe n J Λ g (x j) (Z⁻¹ • y j) f (j,0) (j,1) (j,2) hf rfl rfl rfl
  obtain ⟨hz,hu⟩ := z_range hk hw
  have hP (j : I) : P (j,0) = t • sampleX α p + (o j).1 := offset_identity hz hu hn _ _
  have hE (j : I) : envList κ w r P (f 0,j,1) = t • sampleY M α p + (o j).2 := by
    change env Z M (r (f 0)) (t • (Z⁻¹ • y j)) = _
    rw [hf 0 (Nat.zero_le _),env_scale,show positionAt g 0 = 0 by simp [positionAt],env_inverse hz]
    exact offset_identity hz hu hn _ _
  have main_eq (j : I) : S.trial.ev (F j).L (S.series n Λ g f 0) =
      pairKet (S.probe (j,0)) (S.image (f 0,j,1)) := by
    rw [S.series_zero]
    change S.trial.ev (S.test n (sq (Z⁻¹ • y j)) (j,0) (j,1)) _ = _
    rw [S.test_ev _ _ _ _ _ _ _ (hf 0 (Nat.zero_le _)) (show P (j,1) = t • (Z⁻¹ • y j) from rfl),
      show positionAt g 0 = 0 by simp [positionAt],sub_zero,sub_self,growth_zero,
      Complex.ofReal_one,one_smul]
  refine ⟨S.trial,Uses.right (T := alphabet κ) hS,
    ⟨⟨S.series n Λ g f,S.ket none,S.ket_unit _,F,?_,?_⟩⟩⟩
  · intro j
    rw [main_eq,S.leading_ip,hP,hE]
    simp only [envList,hP]
    exact congrArg Complex.ofReal (hit_translate Z M α p t (o j))
  · intro i j
    rw [main_eq,main_eq,pair_inner,S.probe_ip,S.image_ip,hP,hP,hE,hE,
      translate_coherent,translate_coherent,← Complex.ofReal_mul]
    rfl

end GaussianActivation.Strength
end
