module

public import GaussianActivation.GramExtension

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open scoped InnerProductSpace ComplexConjugate

/-- Alternating continuous bicharacter for the multiplier of W(x)*W(y).
All physical systems and their tensor products satisfy this law. -/
structure Law (X : System) : Prop where
  cont : Continuous fun xy : X.V × X.V => X.phase xy.1 xy.2
  left : ∀ x y z, X.phase (x+y) z = X.phase x z * X.phase y z
  right : ∀ x y z, X.phase x (y+z) = X.phase x y * X.phase x z
  swap : ∀ x y, X.phase y x = conj (X.phase x y)

variable {X Y : System}

theorem modes_law {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype I] (e : I → V) : Law (modes e) := by
  have he (x y : V) : (modes e).phase x y =
      Complex.exp ((⟪x,y⟫_ℂ).im * Complex.I) := by
    change Complex.exp (skew (Form.vacuum V) x y) = _
    rw [skew_im]
    rfl
  constructor
  · change Continuous fun p : V × V => (modes e).phase p.1 p.2
    simp only [he]
    fun_prop
  · intro x y z
    change V at x y z
    change (modes e).phase (x+y) z = _
    simp only [he,inner_add_left,Complex.add_im,Complex.ofReal_add,add_mul,Complex.exp_add]
  · intro x y z
    change V at x y z
    change (modes e).phase x (y+z) = _
    simp only [he,inner_add_right,Complex.add_im,Complex.ofReal_add,add_mul,Complex.exp_add]
  intro x y
  change V at x y
  rw [he,he,← inner_conj_symm,Complex.conj_im,Complex.ofReal_neg,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul]

theorem Law.prod (h : Law X) (k : Law Y) : Law (X.prod Y) where
  cont := (h.cont.comp (continuous_fst.fst.prodMk continuous_snd.fst)).mul
    (k.cont.comp (continuous_fst.snd.prodMk continuous_snd.snd))
  left := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨x,y⟩
    exact (congrArg₂ (· * ·) (h.left a c x) (k.left b d y)).trans (mul_mul_mul_comm ..)
  right := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨x,y⟩
    exact (congrArg₂ (· * ·) (h.right a c x) (k.right b d y)).trans (mul_mul_mul_comm ..)
  swap := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    exact (congrArg₂ (· * ·) (h.swap a c) (k.swap b d)).trans (map_mul _ _ _).symm

theorem Law.unit : Law System.unit :=
  ⟨continuous_const,fun _ _ _ => (one_mul _).symm,fun _ _ _ => (one_mul _).symm,
    fun _ _ => (map_one _).symm⟩

theorem Block.law {U V : System} {N : Wire X Y} {M : Wire U V} {n : ℕ}
    (h : Block N M n) (hx : Law X) (hy : Law Y) : Law U ∧ Law V := by
  induction h with
  | zero => exact ⟨Law.unit,Law.unit⟩
  | one => exact ⟨hx,hy⟩
  | tensor a b ha hb => exact ⟨ha.1.prod hb.1,ha.2.prod hb.2⟩

lemma Law.collapse (h : Law X) (x y : X.V) : X.phase x y * X.phase y x = 1 := by
  rw [h.swap x y,Complex.mul_conj',X.unit_phase]
  norm_num

lemma Law.right_zero (h : Law X) (x : X.V) : X.phase x 0 = 1 := by
  have hw := h.right x x 0
  rwa [add_zero,X.diag,one_mul,eq_comm] at hw

lemma Law.left_zero (h : Law X) (x : X.V) : X.phase 0 x = 1 := by
  rw [h.swap,h.right_zero,map_one]

lemma Law.subtract (h : Law X) (x y : X.V) : X.phase x (y-x) = X.phase x y := by
  simpa only [sub_add_cancel,X.diag,mul_one] using (h.right x (y-x) x).symm

end GaussianActivation.Boson
end
