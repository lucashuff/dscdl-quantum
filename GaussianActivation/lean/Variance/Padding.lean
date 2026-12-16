module

public import Variance.Converse
public import Variance.Tensor

@[expose] public section

noncomputable section
namespace Variance.Padding
open Channel Matrix Converse
open scoped ComplexConjugate
variable {A B C G P Q I J R : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype G]
    [Fintype P] [Fintype Q] [Fintype I] [Fintype J] [Fintype R]

/-- Adjoin a fixed basis vector and reindex. Its adjoint is a Kraus
operator of the operation that discards the unused output. -/
def insertAt [DecidableEq P] (e : (A × C) ≃ P) (c : C) : Matrix P A ℂ :=
  of fun p a => if p = e (a,c) then 1 else 0

omit [Fintype A] [Fintype C] [Fintype B] in
lemma extract [DecidableEq P] (e : (A × C) ≃ P) (c : C) (T : Matrix P B ℂ)
    (a : A) (b : B) : ((insertAt e c)ᴴ * T) a b = T (e (a,c)) b := by
  simp [Matrix.mul_apply,insertAt]

omit [Fintype A] [Fintype C] [Fintype B] in
lemma insert_entry [DecidableEq P] (e : (A × C) ≃ P) (c : C) (T : Matrix B P ℂ)
    (b : B) (a : A) : (T * insertAt e c) b a = T b (e (a,c)) := by
  simp [Matrix.mul_apply,insertAt]

omit [Fintype A] [Fintype C] in
lemma isometry [DecidableEq A] [DecidableEq P] (e : (A × C) ≃ P) (c : C) :
    (insertAt e c)ᴴ * insertAt e c = 1 := by
  ext a a'
  rw [extract]
  simp [insertAt,Matrix.one_apply]

omit [Fintype P] in
lemma complete [DecidableEq P] (e : (A × C) ≃ P) :
    ∑ c, insertAt e c * (insertAt e c)ᴴ = 1 := by
  ext i j
  obtain ⟨⟨a,c⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,d⟩,rfl⟩ := e.surjective j
  classical
  simp [Matrix.sum_apply, Matrix.mul_apply,insertAt,Matrix.one_apply,ite_and]
  by_cases ha : a = b <;> by_cases hc : c = d <;> simp [ha, hc, eq_comm]

omit [Fintype P] in
lemma forget [DecidableEq P] (e : (A × C) ≃ P)
    (V : J → Matrix B A ℂ) (T : Op B) :
    pull (fun j : C × J => V j.2 * (insertAt e j.1)ᴴ) T =
      ∑ c, insertAt e c * pull V T * (insertAt e c)ᴴ := by
  simp only [pull_apply,Fintype.sum_prod_type,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

omit [Fintype A] in
lemma change_labels (e : I ≃ J) (K : J → Matrix B A ℂ) (T : Op B) :
    pull (K ∘ e) T = pull K T := e.sum_comp (fun i => (K i)ᴴ * T * K i)

omit [Fintype A] in
lemma precompose (U : I → Matrix B A ℂ) (E : Matrix C B ℂ) (T : Op C) :
    pull (fun i => E * U i) T = pull U (Eᴴ * T * E) := by
  simp only [pull_apply,conjTranspose_mul,Matrix.mul_assoc]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [DecidableEq P] [DecidableEq Q]

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [Fintype G] [Fintype I] [Fintype J] [Fintype R] in
lemma factor {K : I → Matrix B A ℂ} {L : J → Matrix G C ℂ} {H : R → Matrix Q P ℂ}
    (ea : (A × C) ≃ P) (eb : (B × G) ≃ Q) (ei : (I × J) ≃ R)
    (hh : ∀ i j b d a c, H (ei (i,j)) (eb (b,d)) (ea (a,c)) = K i b a * L j d c)
    (i : I) (j : J) (c : C) (d : G) :
    (insertAt eb d)ᴴ * H (ei (i,j)) * insertAt ea c = L j d c • K i := by
  ext b a
  rw [insert_entry,extract,hh,Matrix.smul_apply,smul_eq_mul,mul_comm]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype C] in
theorem recover {K : I → Matrix B A ℂ} {L : J → Matrix G C ℂ} {H : R → Matrix Q P ℂ}
    (ea : (A × C) ≃ P) (eb : (B × G) ≃ Q) (ei : (I × J) ≃ R)
    (hh : ∀ i j b d a c, H (ei (i,j)) (eb (b,d)) (ea (a,c)) = K i b a * L j d c)
    (hL : ∑ j, (L j)ᴴ * L j = 1) (c : C) (T : Op B) :
    (insertAt ea c)ᴴ * pull H (∑ d, insertAt eb d * T * (insertAt eb d)ᴴ) * insertAt ea c =
    pull K T := by
  have h1 : ∑ j, ∑ d, star (L j d c) * L j d c = 1 := by
    simpa only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply, Matrix.one_apply_eq]
      using congrArg (fun M => M c c) hL
  rw [← change_labels ei H,pull_apply,pull_apply,Fintype.sum_prod_type]
  simp only [Function.comp_apply,Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, ∑ d, (star (L j d c)*L j d c) • ((K i)ᴴ*T*K i) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro d _
      have h := congrArg (fun N => Nᴴ * T * N) (factor ea eb ei hh i j c d)
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_smul,
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc,mul_comm (L j d c) (star (L j d c))] using h
    _ = _ := by simp only [← Finset.sum_smul, h1, one_smul]

omit [Fintype C] in
/-- Any code on one factor runs through the joint product by fixing
the other input and discarding its output. A simultaneous relabelling
of the input, output and Kraus bases is allowed. -/
theorem extension {K : I → Matrix B A ℂ} {L : J → Matrix G C ℂ} {H : R → Matrix Q P ℂ}
    (ea : (A × C) ≃ P) (eb : (B × G) ≃ Q) (ei : (I × J) ≃ R)
    (hh : ∀ i j b d a c, H (ei (i,j)) (eb (b,d)) (ea (a,c)) = K i b a * L j d c)
    (hL : ∑ j, (L j)ᴴ * L j = 1) (c : C)
    {n k : ℕ} {r s ε : ℝ} (hrs : r*n ≤ s*k) (h : sends K k s ε) :
    sends H n r ε := by
  obtain ⟨D,E,F,U,V,hU,hV,hD,hr,hx⟩ := h
  let e := (Fintype.equivFin (G × Fin F)).symm
  let V' : G × Fin F → Matrix (Fin D) Q ℂ := fun j => V j.2 * (insertAt eb j.1)ᴴ
  refine ⟨D,E,Fintype.card (G × Fin F),fun i => insertAt ea c * U i,V' ∘ e,?_,?_,hD,
    (mul_le_mul_of_nonneg_right hrs (Real.log_nonneg (by norm_num))).trans hr,?_⟩
  · have hp := precompose U (insertAt ea c) 1
    rw [Matrix.mul_one,isometry,pull_one _ hU] at hp
    simpa only [pull_apply, Matrix.mul_one] using hp
  · have hp := change_labels e V' 1
    rw [show pull V' 1 = _ from forget eb V 1,pull_one _ hV] at hp
    simpa only [pull_apply,Matrix.mul_one,complete] using hp
  · intro x h1
    rw [precompose,change_labels e V',show pull V' (pure x) = _ from forget eb V _,
      recover ea eb ei hh hL]
    exact hx x h1

end Variance.Padding
end

noncomputable section
namespace Variance.Padding
open Channel Tensor Matrix Converse Filter

variable {n b k l : ℕ}
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] {K : I → Matrix B A ℂ}

/-- Reindex grouped tensor coordinates, keeping the remaining slots. -/
def slots (e : (Fin k × Fin b ⊕ Fin l) ≃ Fin n) (X : Type*) :
    ((Fin k → Fin b → X) × (Fin l → X)) ≃ (Fin n → X) :=
  ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans (Equiv.arrowCongr e (Equiv.refl _))

lemma left_entry (e : (Fin k × Fin b ⊕ Fin l) ≃ Fin n) {X : Type*}
    (a : Fin k → Fin b → X) (c : Fin l → X) (i : Fin k) (j : Fin b) :
    slots e X (a,c) (e (.inl (i,j))) = a i j := by
  change Sum.elim (Function.uncurry a) c (e.symm (e _)) = _
  rw [e.symm_apply_apply]; rfl

lemma right_entry (e : (Fin k × Fin b ⊕ Fin l) ≃ Fin n) {X : Type*}
    (a : Fin k → Fin b → X) (c : Fin l → X) (i : Fin l) :
    slots e X (a,c) (e (.inr i)) = c i := by
  change Sum.elim (Function.uncurry a) c (e.symm (e _)) = _
  rw [e.symm_apply_apply]; rfl

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype I] in
lemma grouped (e : (Fin k × Fin b ⊕ Fin l) ≃ Fin n) (K : I → Matrix B A ℂ)
    (i : Fin k → Fin b → I) (j : Fin l → I) (y : Fin k → Fin b → B) (d : Fin l → B)
    (x : Fin k → Fin b → A) (c : Fin l → A) :
    family (Fin n) K (slots e I (i,j)) (slots e B (y,d)) (slots e A (x,c)) =
      family (Fin k) (family (Fin b) K) i y x * family (Fin l) K j d c := by
  simp only [family,pack,of_apply]
  rw [← e.prod_comp, Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [left_entry,right_entry]

theorem reuse [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1) {r s ε : ℝ}
    (hn : k*b+l=n) (hrs : r*n ≤ s*k)
    (h : sends (family (Fin k) (family (Fin b) K)) k s ε) :
    sends (family (Fin n) K) n r ε := by
  let e : (Fin k × Fin b ⊕ Fin l) ≃ Fin n := Fintype.equivOfCardEq (by simp [hn])
  obtain ⟨a⟩ := ‹Nonempty A›
  exact extension (slots e A) (slots e B) (slots e I) (grouped e K)
    (trace_preserving hK) (fun _ => a) hrs h

lemma room (hb : 0 < b) {r s : ℝ} (hs : 0 < s) (hr : r*b < s) :
    ∀ᶠ n : ℕ in atTop, r*n ≤ s*(n/b : ℕ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (s*b/(s-r*b))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : s*b < (n:ℝ)*(s-r*b) := (div_lt_iff₀ (sub_pos.mpr hr)).mp
    (hN.trans_le (by exact_mod_cast hn))
  have h2 : (↑(n/b) : ℝ) * b + (↑(n%b) : ℝ) = n := by exact_mod_cast Nat.div_add_mod' n b
  have h3 : (↑(n%b) : ℝ) < b := by exact_mod_cast Nat.mod_lt n hb
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < b by positivity)
  linarith only [h1, mul_lt_mul_of_pos_left h3 hs, congrArg (s * ·) h2]

/-- A channel used in groups of b contributes every smaller rescaled
rate, including at lengths which are not multiples of b. -/
theorem ungroup [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1) (hb : 0 < b)
    {r s : ℝ} (hs : 0 < s) (hr : r*b < s)
    (h : achievable (fun k => family (Fin k) (family (Fin b) K)) s) :
    achievable (fun n => family (Fin n) K) r := by
  intro ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h ε hε)
  filter_upwards [eventually_ge_atTop (k*b),room hb hs hr] with n hn hn'
  exact reuse hK (Nat.div_add_mod' n b) hn' (hk (n/b) ((Nat.le_div_iff_mul_le hb).mpr hn))

end Variance.Padding
end
