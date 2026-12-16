module

public import GaussianActivation.Simulation

@[expose] public section
noncomputable section
namespace GaussianActivation.Private
open Matrix Variance Variance.Channel
open scoped InnerProductSpace ComplexConjugate Kronecker ComplexOrder MatrixOrder

section Maps
variable {A B C I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J]

/-- An explicitly finite Kraus map. Subchannels need not preserve trace. -/
def Kraus (Φ : Heis A B) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (K : I → Matrix B A ℂ), Φ = pull K

omit [Fintype A] in
theorem serial (K : I → Matrix B A ℂ) (L : J → Matrix C B ℂ) :
    (pull K).comp (pull L) = pull (fun i : I × J => L i.2 * K i.1) := by
  apply LinearMap.ext
  intro T
  simp only [LinearMap.comp_apply,pull_apply,conjTranspose_mul,Matrix.sum_mul,
    Matrix.mul_sum,Fintype.sum_prod_type,Matrix.mul_assoc]

omit [Fintype A] in
theorem Kraus.pullback (K : I → Matrix B A ℂ) : Kraus (pull K) :=
  ⟨I,inferInstance,K,rfl⟩

omit [Fintype A] in
theorem Kraus.comp {Φ : Heis A B} {Ψ : Heis B C} (h : Kraus Φ) (k : Kraus Ψ) :
    Kraus (Φ.comp Ψ) := by
  obtain ⟨I,_,K,rfl⟩ := h
  obtain ⟨J,_,L,rfl⟩ := k
  rw [serial]
  exact .pullback _

theorem Kraus.positive {Φ : Heis A B} (h : Kraus Φ) {X : Mat B} (hx : X.PosSemidef) :
    (Φ X).PosSemidef := by
  obtain ⟨I,_,K,rfl⟩ := h
  exact pull_positive _ hx

def Binary (Φ Ψ : Heis A B) := Kraus Ψ ∧ Kraus (Φ-Ψ)

/-- A binary measurement on the environment, in instrument form. -/
def Side (Φ : Heis A B) [DecidableEq B] (T : Mat A) : Prop :=
  ∃ Ψ, Binary Φ Ψ ∧ Ψ 1 = T

omit [Fintype A] in
theorem Binary.pre {Φ Ψ : Heis B C} {Λ : Heis A B} (h : Binary Φ Ψ) (k : Kraus Λ) :
    Binary (Λ.comp Φ) (Λ.comp Ψ) := by
  exact ⟨k.comp h.1,by rw [← LinearMap.comp_sub]; exact k.comp h.2⟩

omit [Fintype A] in
theorem Binary.post {Φ Ψ : Heis A B} {Λ : Heis B C} (h : Binary Φ Ψ) (k : Kraus Λ) :
    Binary (Φ.comp Λ) (Ψ.comp Λ) := by
  exact ⟨h.1.comp k,by rw [← LinearMap.sub_comp]; exact h.2.comp k⟩

theorem Side.sandwich [DecidableEq B] [DecidableEq C] {Φ : Heis A B} {T : Mat A}
    (h : Side Φ T) {X : Type} [Fintype X] (U : I → Matrix A X ℂ)
    (V : J → Matrix C B ℂ) (hv : ∑ i, (V i)ᴴ * V i = 1) :
    Side ((pull U).comp (Φ.comp (pull V))) (pull U T) := by
  obtain ⟨Ψ,hΨ,rfl⟩ := h
  exact ⟨_,(hΨ.post (.pullback V)).pre (.pullback U),
    by simp only [LinearMap.comp_apply,pull_one _ hv]⟩

end Maps

section Measurements
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I]

def row (L : Mat B) (j : B) : Matrix B (B × B) ℂ :=
  Matrix.of fun b i => if b = i.1 then L j i.2 else 0

theorem pull_row (L T : Mat B) : pull (row L) T = T ⊗ₖ (Lᴴ * L) := by
  ext ⟨b,e⟩ ⟨c,f⟩
  rw [pull_apply]
  simp [row,Matrix.mul_apply,Matrix.sum_apply,Finset.mul_sum,apply_ite (starRingEnd ℂ),
    mul_comm,mul_left_comm]

def Effect (M : Mat B) : Prop := M.PosSemidef ∧ (1-M).PosSemidef

omit [Fintype B] in
theorem Effect.transpose {M : Mat B} (h : Effect M) : Effect Mᵀ := by
  exact ⟨h.1.transpose,by simpa using h.2.transpose⟩

omit [Fintype B] in
lemma left_kron (T : Mat B) : T ⊗ₖ (1 : Mat B) = Joint.left T := by
  ext ⟨b,e⟩ ⟨c,f⟩
  simp [Joint.left,Matrix.one_apply]

omit [Fintype B] in
lemma right_kron (T : Mat B) : (1 : Mat B) ⊗ₖ T = Joint.right T := by
  ext ⟨b,e⟩ ⟨c,f⟩
  simp [Joint.right,Matrix.one_apply]

end Measurements

/-- A compatible second output gives an exact simulation of every
receiver effect on the environment. The transpose acts on the whole POVM. -/
theorem simulate {D : Device} {t : Bool} (h : D.Extend t) {T : D.Obs} (ht : Effect T) :
    Side (pull D.K) (pull D.K T) := by
  obtain ⟨K,_,hl,hr⟩ := h.kraus
  let M := if t then Tᵀ else T
  have hm : Effect M := by cases t; exact ht; exact ht.transpose
  obtain ⟨U,hu⟩ := factor hm.1
  obtain ⟨V,hv⟩ := factor hm.2
  refine ⟨(pull K).comp (pull (row U)),⟨(Kraus.pullback K).comp (.pullback _),?_⟩,?_⟩
  · have he : pull D.K - (pull K).comp (pull (row U)) =
        (pull K).comp (pull (row V)) := by
      apply LinearMap.ext
      intro X
      rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,pull_row,pull_row,
        ← hu,← hv,← hl,← left_kron,← map_sub]
      congr 1
      ext ⟨i,j⟩ ⟨k,l⟩
      simp [mul_sub]
    rw [he]
    exact (Kraus.pullback K).comp (.pullback _)
  · rw [LinearMap.comp_apply,pull_row,← hu,right_kron,hr]
    cases t <;> simp [M]

end GaussianActivation.Private

namespace GaussianActivation.Private
open Matrix Variance Variance.Channel
open scoped InnerProductSpace ComplexConjugate ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def entry (Φ : Heis A A) (i j : A) := (Φ (single j i 1) j i).re
def defect (Φ : Heis A A) (i j : A) := entry Φ i i + entry Φ j j - 2*entry Φ i j
def prob (Φ : Heis A A) (i : A) := (Φ 1 i i).re

lemma projector (i : A) : Effect (single i i 1) := by
  constructor
  · have h := posSemidef_conjTranspose_mul_self (single i i (1:ℂ))
    simpa only [conjTranspose_single,star_one,single_mul_single_same,one_mul] using h
  · have h := posSemidef_conjTranspose_mul_self (1 - single i i (1:ℂ))
    simpa only [conjTranspose_sub,conjTranspose_one,conjTranspose_single,star_one,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,single_mul_single_same,
      one_mul,sub_self,sub_zero] using h

lemma Kraus.prob_bounds {Φ : Heis A A} (h : Kraus Φ) (i : A) :
    0 ≤ entry Φ i i ∧ entry Φ i i ≤ prob Φ i := by
  have h1 := (Complex.nonneg_iff.mp ((h.positive (projector i).1).diag_nonneg (i := i))).1
  have h2 := (Complex.nonneg_iff.mp ((h.positive (projector i).2).diag_nonneg (i := i))).1
  rw [map_sub,Matrix.sub_apply,Complex.sub_re] at h2
  exact ⟨h1,sub_nonneg.mp h2⟩

lemma Kraus.separate {Φ : Heis A A} (h : Kraus Φ) (i j : A) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^2 = entry Φ i i ∧ y^2 = entry Φ j j ∧
    (x-y)^2 ≤ defect Φ i j := by
  obtain ⟨I,_,K,rfl⟩ := h
  let f := fun i => WithLp.toLp 2 (fun k => K k i i)
  have he (a b : A) : entry (pull K) a b = (⟪f b,f a⟫_ℂ).re := by
    rw [entry,pull_choi,ip_eq]
    congr 1
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · rw [Matrix.single_apply_same,one_mul]; rfl
      · intro u _ hu
        simp [single,Ne.symm hu]
      · simp
    · intro u _ hu
      simp [single,Ne.symm hu]
    · simp
  refine ⟨‖f i‖,‖f j‖,norm_nonneg _,norm_nonneg _,?_,?_,?_⟩
  · rw [he,norm_sq_ip]
  · rw [he,norm_sq_ip]
  rw [defect,he,he,he,← norm_sq_ip,← norm_sq_ip]
  nlinarith [(Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (f j) (f i))]

lemma Kraus.defect_nonneg {Φ : Heis A A} (h : Kraus Φ) (i j : A) :
    0 ≤ defect Φ i j := by
  obtain ⟨x,y,_,_,_,_,hle⟩ := h.separate i j
  exact (sq_nonneg _).trans hle

omit [Fintype A] in
lemma prob_one {Φ : Heis A A} (h : Φ 1 = 1) (i : A) : prob Φ i = 1 := by simp [prob,h]
omit [Fintype A] in
lemma entry_sub (Φ Ψ : Heis A A) (i j : A) :
    entry (Φ-Ψ) i j = entry Φ i j - entry Ψ i j := rfl
omit [Fintype A] in
lemma prob_sub (Φ Ψ : Heis A A) (i : A) :
    prob (Φ-Ψ) i = prob Φ i - prob Ψ i := rfl
omit [Fintype A] in
lemma defect_sub (Φ Ψ : Heis A A) (i j : A) :
    defect (Φ-Ψ) i j = defect Φ i j - defect Ψ i j := by
  simp only [defect,entry_sub]; ring

lemma Binary.bounds {Φ Ψ : Heis A A} (h : Binary Φ Ψ) (h1 : Φ 1 = 1) (i : A) :
    entry Ψ i i ≤ prob Ψ i ∧ prob Ψ i ≤ 1 ∧ prob Ψ i - entry Ψ i i ≤ 1 - entry Φ i i := by
  have hb := h.2.prob_bounds i
  rw [entry_sub,prob_sub,prob_one h1] at hb
  exact ⟨(h.1.prob_bounds i).2,by linarith only [hb],by linarith only [hb]⟩

/-- A two-input information-disturbance estimate. The square root enters
via the distance between the two conditional diagonal Kraus amplitudes. -/
lemma hide {Φ : Heis A A} (hc : Kraus Φ) (h1 : Φ 1 = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd : δ ≤ ε/4) (hs : δ ≤ ε^2/64)
    (hrel : ∀ i j, 1-2*δ ≤ entry Φ i j) {Z : Mat A} (hZ : Side Φ Z) (i j : A) :
    (Z i i).re - (Z j j).re ≤ ε := by
  obtain ⟨Ψ,h,rfl⟩ := hZ
  change prob Ψ i - prob Ψ j ≤ ε
  have hu (k : A) : entry Φ k k ≤ 1 :=
    (hc.prob_bounds k).2.trans_eq (prob_one h1 k)
  have hg := h.2.defect_nonneg i j
  rw [defect_sub] at hg
  have hb : defect Φ i j ≤ 4*δ := by
    rw [defect]
    linarith only [hrel i j,hu i,hu j]
  obtain ⟨x,y,hx,hy,ha,hb',hl⟩ := h.1.separate i j
  have hxi : x ≤ 1 := by
    nlinarith only [ha,(h.bounds h1 i).1.trans (h.bounds h1 i).2.1]
  have hyj : y ≤ 1 := by
    nlinarith only [hb',(h.bounds h1 j).1.trans (h.bounds h1 j).2.1]
  have hdif : x-y ≤ ε/4 := by nlinarith only [he,hs,hl,hg,hb]
  have hs' : x^2-y^2 ≤ ε/2 := by
    have hmul := mul_le_mul_of_nonneg_right hdif (add_nonneg hx hy)
    nlinarith only [hmul,mul_le_mul_of_nonneg_left (add_le_add hxi hyj) he.le]
  linarith only [(h.bounds h1 i).2.2,(h.bounds h1 j).1,ha,hb',hd,hrel i i,hs']

end GaussianActivation.Private

namespace GaussianActivation.Private
open Matrix Variance Variance.Channel Filter
open scoped InnerProductSpace ComplexConjugate ComplexOrder

/-- Probability of effect T on the encoded message i. A finite channel
prepares an arbitrary family of mixed states on the computational basis. -/
def chance {A : Type} [Fintype A] {a d : ℕ} (U : Fin a → Matrix A (Fin d) ℂ) (i : Fin d) (T : Mat A) :=
  (pull U T i i).re

/-- Variational cq trace distance from the product with the actual
environment marginal. Each message may use a different binary test.
The inequality is multiplied by the square of the number of messages. -/
def Secret (D : Device) {a d : ℕ} (U : Fin a → Matrix D.A (Fin d) ℂ) (ε : ℝ) :=
  ∀ L : Fin d → Mat D.A, (∀ i, Side (pull D.K) (L i)) →
    (∑ i, ∑ j, (chance U i (L i) - chance U j (L i))) ≤ (d:ℝ)^2 * ε

/-- Average correctness of a uniform classical code with a general POVM. -/
def Correct (D : Device) {a d : ℕ} (U : Fin a → Matrix D.A (Fin d) ℂ)
    (M : Fin d → D.Obs) (ε : ℝ) :=
  d * (1-ε) ≤ ∑ i, chance U i (pull D.K (M i))

def Sends (D : Device) (n : ℕ) (r ε : ℝ) : Prop :=
  ∃ d a : ℕ, ∃ (U : Fin a → Matrix D.A (Fin d) ℂ) (M : Fin d → D.Obs),
    1 ≤ d ∧ r*n*Real.log 2 ≤ Real.log d ∧
    (∑ i, (U i)ᴴ * U i = 1) ∧ (∀ i, Effect (M i)) ∧ (∑ i, M i = 1) ∧
    Correct D U M ε ∧ Secret D U ε

def Achieves (S : Alphabet) (E r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ D b c, Circuit S D b c ∧ b ≤ n ∧ c ≤ n * E ∧ Sends D n r ε

def Positive (S : Alphabet) (E : ℝ) := ∃ r : ℝ, 0 < r ∧ Achieves S E r

def Free (S : Alphabet) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ D b c, Circuit S D b c ∧ b ≤ n ∧ Sends D n r ε

theorem Positive.free {S : Alphabet} {E : ℝ} (h : Positive S E) : Free S := by
  obtain ⟨r,hr,hh⟩ := h
  refine ⟨r,hr,fun ε hε => ?_⟩
  filter_upwards [hh ε hε] with n hn
  obtain ⟨D,b,c,hb,hn,_,hs⟩ := hn
  exact ⟨D,b,c,hb,hn,hs⟩

/-- A quantum code yields a private classical code with the same message
dimension and the same bound on energy, before any change of asymptotic rate. -/
theorem from_worst {D : Device} {n : ℕ} {r δ ε : ℝ} (he : 0 < ε)
    (hd : 0 ≤ δ) (hd' : δ ≤ ε/4) (hs : δ ≤ ε^2/64)
    (h : Converse.sends D.K n r δ) : Sends D n r ε := by
  obtain ⟨d,a,b,U,V,hu,hv,hdim,hr,hrel⟩ := h
  let Φ := (pull U).comp ((pull D.K).comp (pull V))
  have hc : Kraus Φ := (Kraus.pullback U).comp ((Kraus.pullback D.K).comp (.pullback V))
  have h1 : Φ 1 = 1 := by simp only [Φ,LinearMap.comp_apply,pull_one _ hu,pull_one _ D.tp,
    pull_one _ hv]
  have hk (i j : Fin d) : 1-2*δ ≤ entry Φ i j := by
    apply entry_lower Φ h1 (fun _ hx => hc.positive hx) _ hd hrel
    intro T
    simp only [Φ,LinearMap.comp_apply,pull_star]
  let M := fun i : Fin d => pull V (single i i 1)
  refine ⟨d,a,U,M,hdim,hr,hu,?_,?_,?_,?_⟩
  · intro i
    refine ⟨pull_positive V (projector i).1,?_⟩
    have hh := pull_positive V (projector i).2
    rw [map_sub,pull_one V hv] at hh
    exact hh
  · unfold M
    have hm : ∑ i : Fin d, single i i (1:ℂ) = 1 := by
      ext i j
      simp [Matrix.sum_apply,single,ite_and,Matrix.one_apply]
    rw [← map_sum,hm,pull_one V hv]
  · have hh : ∑ _i : Fin d, (1-ε) ≤ ∑ i : Fin d, entry Φ i i :=
      Finset.sum_le_sum (fun i _ => by linarith only [hk i i,hd,hd'])
    change (d : ℝ) * (1-ε) ≤ ∑ i, entry Φ i i
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
  · intro L hL
    have hb (i j : Fin d) : chance U i (L i) - chance U j (L i) ≤ ε :=
      hide hc h1 he hd' hs hk ((hL i).sandwich U V hv) i j
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))).trans_eq ?_
    simp [pow_two,mul_assoc]

end GaussianActivation.Private
end
