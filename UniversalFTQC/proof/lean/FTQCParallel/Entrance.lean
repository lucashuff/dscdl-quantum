module

public import FTQCParallel.Flagship

/-! # Coherent phase supply on the joint array

An entire directed matching permutation can be compared at once.
Each vertex is used once in each of two controlled layers.  The inverse
acts in the second layer even when two edges meet or are loops.
-/

@[expose] public section
noncomputable section
namespace FTQC.Entrance

open Matrix Grouped Flagship
open scoped BigOperators ComplexConjugate

variable {I A : Type} [Fintype I] [DecidableEq I]
    {k : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem nz (j : ℕ) : omegaPhase j ≠ 0 :=
  right_ne_zero_of_mul_eq_one (omegaPhase_unit _)

def wave (j : ℕ) (x : Word I) : ℂ := ∏ i, omegaPhase j ^ (x i).val

omit [DecidableEq I] in
theorem wave_ne (j : ℕ) (x : Word I) : wave j x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (nz _)

omit [DecidableEq I] in
theorem mask (j : ℕ) (x : Word I) (s : Finset I) [DecidablePred (· ∈ s)] :
    wave j (fun i => if i ∈ s then x i else 0) = omegaPhase j ^ Mix.power s x := by
  rw [wave,Mix.power,← Finset.prod_pow_eq_pow_sum,← Finset.prod_ite_mem_eq s]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp_all

omit [DecidableEq I] in
theorem permute (j : ℕ) (x : Word I) (g : Equiv.Perm I) :
    wave j (x ∘ g) = wave j x := Equiv.prod_comp g (fun i => omegaPhase j ^ (x i).val)

omit [DecidableEq I] in
theorem xor (j : ℕ) (x c : Word I) :
    wave (j+1) (x+c) * wave j (x*c) = wave (j+1) x * wave (j+1) c := by
  simp only [wave,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add,xor_val,pow_add,pow_mul,lower]
  rfl

omit [DecidableEq I] in
theorem change (j : ℕ) (x c : Word I) :
    wave j (c*(x+c)) * (wave (j+1) (x+c))⁻¹ = wave (j+1) c * (wave (j+1) x)⁻¹ := by
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff (wave_ne _ _) (wave_ne _ _),
    mul_comm]
  have u := xor j c (x+c)
  rw [show c+(x+c) = x by rw [add_comm,add_twice]] at u
  exact u

/-- The columns are all sign strings. The first column is the reference. -/
def states (j : ℕ) (I : Type) [Fintype I] [DecidableEq I] : Mat (Word I) :=
  diagonal (fun x => (wave j x)⁻¹) * fourier I

theorem states_apply (j : ℕ) (x b : Word I) :
    states j I x b = (wave j x)⁻¹ * (amp (Fintype.card (Word I)) * sgn (pair x b)) := by
  rw [states,Matrix.diagonal_mul]
  rfl

/-- On a computational value of the controls, first apply the lower
rotation on conjunctions and then the controlled bit flips. -/
def forward (j : ℕ) (c : Word I) : Mat (Word I) :=
  pauli (c,0) * diagonal (fun x => wave j (c*x))

def back (j : ℕ) (c : Word I) : Mat (Word I) :=
  diagonal (fun x => (wave j (c*x))⁻¹) * pauli (c,0)

theorem cancel (j : ℕ) (c : Word I) : back j c * forward j c = 1 := by
  rw [back,forward,← Matrix.mul_assoc,Matrix.mul_assoc _ (pauli _) (pauli _),pauli_mul,
    twiceError,zero_pair,sgn_zero,one_smul,pauli_zero,mul_one,diagonal_mul_diagonal]
  simp_rw [inv_mul_cancel₀ (wave_ne _ _)]
  exact diagonal_one

def eigen (j : ℕ) (c b : Word I) := wave (j+1) c * sgn (pair c b)

omit [DecidableEq I] in
theorem eigen_ne (j : ℕ) (c b : Word I) : eigen j c b ≠ 0 := by
  apply mul_ne_zero (wave_ne _ _)
  unfold sgn
  split <;> simp

theorem apply_forward (j : ℕ) (c : Word I) :
    forward j c * states (j+1) I = states (j+1) I * diagonal (eigen j c) := by
  ext x b
  rw [forward,Matrix.mul_assoc,pauli_apply,zero_pair,sgn_zero,one_mul,diagonal_mul,
    mul_diagonal,states_apply,states_apply,← mul_assoc,change,add_pair,sgn_add,eigen]
  ring

theorem apply_back (j : ℕ) (c : Word I) :
    back j c * states (j+1) I = states (j+1) I * diagonal (fun b => (eigen j c b)⁻¹) := by
  have h := congrArg (back j c * ·) (apply_forward j c).symm
  simp only [← Matrix.mul_assoc,cancel,one_mul] at h
  have v := congrArg (· * diagonal (fun b => (eigen j c b)⁻¹)) h
  rw [Matrix.mul_assoc,diagonal_mul_diagonal] at v
  simp_rw [mul_inv_cancel₀ (eigen_ne _ _ _)] at v
  rwa [diagonal_one,mul_one] at v

def moved (g : Equiv.Perm I) (c : Word I) : Word I := c ∘ g.symm
def difference (g : Equiv.Perm I) (b : Word I) : Word I := b + b ∘ g

omit [DecidableEq I] in
theorem pushed (g : Equiv.Perm I) (c b : Word I) : pair (moved g c) b = pair c (b ∘ g) := by
  symm
  refine Fintype.sum_equiv g _ _ ?_
  intro i
  simp [moved]

omit [DecidableEq I] in
theorem ratio (j : ℕ) (g : Equiv.Perm I) (c b : Word I) :
    (eigen j (moved g c) b)⁻¹ * eigen j c b = sgn (pair (difference g b) c) := by
  rw [inv_mul_eq_iff_eq_mul₀ (eigen_ne _ _ _),eigen,eigen,pushed,moved,permute,difference,pair_comm (b+b ∘ g) c,
    pair_add,mul_assoc,← sgn_add,add_comm (pair c b),← add_assoc,CharTwo.add_self_eq_zero,zero_add]

def pulse (j : ℕ) (g : Equiv.Perm I) (c : Word I) := back j (moved g c) * forward j c

theorem pulse_effect (j : ℕ) (g : Equiv.Perm I) (c : Word I) :
    pulse j g c * states (j+1) I =
      states (j+1) I * diagonal (fun b => sgn (pair (difference g b) c)) := by
  rw [pulse,Matrix.mul_assoc,apply_forward,← Matrix.mul_assoc,apply_back,Matrix.mul_assoc,
    diagonal_mul_diagonal]
  simp only [ratio]

/-- A plus control word, the two controlled sweeps, the return of
the control word and a Fourier read at the actual report. -/
def test (j : ℕ) (g : Equiv.Perm I) (y : Word I) : Mat (Word I) :=
  ∑ c, (fourier I y c * fourier I c 0) • pulse j g c

theorem exact_test (j : ℕ) (g : Equiv.Perm I) (y : Word I) :
    test j g y * states (j+1) I =
      states (j+1) I * diagonal (fun b => if difference g b = y then 1 else 0) := by
  ext x b
  rw [test,Finset.sum_mul,Matrix.sum_apply,Matrix.mul_diagonal]
  let a := amp (Fintype.card (Word I))
  calc
    _ = states (j+1) I x b * ((a*a) * ∑ c, sgn (pair (difference g b+y) c)) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [Matrix.smul_mul,pulse_effect,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal]
      simp only [a,fourier,of_apply,add_pair,sgn_add,pair_zero,sgn_zero]
      ring
    _ = _ := by
      simp only [walsh_sum,sum_zero_iff]
      split
      · rw [show a * a * (Fintype.card (Word I) : ℂ) = 1 from amp_norm Fintype.card_pos]
      rw [mul_zero]

namespace Network

variable {R : Type} (p : R → Equiv.Perm I) (o : I)

def Spans : Prop := ∀ Q : I → Prop, Q o → (∀ r x, Q x → Q (p r x)) → ∀ x, Q x

def syndrome : Word I →ₗ[Bit] (R → Word I) where
  toFun b r := difference (p r) b
  map_add' b d := by
    ext r x
    simp only [difference,Pi.add_apply,Function.comp_apply]
    exact add_add_add_comm _ _ _ _
  map_smul' a b := by
    ext r x
    simp only [difference,Pi.smul_apply,Pi.add_apply,Function.comp_apply,RingHom.id_apply,smul_add]

def offset (o : I) : Word I →ₗ[Bit] Word I where
  toFun b x := b x + b o
  map_add' b d := by
    funext i
    simp only [Pi.add_apply]
    exact add_add_add_comm _ _ _ _
  map_smul' a b := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_add]

omit [Fintype I] [DecidableEq I] in
theorem constant (h : Spans p o) : LinearMap.ker (syndrome p) ≤ LinearMap.ker (offset o) := by
  intro b hb
  have e (r x) : b (p r x) = b x := by
    have f : b x + b (p r x) = 0 := congrFun (congrFun (LinearMap.mem_ker.mp hb) r) x
    exact add_left_cancel (f.trans (CharTwo.add_self_eq_zero _).symm)
  apply LinearMap.mem_ker.mpr
  funext i
  change b i + b o = 0
  rw [h (fun x => b x = b o) rfl (fun r x he => (e r x).trans he) i,CharTwo.add_self_eq_zero]

omit [Fintype I] [DecidableEq I] in
theorem reconstruct (h : Spans p o) :
    ∃ L : (R → Word I) →ₗ[Bit] Word I, ∀ b, L (syndrome p b) = offset o b := by
  let f := syndrome p
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L,hl⟩ := ((offset o).comp g).exists_extend
  refine ⟨L,fun b => ?_⟩
  have eq : f (g (f.rangeRestrict b)) = f b :=
    congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict b))
  have u := constant p o h (show g (f.rangeRestrict b) - b ∈ LinearMap.ker f by
    rw [LinearMap.mem_ker,map_sub,eq,sub_self])
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at u
  exact (LinearMap.congr_fun hl (f.rangeRestrict b)).trans u

def flip (b : Word I) : Word I := fun i => b i + 1

omit [Fintype I] [DecidableEq I] in
theorem flip_flip (b : Word I) : flip (flip b) = b := by
  funext i
  rw [flip,flip,add_assoc,CharTwo.add_self_eq_zero,add_zero]

omit [DecidableEq I] in
theorem split (b : Word I) : weight b + weight (flip b) = Fintype.card I := by
  have a (i) : flip b i ≠ 0 ↔ ¬b i ≠ 0 := by
    rw [flip]
    rcases (by decide : ∀ x : Bit, x = 0 ∨ x = 1) (b i) with h | h <;> rw [h] <;> decide
  simp only [weight,a,Finset.card_filter_add_card_filter_not,Finset.card_univ]

/-- One fixed binary matrix, followed by counting and choosing a sign. -/
def decode (L : (R → Word I) →ₗ[Bit] Word I) (y : R → Word I) : Word I :=
  if 2*weight (L y) < Fintype.card I then L y else flip (L y)

omit [DecidableEq I] in
theorem unambiguous {L : (R → Word I) →ₗ[Bit] Word I}
    (h : ∀ b, L (syndrome p b) = offset o b) {b : Word I}
    (light : 2*weight b < Fintype.card I) : decode L (syndrome p b) = b := by
  rw [decode,h]
  rcases (by decide : ∀ x : Bit, x = 0 ∨ x = 1) (b o) with ho|ho
  · rw [show offset o b = b from funext fun i => by change b i + b o = _; rw [ho,add_zero],
      ite_eq_left light]
  have u := split b
  rw [show offset o b = flip b from funext fun i => by change b i + b o = _; rw [ho]; rfl,
    ite_eq_right (by omega),flip_flip]

def chain (j : ℕ) (y : R → Word I) : List R → Mat (Word I)
  | [] => 1
  | r::l => chain j y l * test j (p r) (y r)

def agrees (l : List R) (y : R → Word I) (b : Word I) :=
  ∀ r ∈ l, difference (p r) b = y r

open scoped Classical in
theorem chain_states (j : ℕ) (y : R → Word I) (l : List R) :
    chain p j y l * states (j+1) I =
      states (j+1) I * diagonal (fun b => if agrees p l y b then 1 else 0) := by
  induction l with
  | nil =>
    rw [chain,one_mul]
    simp [agrees]
  | cons r l ih =>
    rw [chain,Matrix.mul_assoc,exact_test,← Matrix.mul_assoc,ih,Matrix.mul_assoc,
      diagonal_mul_diagonal]
    congr 2
    funext b
    simp only [agrees,List.forall_mem_cons]
    by_cases a : difference (p r) b = y r <;>
      by_cases h : ∀ i ∈ l, difference (p i) b = y i <;> simp [a,h]
    rw [ite_eq_left h]
    exact ite_eq_left h

theorem full [Fintype R] [DecidableEq R] (j : ℕ) (y : R → Word I) (l : List R)
    (h : ∀ r, r ∈ l) :
    chain p j y l * states (j+1) I =
      states (j+1) I * diagonal (fun b => if syndrome p b = y then 1 else 0) := by
  classical
  rw [chain_states]
  have e (b) : agrees p l y b ↔ syndrome p b = y :=
    ⟨fun g => funext fun r => g r (h r),fun g r _ => congrFun g r⟩
  simp only [e]

theorem corrected (j : ℕ) (u : Word I) (x b : Word I) :
    (pauli (0,u) * states j I) x b = states j I x (b+u) := by
  rw [pauli_apply,add_zero,states_apply,states_apply,pair_add,sgn_add,pair_comm u x]
  ring

/-- Arbitrary amplitudes, also with arbitrary unobserved systems as
columns. The support constraint is on the common sign subspace. -/
def Supported (j h : ℕ) (V : Op (Word I) A) : Prop :=
  ∃ W : Op (Word I) A, V = states j I * W ∧ ∀ b, h < weight b → ∀ a, W b a = 0

def clean (j : ℕ) (V : Op (Word I) A) :=
  ∃ r : A → ℂ, ∀ x a, V x a = states j I x 0 * r a

variable [Fintype R] [DecidableEq R]

def result (j : ℕ) (l : List R) (L : (R → Word I) →ₗ[Bit] Word I) (y : R → Word I) :=
  pauli (0,decode L y) * chain p j y l

theorem purify {j h : ℕ} {V : Op (Word I) A} (v : Supported (j+1) h V)
    (small : 2*h < Fintype.card I) {L : (R → Word I) →ₗ[Bit] Word I}
    (hl : ∀ b, L (syndrome p b) = offset o b) (l : List R) (all : ∀ r, r ∈ l)
    (y : R → Word I) : clean (j+1) (result p j l L y * V) := by
  obtain ⟨W,rfl,w⟩ := v
  refine ⟨fun a => ∑ b, (if syndrome p b = y then (1:ℂ) else 0) * W b a,?_⟩
  intro x a
  rw [result,← Matrix.mul_assoc,Matrix.mul_assoc _ (chain p j y l) (states (j+1) I),full _ _ _ _ all,
    ← Matrix.mul_assoc,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.mul_diagonal,corrected]
  by_cases hb : h < weight b
  · rw [w b hb,mul_zero,mul_zero,mul_zero]
  by_cases e : syndrome p b = y
  · have ans : decode L y = b := e ▸ unambiguous p o hl (b:=b) (by omega)
    rw [ans,twiceWord,mul_assoc]
  rw [ite_eq_right e,mul_zero,zero_mul,mul_zero]

theorem plan (span : Spans p o) (l : List R) (all : ∀ r, r ∈ l) :
    ∃ L : (R → Word I) →ₗ[Bit] Word I, ∀ (j h : ℕ), 2*h < Fintype.card I →
      ∀ (A : Type) (V : Op (Word I) A), Supported (j+1) h V →
        ∀ y, clean (j+1) (result p j l L y * V) := by
  obtain ⟨L,hl⟩ := reconstruct p o span
  exact ⟨L,fun _ _ small _ _ v => purify p o v small hl l all⟩

end Network

theorem complete (j : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    states j I * (states j I)ᴴ = 1 := by
  rw [states,conjTranspose_mul,fourier_adjoint,← Matrix.mul_assoc,Matrix.mul_assoc _ (fourier I) (fourier I),
    fourier_sq,mul_one,diagonal_conjTranspose,diagonal_mul_diagonal]
  have e (x : Word I) : star (wave j x) * wave j x = 1 := by
    rw [wave,star_prod,← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [star_pow,← mul_pow,omegaPhase_unit,one_pow]
  have u (x : Word I) : (wave j x)⁻¹ * star ((wave j x)⁻¹) = 1 := by
    rw [star_inv₀,← _root_.mul_inv_rev,e,inv_one]
  simp only [Pi.star_apply,u]
  exact diagonal_one

theorem conjugate (j : ℕ) (c : Word I) :
    (states (j+1) I)ᴴ * forward j c =
      diagonal (eigen j c) * (states (j+1) I)ᴴ := by
  have t : (states (j+1) I)ᴴ * states (j+1) I = 1 :=
    mul_eq_one_comm.mp (complete _ _)
  calc
    _ = ((states (j+1) I)ᴴ * (forward j c * states (j+1) I)) * (states (j+1) I)ᴴ := by
      simp only [Matrix.mul_assoc,complete,mul_one]
    _ = _ := by rw [apply_forward,← Matrix.mul_assoc,t,one_mul]

/-- One untouched phase site still certifies its sign in a faulty
term, independently of every other site. -/
theorem commute (j : ℕ) (i : I) (p : Error I) (hi : i ∉ sites p) :
    forward j (Pi.single i 1) * pauli p = pauli p * forward j (Pi.single i 1) := by
  have hp : p.1 i = 0 ∧ p.2 i = 0 := by simpa [sites] using hi
  let c : Word I := Pi.single i 1
  have eq (x : Word I) : c * (x+p.1) = c*x := by
    funext a
    by_cases h : a = i
    · simp [h,hp.1]
    simp [c,Pi.single_eq_of_ne h]
  have diag : diagonal (fun x => wave j (c*x)) * pauli p =
      pauli p * diagonal (fun x => wave j (c*x)) := by
    ext x b
    rw [diagonal_mul,mul_diagonal]
    simp only [pauli,of_apply]
    split
    · subst b
      rw [eq,mul_comm]
    rw [mul_zero,zero_mul]
  have com : pauli (c,0) * pauli p = pauli p * pauli (c,0) := by
    rw [pauli_mul,pauli_mul,zero_pair,pair_single,hp.2,add_comm]
  change (pauli (c,0) * _) * pauli p = pauli p * (pauli (c,0) * _)
  rw [Matrix.mul_assoc,diag,← Matrix.mul_assoc,com,Matrix.mul_assoc]

def rotated (j : ℕ) (p : Error I) :=
  (states (j+1) I)ᴴ * pauli p * states (j+1) I

theorem cutoff (j : ℕ) (p : Error I) (b : Word I) (h : wt p < weight b) :
    rotated j p b 0 = 0 := by
  have no : ¬(Finset.univ.filter fun i => b i ≠ 0) ⊆ sites p :=
    fun k => h.not_ge (Finset.card_le_card k)
  obtain ⟨i,hi,out⟩ := Finset.not_subset.mp no
  let c : Word I := Pi.single i 1
  have eq : diagonal (eigen j c) * rotated j p = rotated j p * diagonal (eigen j c) := by
    rw [rotated,← Matrix.mul_assoc,← Matrix.mul_assoc,← conjugate,
      Matrix.mul_assoc _ (forward _ _),commute _ _ _ out]
    simp only [Matrix.mul_assoc,apply_forward,c]
  have e := congrArg (fun m : Mat (Word I) => m b 0) eq
  rw [diagonal_mul,mul_diagonal,mul_comm _ (eigen j c 0)] at e
  have hb : b i ≠ 0 := (Finset.mem_filter.mp hi).2
  have ne : eigen j c b ≠ eigen j c 0 := by
    rw [eigen,eigen,pair_zero,pair_comm c b,pair_single,sgn_zero,show sgn (b i) = -1 by simp [sgn,hb]]
    exact fun a => (by norm_num : (-1:ℂ) ≠ 1) (mul_left_cancel₀ (wave_ne _ _) a)
  exact (mul_eq_zero.mp (show (eigen j c b - eigen j c 0) * rotated j p b 0 = 0 by
    rw [sub_mul,sub_eq_zero]; exact e)).resolve_left (sub_ne_zero.mpr ne)

/-- The environment index can combine a reference, remaining work,
and the input column of an arbitrary entangled operator. -/
def imperfect (j : ℕ) (c : Error I → A → ℂ) : Op (Word I) A :=
  Matrix.of fun x a => ∑ p, (pauli p * states (j+1) I) x 0 * c p a

theorem span (j : ℕ) (c : Error I → A → ℂ) (h : ℕ)
    (thin : ∀ p, h < wt p → ∀ a, c p a = 0) :
    Network.Supported (j+1) h (imperfect j c) := by
  let W : Op (Word I) A := Matrix.of fun b a => ∑ p, rotated j p b 0 * c p a
  refine ⟨W,?_,?_⟩
  · ext x a
    rw [imperfect,of_apply,Matrix.mul_apply]
    simp only [W,of_apply,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_mul,← Matrix.mul_apply,rotated,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,complete,one_mul]
  intro b hb a
  apply Finset.sum_eq_zero
  intro p _
  by_cases e : h < wt p
  · rw [thin _ e,mul_zero]
  rw [cutoff _ _ _ (by omega),zero_mul]

/-- On the common plus state the controls acquire exactly the desired
phase. This computation is columnwise even with a reference. -/
theorem reuse {j : ℕ} {V : Op (Word I) A} (h : Network.clean (j+1) V) (c : Word I) :
    forward j c * V = wave (j+1) c • V := by
  obtain ⟨r,hr⟩ := h
  ext x a
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,hr]
  simp only [hr,← mul_assoc]
  rw [← Finset.sum_mul,← Matrix.mul_apply,apply_forward,mul_diagonal,eigen,pair_zero,
    sgn_zero,mul_one,mul_comm _ (wave _ _)]

omit [DecidableEq I] in
theorem first_level (c x : Word I) : wave 1 (c*x) = sgn (pair c x) := by
  rw [wave,pair]
  simp only [Pi.mul_apply,sign_bit]
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,sgn_add,ih]

omit [DecidableEq I] in
theorem inverse_lower (x : Word I) : (wave 2 x)⁻¹ = wave 2 x ^ 3 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ',show 3+1 = 2*2 from rfl,pow_mul,wave,← Finset.prod_pow,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  rw [← pow_mul,← pow_mul,mul_comm,pow_mul,pow_mul,lower 1,minus_one]
  norm_num

omit [DecidableEq I] in
theorem inverse_physical (x : Word I) : (wave 3 x)⁻¹ = wave 3 x ^ 7 := by
  rw [wave,← Finset.prod_pow,← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← inv_pow,inverse_t,← pow_mul,← pow_mul,mul_comm]

namespace Array

variable {a m s c : ℕ} (X : Moves m k) (Y : Moves s c)
    {o : Fin m} {r : Fin s}

abbrev Place (m s : ℕ) := Fin m × Fin s
abbrev Index (k c : ℕ) := Fin k ⊕ Fin c

def both : Index k c → Equiv.Perm (Place m s)
  | .inl i => Equiv.prodCongr (X i) (Equiv.refl _)
  | .inr i => Equiv.prodCongr (Equiv.refl _) (Y i)

theorem spans (x : Vertical.Connected X o) (y : Vertical.Connected Y r) :
    Network.Spans (both X Y) (o,r) := by
  intro P h move
  have root := x.all (fun i => P (i,r)) h (fun i t => move (.inl i) (t,r))
  rintro ⟨i,j⟩
  exact y.all (fun t => P (i,t)) (root i) (fun a b => move (.inr a) (i,b)) j

def order (k c : ℕ) : List (Index k c) := Finset.univ.toList

theorem size (k c : ℕ) : (order k c).length = k+c := by simp [order,Index]

def entry (r : Fin s) (S : Finset (Fin m)) (x : Bits m) : Word (Place m s) :=
  fun a => if a.2 = r ∧ a.1 ∈ S then x a.1 else 0

theorem price (r : Fin s) (S : Finset (Fin m)) (x : Bits m) :
    wave 3 (entry r S x) = omegaPhase 3 ^ Mix.power S x := by
  rw [wave,Fintype.prod_prod_type,← mask]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_eq_single r]
  · simp [entry]
  intro t ht
  simp [entry,ht]

theorem phase (v : Lanes a) (r : Fin s) (S : Finset (Fin m)) (w : Tape a m)
    {V : Op (Word (Place m s)) A} (h : Network.clean 3 V) :
    forward 2 (entry r S (v.read 0 w)) * V = v.rot S w • V := by
  rw [reuse h,price,Lanes.rot]

/-- Pay the full physical budget even if every affected logical
position lies in a single row. No comparison is restricted to that row. -/
theorem fewer {N D K H p : ℕ} (x : Fin m) (y : Fin s) (wide : N ≤ K*(m*s))
    (gap : 2*H*K < D) (budget : p*D ≤ N) :
    2*(H*p) < Fintype.card (Place m s) := by
  simp only [Place,Fintype.card_prod,Fintype.card_fin]
  by_cases hp : p = 0
  · rw [hp,mul_zero,mul_zero]
    exact Nat.mul_pos (Fin.pos x) (Fin.pos y)
  by_contra! le
  have low := Nat.mul_le_mul_left K le
  have hi := Nat.mul_lt_mul_of_pos_left gap (Nat.pos_of_ne_zero hp)
  have eq : K*(2*(H*p)) = p*(2*H*K) := by ring
  exact hi.not_ge ((budget.trans (wide.trans low)).trans_eq eq)

/-- All actual comparison reports, and any coherent superposition of
incoming logical errors with this bound on each term. -/
theorem concentrated (x : Vertical.Connected X o) (y : Vertical.Connected Y r)
    {N D K H : ℕ} (wide : N ≤ K*(m*s)) (gap : 2*H*K < D) :
    ∃ L : (Index k c → Word (Place m s)) →ₗ[Bit] Word (Place m s),
      ∀ p, p*D ≤ N → ∀ (j : ℕ) (A : Type) (z : Error (Place m s) → A → ℂ),
      (∀ u, H*p < wt u → ∀ a, z u a = 0) → ∀ report,
      Network.clean (j+1) (Network.result (both X Y) j (order k c) L report * imperfect j z) := by
  obtain ⟨L,hL⟩ := Network.plan (both X Y) (o,r) (spans X Y x y)
    (order k c) (by intro i; simp [order])
  exact ⟨L,fun p hp j _ z thin => hL j (H*p) (fewer o r wide gap hp) _ _ (span j z _ thin)⟩

end Array

namespace Slope

open scoped Classical
variable (r : I ↪ ℕ) (B : Word I →ₗ[Bit] Word I) (x : Word I)

def Fits (i : I) (v : Word I) :=
  v i = 1 ∧ B v i = 1 ∧ ∀ a, r a < r i → v a = 0 ∧ B v a = 0

/-- All the feasibility tests are affine systems in parallel. -/
def read : Word I := fun i => if ∃ v, Fits r B i v then 1 else 0

def error : Word I →ₗ[Bit] Word I where
  toFun v := B v + x*v
  map_add' a b := by rw [map_add,mul_add,add_add_add_comm]
  map_smul' c v := by rw [map_smul,mul_smul_comm,smul_add]; rfl

def extra : Finset I := Finset.univ.filter (fun i => x i = 0 ∧ read r B i = 1)
def missed : Finset I := Finset.univ.filter (fun i => x i = 1 ∧ read r B i = 0)

omit [DecidableEq I] [Fintype I] in
theorem first {S : Finset I} {v w : Word S} (h : v ≠ w) :
    ∃ i : S, v i + w i = 1 ∧ ∀ j : S, r j.val < r i.val → v j + w j = 0 := by
  let t := Finset.univ.filter fun i : S => v i ≠ w i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨i,hi,lo⟩ := Finset.exists_min_image t (fun i => r i.val)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨i,?_,?_⟩
  · exact (by decide : ∀ a b : Bit, a ≠ b → a+b = 1) _ _ (Finset.mem_filter.mp hi).2
  intro j hj
  have e : v j = w j := by
    by_contra ne
    exact hj.not_ge (lo j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
  rw [e,CharTwo.add_self_eq_zero]

theorem extra_test :
    ∃ f : Word (extra r B x) → Word I, Function.Injective (fun v => error B x (f v)) := by
  let S := extra r B x
  have exists_row (i : S) : ∃ u : Word I,
      error B x u i.val = 1 ∧ ∀ a, r a < r i.val → error B x u a = 0 := by
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp i.property).2
    rw [read] at b
    split at b
    · rename_i h
      obtain ⟨u,_,e,k⟩ := h
      refine ⟨u,?_,?_⟩
      · change B u i.val + x i.val * u i.val = _
        rw [a,e,zero_mul,add_zero]
      intro m hm
      change B u m + x m * u m = _
      rw [(k m hm).1,(k m hm).2,mul_zero,add_zero]
    exact False.elim (zero_ne_one b)
  choose u ok using exists_row
  let f (v : Word S) := ∑ i, v i • u i
  refine ⟨f,?_⟩
  intro v w eq
  by_contra ne
  obtain ⟨i,hi,lo⟩ := first r ne
  have z : error B x (f v) + error B x (f w) = 0 := by
    rw [show error B x (f v) = error B x (f w) from eq,twiceWord]
  have zero : (∑ a : S, (v a + w a) • error B x (u a)) = 0 := by
    simpa only [f,map_sum,map_smul,add_smul,Finset.sum_add_distrib] using z
  have c := congrFun zero i.val
  rw [Finset.sum_apply,Finset.sum_eq_single i] at c
  · rw [hi,one_smul,(ok i).1] at c
    exact one_ne_zero c
  · intro a _ na
    rcases lt_or_gt_of_ne (show r a.val ≠ r i.val from
      fun e => na (Subtype.ext (r.injective e))) with h|h
    · rw [lo a h,zero_smul]
      rfl
    rw [Pi.smul_apply,(ok a).2 i.val h,smul_zero]
  intro h
  exact False.elim (h (Finset.mem_univ _))

theorem missed_test :
    ∃ f : Word (missed r B x) → Word I, Function.Injective (fun v => error B x (f v)) := by
  let S := missed r B x
  let f (v : Word S) (i : I) := if h : i ∈ S then v ⟨i,h⟩ else 0
  refine ⟨f,?_⟩
  intro v w eq
  by_contra ne
  obtain ⟨i,hi,lo⟩ := first r ne
  let z := f v + f w
  have hz : error B x z = 0 := by
    change error B x (f v + f w) = _
    rw [map_add,show error B x (f v) = error B x (f w) from eq,twiceWord]
  have e : B z = x*z := (sum_zero_iff _ _).mp hz
  have top : z i.val = 1 := by
    have hit : i.val ∈ S := i.property
    simp only [z,f,Pi.add_apply,dite_eq_left hit]
    exact hi
  have low (j : I) (hj : r j < r i.val) : z j = 0 := by
    by_cases a : j ∈ S
    · simp only [z,f,Pi.add_apply,dite_eq_left a]
      exact lo ⟨j,a⟩ hj
    simp [z,f,a]
  obtain ⟨u,b⟩ := (Finset.mem_filter.mp i.property).2
  have fit : Fits r B i.val z := by
    refine ⟨top,by rw [e,Pi.mul_apply,u,top,one_mul],fun j hj =>
      ⟨low j hj,by rw [e,Pi.mul_apply,low j hj,mul_zero]⟩⟩
  have : read r B i.val = 1 := ite_eq_left ⟨z,fit⟩
  exact one_ne_zero (this.symm.trans b)

variable {U : Type} [Fintype U]

omit [DecidableEq I] [Fintype I] in
theorem length (code : Word I → Word U)
    (via : ∀ v w, code v = code w → error B x v = error B x w)
    {S : Finset I} (h : ∃ f : Word S → Word I, Function.Injective (fun v => error B x (f v))) :
    S.card ≤ Fintype.card U := by
  obtain ⟨f,hf⟩ := h
  have i : Function.Injective (fun v => code (f v)) := fun _ _ e => hf (via _ _ e)
  have u := Fintype.card_le_of_injective _ i
  simp only [Word,Bit,Fintype.card_fun,ZMod.card,Fintype.card_coe] at u
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u

theorem bound (code : Word I → Word U)
    (via : ∀ v w, code v = code w → error B x v = error B x w) :
    weight (read r B + x) ≤ 2 * Fintype.card U := by
  have a := length B x code via (extra_test r B x)
  have b := length B x code via (missed_test r B x)
  rw [two_mul]
  refine le_trans (Finset.card_le_card ?_)
    ((Finset.card_union_le (extra r B x) (missed r B x)).trans (Nat.add_le_add a b))
  intro i
  simp only [extra,missed,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,
    true_and,Pi.add_apply]
  exact (by decide : ∀ a b : Bit, a+b ≠ 0 → b = 0 ∧ a = 1 ∨ b = 1 ∧ a = 0) _ _

end Slope

/-! ## Binary entrance from raw vertex reads -/
namespace Raw

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
    {d : ℕ}

/-- T i v is a product of the ith test section with a lift of v.
The image at the selected fibre is a single digit v i.  At a given
raw address all tests factor through the same d local bits. -/
structure Tests (I V J : Type) [DecidableEq I] (d : ℕ) where
  δ : Word V →ₗ[Bit] Word J
  e : Word V →ₗ[Bit] Word I
  T : I → Word I →ₗ[Bit] Word V
  sectionT : ∀ i v, δ (T i v) = 0
  evalT : ∀ i v, e (T i v) = Pi.single i (v i)
  probe : V → Word I → Word (Fin d)
  localT : ∀ a v w, probe a v = probe a w → ∀ i, T i v a = T i w a

namespace Tests
variable (t : Tests I V J d)

def table (h : Word V) : Word I →ₗ[Bit] Word I where
  toFun v i := pair h (t.T i v)
  map_add' v w := by funext i; rw [map_add,pair_add]; rfl
  map_smul' a v := by
    funext i
    rw [map_smul,pair_comm,pair_smul,pair_comm]
    rfl

def Correct (h : Word V) (x : Word I) := ∀ v, t.δ v = 0 → pair h v = pair x (t.e v)

omit [Fintype J] [DecidableEq V] in
theorem test_eq {h : Word V} {x : Word I} (ok : t.Correct h x) (v : Word I) (i : I) :
    t.table h v i = x i * v i := by
  change pair h (t.T i v) = _
  rw [ok _ (t.sectionT _ _),t.evalT]
  simp [pair,Pi.single_apply,mul_ite]

def decision (r : I ↪ ℕ) (h : Word V) := Slope.read r (t.table h)

omit [Fintype J] [DecidableEq V] in
theorem diagonal_bound (r : I ↪ ℕ) {h : Word V} {x : Word I} (ok : t.Correct h x)
    (obs : Word V) :
    weight (t.decision r obs + x) ≤ 2 * (weight (obs+h)*d) := by
  let S := Finset.univ.filter fun a => (obs+h) a ≠ 0
  let code (v : Word I) (u : S × Fin d) := t.probe u.1.val v u.2
  have eq (v : Word I) (i : I) :
      Slope.error (t.table obs) x v i = pair (obs+h) (t.T i v) := by
    rw [add_pair,ok _ (t.sectionT i v),t.evalT]
    change pair obs (t.T i v) + x i * v i = _
    simp [pair,Pi.single_apply,mul_ite]
  have via (v w : Word I) (k : code v = code w) :
      Slope.error (t.table obs) x v = Slope.error (t.table obs) x w := by
    funext i
    rw [eq,eq,pair,pair]
    apply Finset.sum_congr rfl
    intro a _
    by_cases e : (obs+h) a = 0
    · rw [e,zero_mul,zero_mul]
    have u : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    have t' : t.probe a v = t.probe a w := funext fun j => congrFun k (⟨a,u⟩,j)
    rw [t.localT a _ _ t' i]
  have b := Slope.bound r (t.table obs) x code via
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at b
  exact b

def unit (i : I) : Word V := t.T i (Pi.single i 1)

def lift (x : Word I) : Word V := ∑ i, x i • t.unit i

omit [Fintype J] [Fintype V] [DecidableEq V] in
theorem section_lift (x : Word I) : t.δ (t.lift x) = 0 := by
  simp only [lift,unit,map_sum,map_smul,t.sectionT,smul_zero,Finset.sum_const_zero]

omit [Fintype J] [Fintype V] [DecidableEq V] in
theorem eval_lift (x : Word I) : t.e (t.lift x) = x := by
  funext i
  simp [lift,unit,map_sum,t.evalT,Finset.sum_apply,Pi.single_apply]

def label (h : Word V) : Word I := fun i => pair h (t.unit i)

omit [Fintype J] [DecidableEq V] in
theorem evaluation (h : Word V) (x : Word I) :
    pair h (t.lift x) = pair (t.label h) x := by
  have e (s : Finset I) : pair h (∑ i ∈ s, x i • t.unit i) =
      ∑ i ∈ s, t.label h i * x i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,pair_add,ih,pair_comm h,pair_smul,pair_comm,
        mul_comm (x i)]
      rfl
  exact e _

def zeroSum (h : Word V) : ℂ :=
  ∑ z, if t.δ z = 0 ∧ t.e z = 0 then sgn (pair h z) else 0

theorem annihilate {h : Word V} (ne : t.zeroSum h ≠ 0) {v : Word V}
    (a : t.δ v = 0) (b : t.e v = 0) : pair h v = 0 := by
  by_contra bad
  apply ne
  apply sign_cancel _ (Equiv.addRight v)
  intro z
  simp [map_add,a,b,pair_add,sgn_add,show sgn (pair h v) = -1 by simp [sgn,bad]]
  split <;> simp

theorem correct {h : Word V} (ne : t.zeroSum h ≠ 0) : t.Correct h (t.label h) := by
  intro v hv
  have zero := t.annihilate ne (v:=v+t.lift (t.e v))
    (by rw [map_add,hv,t.section_lift,add_zero]) (by rw [map_add,t.eval_lift,twiceWord])
  rw [pair_add,t.evaluation] at zero
  exact add_right_cancel (zero.trans (CharTwo.add_self_eq_zero _).symm)

/-- Fix the true origin only in the analysis. This is the raw
computational and Fourier read on the quotient label after removing
its physical offset. The two uniform amplitudes are included. -/
def fibre (h o : Word V) (u : Word I) : ℂ :=
  ∑ z, if t.δ z = t.δ o ∧ t.e z = u then sgn (pair h z) else 0

def norm (V : Type) [Fintype V] [DecidableEq V] := amp (Fintype.card (Word V)) ^ 2

def raw (h o : Word V) (b : Word I) : Mat (Word I) :=
  Matrix.of fun y u => norm V * ∑ z, if
      t.δ z = t.δ o ∧ u + t.e z = b ∧ y = t.e (z+o)
    then sgn (pair h z) else 0

theorem fibre_eq (h o : Word V) (y : Word I) :
    t.fibre h o (y+t.e o) = t.zeroSum h * sgn (pair h o) * sgn (pair (t.label h) y) := by
  rw [fibre,zeroSum,Finset.sum_mul,Finset.sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.addRight (o+t.lift y))
  intro z
  simp only [Equiv.coe_addRight,map_add,t.section_lift,add_zero,t.eval_lift,pair_add,
    t.evaluation,sgn_add]
  simp only [add_comm (t.e o) y,add_eq_right]
  split <;> simp [mul_assoc]

theorem raw_entry (h o : Word V) (b y u : Word I) :
    t.raw h o b y u =
      norm V * (if u = y+(b+t.e o) then t.fibre h o (y+t.e o) else 0) := by
  rw [raw,of_apply]
  congr 1
  have iff (z : Word V) : (u + t.e z = b ∧ y = t.e (z+o)) ↔
      (u = y+(b+t.e o) ∧ t.e z = y+t.e o) := by
    rw [map_add]
    constructor
    · rintro ⟨eq,rfl⟩
      rw [← eq,add_add_add_comm,twiceWord,add_zero,add_twice,add_left_comm,twiceWord,add_zero]
      exact ⟨rfl,rfl⟩
    rintro ⟨rfl,e⟩
    rw [e,add_twice,add_left_comm y b,add_assoc,twiceWord,add_zero]
    exact ⟨rfl,rfl⟩
  simp only [iff]
  split
  · rename_i a
    simp only [a,true_and,fibre]
  rename_i a
  simp [a]

def scalar (h o : Word V) := norm V * t.zeroSum h * sgn (pair h o)

theorem ideal (h o : Word V) (b : Word I) :
    t.raw h o b = t.scalar h o • (pauli (0,t.label h) * pauli (b+t.e o,0)) := by
  ext y u
  rw [t.raw_entry,Matrix.smul_apply,smul_eq_mul,pauli_apply,add_zero,t.fibre_eq]
  simp only [pauli,of_apply,zero_pair,sgn_zero,scalar]
  split <;> ring

def correction (r : I ↪ ℕ) (report guess : Word V) (bits : Word I) :=
  pauli (bits + t.e guess,t.decision r report)

def residue (r : I ↪ ℕ) (h o report guess : Word V) (b bits : Word I) : Error I :=
  ((bits+b)+t.e (guess+o), t.decision r report + t.label h)

theorem corrected (r : I ↪ ℕ) (h o report guess : Word V) (b bits : Word I) :
    ∃ α : ℂ, t.correction r report guess bits * t.raw h o b =
      α • pauli (t.residue r h o report guess b bits) := by
  rw [correction,ideal,Matrix.mul_smul,← Matrix.mul_assoc,pauli_mul,Matrix.smul_mul,
    pauli_mul,smul_smul,smul_smul]
  have e : (bits+t.e guess,t.decision r report) + (0,t.label h) + (b+t.e o,0) =
      t.residue r h o report guess b bits := by
    apply Prod.ext
    · simp only [residue,Prod.fst_add,add_zero,map_add]
      ac_rfl
    simp only [residue,Prod.snd_add,add_zero]
  rw [e]
  exact ⟨_,rfl⟩

theorem controlled (r : I ↪ ℕ) {h o report guess : Word V} {b bits : Word I}
    {D a f u : ℕ} (sp : Check.Spread t.e D)
    (ha : weight (bits+b) ≤ a) (hf : weight (report+h) ≤ f)
    (hu : weight (guess+o) ≤ u) :
    ∃ (p : Error I) (α : ℂ), wt p ≤ a + D*u + 2*(f*d) ∧
      t.correction r report guess bits * t.raw h o b = α • pauli p := by
  by_cases ne : t.zeroSum h ≠ 0
  · obtain ⟨α,e⟩ := t.corrected r h o report guess b bits
    refine ⟨_,α,?_,e⟩
    apply le_trans (wt_le_parts _)
    refine Nat.add_le_add ?_ ?_
    · exact (weight_add _ _).trans (Nat.add_le_add ha ((sp _).trans (Nat.mul_le_mul_left _ hu)))
    exact (t.diagonal_bound r (t.correct ne) report).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf))
  refine ⟨0,0,by simp,?_⟩
  simp only [ideal,scalar,not_ne_iff.mp ne,mul_zero,zero_mul,zero_smul]

/-- The estimate and both corrections are functions of the actual
report. A close true origin may be chosen separately on each term. -/
theorem entrance (r : I ↪ ℕ) {answer : Word J → Word V}
    {bad radius U X Y D a f w : ℕ}
    (repair : Check.Reliable t.δ answer bad radius U X Y)
    (sp : Check.Spread t.e D) (small : w ≤ bad)
    (σ : Word J) (report : Word V) (bits : Word I)
    (v h : Word V) (b : Word I) (hs : weight (σ+t.δ v) ≤ w)
    (ha : weight (bits+b) ≤ a) (hf : weight (report+h) ≤ f) :
    ∃ (o : Word V) (p : Error I) (α : ℂ), t.δ o = t.δ v ∧
      weight (answer σ + o) ≤ U*w ∧ wt p ≤ a + D*(U*w) + 2*(f*d) ∧
      t.correction r report (answer σ) bits * t.raw h o b = α • pauli p := by
  obtain ⟨u,e,bound,_⟩ := repair v (σ+t.δ v) (hs.trans small)
  rw [add_comm σ,← add_assoc,twiceWord,zero_add] at e
  let o := answer σ + u
  have near : weight (answer σ + o) ≤ U*w := by
    rw [show answer σ + o = u by rw [show o = answer σ + u from rfl,← add_assoc,twiceWord,zero_add]]
    exact bound.trans (Nat.mul_le_mul_left _ hs)
  obtain ⟨p,α,c,k⟩ := t.controlled r sp ha hf near
  exact ⟨o,p,α,by rw [show o = answer σ + u from rfl,map_add,e,add_twice],near,c,k⟩

end Tests
end Raw

/-- Do not normalize the terms. They all have one observed report
but their true labels and the recovered physical offsets can differ. -/
def combine {Q : Type} [Fintype Q] (j : ℕ) (M : Q → Mat (Word I)) (f : Q → A → ℂ) :
    Op (Word I) A :=
  Matrix.of fun x a => ∑ q, (M q * states (j+1) I) x 0 * f q a

theorem regroup {Q : Type} [Fintype Q] (j : ℕ) (M : Q → Mat (Word I)) (f : Q → A → ℂ)
    (p : Q → Error I) (α : Q → ℂ) (h : ∀ q, M q = α q • pauli (p q))
    {n : ℕ} (small : ∀ q, wt (p q) ≤ n) :
    ∃ c : Error I → A → ℂ, (∀ u, n < wt u → ∀ a, c u a = 0) ∧ combine j M f = imperfect j c := by
  refine ⟨fun u a => ∑ q with p q = u, α q * f q a,?_,?_⟩
  · intro u hu a
    apply Finset.sum_eq_zero
    intro i hi
    exact False.elim (hu.not_ge ((Finset.mem_filter.mp hi).2 ▸ small i))
  ext x a
  rw [combine,imperfect,of_apply,of_apply,← Finset.sum_fiberwise Finset.univ p]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [h,(Finset.mem_filter.mp hq).2,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  ring

namespace Array
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
    {d m s c : ℕ} (X : Moves m k) (Y : Moves s c) {o : Fin m} {w : Fin s}

/-- Each of the three perturbed reports may be charged the entire
allowance. D is a denominator against the installed physical width. -/
def damage (a D U d : ℕ) := a + D*(U*a) + 2*(a*d)

theorem purify (x : Vertical.Connected X o) (y : Vertical.Connected Y w)
    (t : Raw.Tests (Place m s) V J d) (r : Place m s ↪ ℕ)
    {answer : Word J → Word V} {bad radius U B C D a N K loss denom : ℕ}
    (repair : Check.Reliable t.δ answer bad radius U B C) (sp : Check.Spread t.e D)
    (wide : N ≤ K*(m*s)) (radiusN : N < (bad+1)*loss)
    (safe : a*loss ≤ denom) (gap : 2*damage a D U d*K < denom) :
    ∃ L : (Index k c → Word (Place m s)) →ₗ[Bit] Word (Place m s),
      ∀ p, p*denom ≤ N → ∀ (σ : Word J) (report : Word V) (bits : Word (Place m s))
      (Q : Type) [Fintype Q] (v h : Q → Word V) (b : Q → Word (Place m s)),
      (∀ q, weight (σ+t.δ (v q)) ≤ a*p) →
      (∀ q, weight (bits+b q) ≤ a*p) →
      (∀ q, weight (report+h q) ≤ a*p) →
      ∃ origin : Q → Word V,
        (∀ q, t.δ (origin q) = t.δ (v q) ∧ weight (answer σ + origin q) ≤ U*(a*p)) ∧
        ∀ (j : ℕ) (A : Type) (f : Q → A → ℂ) z,
        Network.clean (j+1) (Network.result (both X Y) j (order k c) L z *
          combine j (fun q => t.correction r report (answer σ) bits *
            t.raw (h q) (origin q) (b q)) f) := by
  obtain ⟨L,hl⟩ := concentrated X Y x y wide gap
  refine ⟨L,?_⟩
  intro p hp σ report bits Q _ v h b hs ha hf
  have low : a*p ≤ bad := by
    by_contra! high
    exact radiusN.not_ge (calc
      (bad+1)*loss ≤ a*p*loss := Nat.mul_le_mul_right loss high
      _ = p*(a*loss) := by ring
      _ ≤ p*denom := Nat.mul_le_mul_left p safe
      _ ≤ N := hp)
  choose origin u α eq near cost act using fun q =>
    t.entrance r repair sp low σ report bits (v q) (h q) (b q) (hs q) (ha q) (hf q)
  refine ⟨origin,fun q => ⟨eq q,near q⟩,?_⟩
  intro j A f z
  have small (q) : wt (u q) ≤ damage a D U d*p :=
    (cost q).trans_eq (by unfold damage; ring)
  obtain ⟨c,hc,e⟩ := regroup j _ f u α act small
  rw [e]
  exact hl p hp j A c hc z

end Array

namespace Raw
variable {V J P : Type} [AddCommGroup P] [Module Bit P] {d : ℕ}

/-- A lift from a single good fibre can be dense. Only evaluation of
its products at a single vertex uses the chart width d. -/
def ofProducts (δ : Check V J) (e : Check V I) (lift : Word I →ₗ[Bit] P)
    (mul : P →ₗ[Bit] P →ₗ[Bit] Word V)
    (cocycle : ∀ f g, δ (mul f g) = 0)
    (evaluation : ∀ x y, e (mul (lift x) (lift y)) = x*y)
    (peek : V → P → Word (Fin d))
    (locality : ∀ a u v, peek a u = peek a v → ∀ f, mul f u a = mul f v a) :
    Tests I V J d where
  δ := δ
  e := e
  T i := (mul (lift (Pi.single i 1))).comp lift
  sectionT := fun i v => cocycle _ _
  evalT := by
    intro i v
    rw [LinearMap.comp_apply,evaluation]
    funext k
    by_cases h : k = i
    · simp [h]
    simp [Pi.single_eq_of_ne h]
  probe a v := peek a (lift v)
  localT := fun a v w eq i => locality a _ _ eq _

variable {F : Type} [Field F] [Algebra Bit F]

/-- Restrict the evaluation of the carrier to a single binary plane.
It suffices to import physical qubits at that plane. -/
def plane (cut : F →ₗ[Bit] Bit) (e : Word V →ₗ[Bit] (I → F)) : Check V I where
  toFun z i := cut (e z i)
  map_add' a b := by funext i; simp
  map_smul' a b := by funext i; simp

omit [Fintype I] [DecidableEq I] in
theorem plane_pair (cut : F →ₗ[Bit] Bit) (unit : cut 1 = 1)
    (e : Word V →ₗ[Bit] (I → F)) (lift : Word I →ₗ[Bit] P)
    (mul : P →ₗ[Bit] P →ₗ[Bit] Word V) (atSite : P → I → F)
    (product : ∀ f g i, e (mul f g) i = atSite f i * atSite g i)
    (ok : ∀ x i, atSite (lift x) i = algebraMap Bit F (x i))
    (x y : Word I) : plane cut e (mul (lift x) (lift y)) = x*y := by
  funext i
  change cut (e _ i) = x i*y i
  rw [product,ok,ok,← map_mul,Algebra.algebraMap_eq_smul_one,map_smul,unit,smul_eq_mul,mul_one]

namespace Tests
variable [Fintype V] [DecidableEq V] [Fintype J] (t : Tests I V J d)

/-- Expansion of the uniform input and Fourier measurement with an
arbitrary carrier. Conditional on a true origin the carrier action
only has to agree on its prepared logical input. -/
def transfer {W : Type} (carrier : Word V → W → ℂ) (σ : Word J) (b : Word I) (h : Word V) :
    Op W (Word I) :=
  Matrix.of fun w u => ∑ z, if t.δ z = σ ∧ u + t.e z = b then
    fourier V h z * fourier V z 0 * carrier z w else 0

theorem after {W : Type} (carrier : Word V → W → ℂ) (σ : Word J) (b : Word I) (h o : Word V)
    (trueOrigin : t.δ o = σ) (encode : Op W (Word I))
    (shift : ∀ z, t.δ z = σ → ∀ w, carrier z w = encode w (t.e (z+o))) :
    t.transfer carrier σ b h = encode * t.raw h o b := by
  ext w u
  subst σ
  rw [transfer,of_apply,Matrix.mul_apply]
  simp only [raw,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (t.e (z+o))]
  · by_cases e : t.δ z = t.δ o
    · rw [shift z e]
      simp only [e,true_and,and_true,fourier,of_apply,pair_zero,sgn_zero,norm]
      split <;> ring
    simp [e]
  · intro i _ ne
    simp only [ne,and_false,ite_false,mul_zero]
  simp

theorem exact_input (r : I ↪ ℕ) (o h : Word V) (b : Word I) :
    ∃ α : ℂ, t.correction r h o b * t.raw h o b = α • 1 := by
  have sp : Check.Spread t.e (Fintype.card I) := by
    intro v
    by_cases z : weight v = 0
    · have eq : v = 0 := by
        funext i
        by_contra bad
        exact (show 0 < weight v from Finset.card_pos.mpr
          ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩).ne' z
      simp [eq]
    exact (weight_le _).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z))
  obtain ⟨p,α,c,eq⟩ := t.controlled (h:=h) (o:=o) (b:=b) (bits:=b) (report:=h)
    (guess:=o) (a:=0) (f:=0) (u:=0) r sp (by simp [twiceWord])
    (by simp [twiceWord]) (by simp [twiceWord])
  have zero : sites p = ∅ := Finset.card_eq_zero.mp (by simpa [wt] using c)
  have no (i : I) : p.1 i = 0 ∧ p.2 i = 0 := by
    have a : i ∉ sites p := by rw [zero]; simp
    simpa [sites] using a
  have ep : p = 0 := Prod.ext (funext fun i => (no i).1) (funext fun i => (no i).2)
  exact ⟨α,by rw [eq,ep,pauli_zero]⟩

end Tests
end Raw

end FTQC.Entrance
