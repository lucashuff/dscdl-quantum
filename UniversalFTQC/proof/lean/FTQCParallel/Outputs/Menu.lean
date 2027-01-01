module
public import FTQCParallel.Outputs.Hardware

/-! Finite local menus beyond the special FTQC alphabet. A symbol names
the operation and its full outcome, including any refinement used. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Finset FTQCParallel.Entropy
open scoped Classical BigOperators ComplexConjugate

variable {n C radius r d p k : ℕ} {G : Hardware (Fin n)}
  {A W X Y R T B : Type} [Fintype A] [Fintype W] [Fintype X] [Fintype Y]
  [Fintype R] [Fintype T] [Fintype B]

def ball (G : Hardware (Fin n)) : ℕ → Fin n → Finset (Fin n)
  | 0, i => {i}
  | t+1, i => (insert i (univ.filter fun j => G.adj i j)).biUnion (ball G t)

theorem ball_bound (bd : G.bounded C) (t : ℕ) (i : Fin n) : (ball G t i).card ≤ (C+1)^t := by
  induction t generalizing i with
  | zero => simp [ball]
  | succ t ih =>
    rw [ball,pow_succ']
    refine card_biUnion_le.trans ((sum_le_sum (fun j _ => ih j)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_insert_le .. |>.trans (Nat.add_le_add_right (bd i) 1))

/-- One optional anchor per site. Disjoint gates fit by choosing an occupied
site as anchor. Overlaps and unused support fields only enlarge this menu. -/
abbrev Tick (G : Hardware (Fin n)) (A : Type) (radius r : ℕ) :=
  (i : Fin n) → Option (A × (Fin r → Option ↥(ball G radius i)))

def symbols (C radius r : ℕ) (A : Type) [Fintype A] :=
  Fintype.card A * ((C+1)^radius + 1)^r + 1

theorem tick_count (bd : G.bounded C) :
    Fintype.card (Tick G A radius r) ≤ (symbols C radius r A)^n := by
  rw [Fintype.card_pi]
  refine le_trans (b:=∏ _ : Fin n, symbols C radius r A) ?_ (by simp)
  refine prod_le_prod fun i _ => ?_
  simp only [symbols,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (ball_bound bd radius i) _) _)) _

/-- Stops are distinct from idle layers. -/
def unpack : (d : ℕ) → (Fin d → Option A) → List A
  | 0, _ => []
  | d+1, f => match f 0 with
    | none => []
    | some a => a :: unpack d (fun i => f i.succ)

omit [Fintype A] in
theorem padded (w : List A) (h : w.length ≤ d) : ∃ f : Fin d → Option A, unpack d f = w := by
  induction d generalizing w with
  | zero => exact ⟨fun _ => none, by simpa [unpack] using (List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_le_zero h)).symm⟩
  | succ d ih =>
    cases w with
    | nil => exact ⟨fun _ => none,rfl⟩
    | cons a w =>
      obtain ⟨f,hf⟩ := ih w (Nat.le_of_succ_le_succ h)
      exact ⟨Fin.cons (some a) f,by simp [unpack,hf]⟩

def paths (run : List A → W → R → ℂ) (d : ℕ) (f : Fin d → Option A) := run (unpack d f)

theorem path_count (hn : 1 ≤ n) (bd : G.bounded C) (radius r d : ℕ) (A : Type) [Fintype A] :
    Fintype.card (Fin d → Option (Tick G A radius r)) ≤ 2^((symbols C radius r A+1)*n*d) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,pow_mul]
  apply Nat.pow_le_pow_left
  let s := symbols C radius r A
  have hs : s ≤ 2^s := (Nat.lt_two_pow_self).le
  have a : s*n+1 ≤ (s+1)*n := by rw [Nat.add_mul]; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0<2) a)
  rw [pow_succ, pow_mul]
  have x := (tick_count (radius:=radius) (r:=r) (A:=A) bd).trans (Nat.pow_le_pow_left hs n)
  have z : 0 < ((2:ℕ)^s)^n := by positivity
  omega

/-- A classical coin attached to a path scales the entire purification. -/
def coin (z : ℂ) (v : W → R → ℂ) : W → R → ℂ := fun w i => z * v w i

omit [Fintype W] in
theorem coin_density (z : ℂ) (v : W → R → ℂ) :
    density (coin z v) = (↑(‖z‖^2) : ℂ) • density v := by
  unfold density
  rw [Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  ext p q
  simp only [pure,Matrix.of_apply,coin,map_mul,Matrix.smul_apply,smul_eq_mul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

variable {F : T → X → Y} [Nonempty X] {ε : ℝ}

theorem finite_menu (e : X × Y ↪ W) (b : Budget F p k) (d : ℕ)
    (run : List A → W → R → ℂ) (cap : Fintype.card (Fin d → Option A) ≤ 2^k) :
    ∃ S : Finset T, S.card * 2^k ≤ Fintype.card T ∧
      ∀ t ∉ S, ∀ (B : Type) [Fintype B] (history : B → List A) (c : B → ℂ),
      let u := fun i => coin (c i) (run (history i))
      Capacity.tol p ≤ 1-ε → 0 ≤ ε → 0 < ∑ i, weight (u i) →
      Close (mix u) (pure (graph e (F t))) ε →
      0 < (1-ε)/(1+ε) ∧ (1-ε)/(1+ε) ≤ share u (fun i => d < (history i).length) := by
  refine ⟨_,exception_bound e b (paths run d) cap,?_⟩
  intro t h B _ history c u a nn pos close
  refine long_fraction e (paths run d) h a nn u (fun i => d < (history i).length) ?_ pos close
  intro i hi
  obtain ⟨f,hf⟩ := padded (history i) (le_of_not_gt hi)
  refine ⟨f,‖c i‖^2,sq_nonneg _,?_⟩
  rw [paths,hf]
  exact coin_density _ _

theorem bounded_menu (e : X × Y ↪ W) (b : Budget F p k) (bd : G.bounded C) (hn : 1 ≤ n)
    (run : List (Tick G A radius r) → W → R → ℂ) (cap : (symbols C radius r A+1)*n*d ≤ k) :
    ∃ S : Finset T, S.card * 2^k ≤ Fintype.card T ∧
      ∀ t ∉ S, ∀ (B : Type) [Fintype B] (history : B → List (Tick G A radius r)) (c : B → ℂ),
      let u := fun i => coin (c i) (run (history i))
      Capacity.tol p ≤ 1-ε → 0 ≤ ε → 0 < ∑ i, weight (u i) →
      Close (mix u) (pure (graph e (F t))) ε →
      0 < (1-ε)/(1+ε) ∧ (1-ε)/(1+ε) ≤ share u (fun i => d < (history i).length) :=
  finite_menu e b d run ((path_count hn bd radius r d A).trans (Nat.pow_le_pow_right (by decide) cap))

end FTQC.Outputs
end
