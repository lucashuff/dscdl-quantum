module
public import FTQCParallel.Outputs.Records
public import FTQCParallel.Outputs.Circuits

/-! Actual noiseless FTQC branches, including hidden reset outcomes.
The code length is charged on the selected path, even when some other
outcome would have run for longer. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Flagship Flagship.Converse Finset Matrix FTQCParallel.Entropy
open scoped Classical BigOperators Kronecker

variable {L n C d : ℕ} {Z : Type} [Fintype Z] {G : Hardware (Fin n)} {row : Row}
  {W X Y R T : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype R] [Fintype T]

def ticks : (π : Program (Fin n) Z) → (past : Past (Fin n)) → (z : Z) →
    (π.execute (quiet n) past).priv z → ℕ
  | .done _, _, _, _ => 0
  | .ask u next, past, z, i => ticks (next i.1) (⟨u,i.1⟩ :: past) z i.2.2 + 1

theorem ticks_le (π : Program (Fin n) Z) (past : Past (Fin n))
    (z : Z) (i : (π.execute (quiet n) past).priv z) : ticks π past z i ≤ π.depth := by
  induction π generalizing past with
  | done y => exact le_rfl
  | ask u next ih =>
    rcases i with ⟨w,b,i⟩
    exact Nat.succ_le_succ ((ih w (⟨u,w⟩ :: past) i).trans
      (le_sup (f:=fun y => (next y).depth) (mem_univ w)))

/-- Pathwise strengthening of Converse.encoded. -/
theorem encode_path (bd : G.bounded C) (π : Program (Fin n) Z)
    (hw : π.Every (Layer.physical row G)) (past : Past (Fin n))
    (z : Z) (i : (π.execute (quiet n) past).priv z) (cost : ticks π past z i ≤ d)
    (nz : (π.execute (quiet n) past).K z i ≠ 0) :
    ∃ c : Code n C d, (π.execute (quiet n) past).K z i = decode row bd d c ⊗ₖ (1 : Mat Unit) := by
  induction π generalizing d past with
  | done y => exact encoded bd _ hw (Nat.zero_le _) _ _ _ nz
  | ask u next ih =>
    rcases i with ⟨w,⟨b,c⟩,i⟩
    let j : Past (Fin n) := ⟨u,w⟩ :: past
    let P := (next w).execute (quiet n) j
    change ticks (next w) j z i + 1 ≤ d at cost
    cases d with
    | zero => omega
    | succ d =>
      have k : (u.actual (quiet n past u)).K w (b,c) =
          branch u w b ⊗ₖ (1 : Mat Unit) := by
        rw [Layer.actual_eq]
        change _ * ((1 : Mat (Bits n × Unit)) * _) = _
        rw [Matrix.one_mul,← mul_kronecker_mul,Matrix.one_mul]; rfl
      change P.K z i * (u.actual (quiet n past u)).K w (b,c) ≠ 0 at nz
      obtain ⟨rest,e⟩ := ih w (hw.2 w) j i (Nat.le_of_succ_le_succ cost)
        (by intro a; exact nz (by change P.K z i = 0 at a; rw [a,Matrix.zero_mul]))
      refine ⟨Fin.cons (some (description bd u w b)) rest,?_⟩
      change P.K z i * (u.actual (quiet n past u)).K w (b,c) = _
      change P.K z i = _ at e
      rw [k,e,← mul_kronecker_mul,Matrix.one_mul,decode]
      simp [symbol_ok bd hw.1]

/-- All decoder alternatives stay hidden in the final joint output. -/
def channelOut (M : Installation L n) (K : Mat (Bits n × Unit))
    (p : Bits L × Bits L) (j : Ends M) := choi (decoded M K j) p

def stateOut (M : Installation L n) (K : Mat (Bits n × Unit))
    (w : Bits L) (j : Ends M) := decoded M K j w 0

theorem channelOut_zero (M : Installation L n) : channelOut M 0 = 0 := by
  funext p j
  simp [channelOut,decoded,choi]

theorem stateOut_zero (M : Installation L n) : stateOut M 0 = 0 := by
  funext p j
  simp [stateOut,decoded]

def catalogue (bd : G.bounded C) (row : Row) (d : ℕ) (out : Mat (Bits n × Unit) → W → R → ℂ)
    (c : Code n C d) := out (decode row bd d c ⊗ₖ (1 : Mat Unit))

omit [Fintype W] in
theorem short_record (bd : G.bounded C) (out : Mat (Bits n × Unit) → W → R → ℂ) (zero : out 0 = 0)
    (π : Program (Fin n) Z) (hw : π.Every (Layer.physical row G)) (z : Z)
    (i : (π.execute (quiet n) []).priv z) (cost : ticks π [] z i ≤ d) :
    Represents (catalogue bd row d out) (out ((π.execute (quiet n) []).K z i)) := by
  by_cases h : (π.execute (quiet n) []).K z i = 0
  · refine ⟨fun _ => none,0,le_rfl,?_⟩
    rw [h,zero]
    ext p q
    simp [density,pure,Matrix.sum_apply]
  obtain ⟨c,hc⟩ := encode_path bd π hw [] z i cost h
  refine ⟨c,1,by norm_num,?_⟩
  rw [hc,Complex.ofReal_one,one_smul]
  rfl

variable {F : T → X → Y} [Nonempty X] {p k : ℕ} {ε : ℝ}

def share {B : Type} [Fintype B] (u : B → W → R → ℂ) (long : B → Prop) :=
  (∑ i with long i, weight (u i)) / ∑ i, weight (u i)

theorem physical_records (bd : G.bounded C) (hn : 1 ≤ n) (row : Row)
    (e : X × Y ↪ W) (b : Budget F p k) (cap : price C * n * d ≤ k)
    (out : Mat (Bits n × Unit) → W → R → ℂ) (zero : out 0 = 0) :
    ∃ S : Finset T, S.card * 2^k ≤ Fintype.card T ∧
    ∀ t ∉ S, ∀ (Z : Type) [Fintype Z] (π : Program (Fin n) Z),
      π.Every (Layer.physical row G) → ∀ z : Z,
      let I := π.execute (quiet n) []
      let u := fun i : I.priv z => out (I.K z i)
      Capacity.tol p ≤ 1-ε → 0 ≤ ε → 0 < ∑ i, weight (u i) →
      Close (mix u) (pure (graph e (F t))) ε →
      0 < (1-ε)/(1+ε) ∧ (1-ε)/(1+ε) ≤
        share u (fun i => d < ticks π [] z i) := by
  let v := catalogue bd row d out
  refine ⟨exceptions e F p v, exception_bound e b v ?_,?_⟩
  · exact (Converse.count C d hn).trans (Nat.pow_le_pow_right (by decide) cap)
  intro t good Z _ π hw z I u a nn pos close
  exact long_fraction e v good a nn u (fun i => d < ticks π [] z i)
    (fun i hi => short_record bd out zero π hw z i (le_of_not_gt hi)) pos close

end FTQC.Outputs
end
