module

public import Variance.Selection
public import Variance.Cuts
public import Variance.ProductStates
public import Variance.Basis
public import Variance.Length

@[expose] public section

noncomputable section
namespace Variance.Coding
open Matrix Entropy RandomCode ProductStates Tensor Filter Real
open scoped ComplexOrder
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] {K H : I → Matrix B A ℂ}
  {F : Op A} {V : Op B} {a : A → ℝ} {b : B → ℝ} {c : I → ℝ}
  {δ t ε r : ℝ} {n : ℕ}

theorem at_length [Nonempty A] (hK : ∑ i, (K i)ᴴ * K i = 1)
    (ha : ∑ x, a x = 1) (hF : Fᴴ * F = Entropy.diag a)
    (hb : ∀ y, 0 ≤ b y) (hs : ∑ y, b y = 1) (hV : Vᴴ * V = 1)
    (hB : let T := flat (fun i => K i * F)
          T * Tᴴ = V * Entropy.diag b * Vᴴ)
    (hc : ∀ i, 0 ≤ c i) (hcs : ∑ i, c i = 1)
    (hC : reduced (fun i => K i * F) = Entropy.diag c)
    (hr : 0 < r) (hd : 0 < δ) (hgap : 4*δ = Typical.entropy b-Typical.entropy c-r*log 2)
    (ht : 0 < t) (ht' : t ≤ 1) (he : 4*t ≤ ε)
    (hn : 0 < n)
    (h : 4*(Typical.variance b+Typical.variance c+√8*δ)/(δ^2*t^2) ≤ (n:ℝ)) :
    Converse.sends (family (Fin n) K) n r ε := by
  obtain ⟨P,hp,h2,h1,hz⟩ := Cuts.receiver hn hd hb hs (power (Fin n) V) (product_unitary hV)
  obtain ⟨hD,hR,_⟩ := rounding hr n
  let g := fun j : {i : Fin n → I // Typical.low c n δ ≤ Typical.mass c i} => j.val
  have hg : Function.Injective g := Subtype.val_injective
  have hsize := effective_size hr hgap (Nat.cast_nonneg _)
    (Typical.heavy_count n δ hc hcs)
  refine finite_code hD hR (trace_preserving hK) (product_norm hF)
    (Typical.total _ ha) (product_reduced hC) (Typical.mass_nonneg hc) (Typical.total _ hcs)
    hp h2 hg (Cuts.environment hn hd hc hcs) ?_ (by positivity) hsize ht ht' he
    (budget_length hn hd ht h)
  dsimp only
  rw [product_receive hB]
  exact ⟨h1,hz⟩

omit [DecidableEq A] [DecidableEq I] in
lemma transfer (h : Channel.pull H = Channel.pull K)
    (hs : Converse.sends H n r ε) : Converse.sends K n r ε := by
  obtain ⟨d,e,f,U,W,hU,hW,hd,hr,he⟩ := hs
  exact ⟨d,e,f,U,W,hU,hW,hd,hr,by rwa [← h]⟩

/-- The direct coding theorem for strict positive rates with minimum
pure-state overlap. All coding and recovery operations are finite Kraus lists. -/
theorem direct (K : I → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ρ : Op A)
    (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (r : ℝ) (hr : 0 < r)
    (hi : r * log 2 < States.information K ρ hp) :
    Converse.achievable (fun n => family (Fin n) K) r := by
  have : Nonempty A := by
    by_contra he
    have : IsEmpty A := not_nonempty_iff.mp he
    simp [trace] at hρ
  obtain ⟨H,F,V,a,b,c,hp',hH,ha,hF,hb,hs,hV,hB,hc,hcs,hC,hI⟩ :=
    Basis.spectral_data hK hp hρ
  rw [hI] at hi
  let δ := (Typical.entropy b-Typical.entropy c-r*log 2)/4
  have hd : 0 < δ := div_pos (sub_pos.mpr hi) (by norm_num)
  intro ε hε
  let t := min 1 (ε/4)
  have ht : 0 < t := lt_min one_pos (by positivity)
  have he : 4*t ≤ ε := by linarith only [show t ≤ ε/4 from min_le_right _ _]
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(Typical.variance b+Typical.variance c+√8*δ)/(δ^2*t^2))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N] with n hn hn'
  apply transfer (pull_equal hp')
  exact at_length hH ha hF hb hs hV hB hc hcs hC hr hd (by dsimp [δ]; ring)
    ht (min_le_left _ _) he hn (hN.le.trans (by exact_mod_cast hn'))

end Variance.Coding
end
