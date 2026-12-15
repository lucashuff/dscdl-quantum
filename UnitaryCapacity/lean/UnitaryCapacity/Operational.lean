module

public import UnitaryCapacity.Additivity
public import UnitaryCapacity.Completion

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Rate convention and operational capacity. Arbitrarily many encoder
and decoder Kraus operators are allowed independently at each block length. -/
namespace UnitaryCapacity.Operational
open Channel Coding Additivity Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]

def feasible (K : E → Matrix A A ℂ) (k : ℕ) (u : ℝ) : Prop :=
  ∃ (f g : ℕ) (C : Fin f → Matrix A (Fin k) ℂ) (D : Fin g → Matrix (Fin k) A ℂ),
    (∑ i,(C i)ᴴ*C i=1) ∧ (∑ j,(D j)ᴴ*D j=1) ∧ u ≤ fidelity K C D

def achievable (K : E → Matrix A A ℂ) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧
    (n:ℝ)*(R-ε) ≤ Real.log k ∧ feasible (power K n) k (1-ε)

def capacity (K : E → Matrix A A ℂ) := sSup {R : ℝ | achievable K R}

theorem reindex {F G : Type} [Fintype F] [Fintype G] {k : ℕ}
    {K : E → Matrix A A ℂ} {C : F → Matrix A (Fin k) ℂ} {D : G → Matrix (Fin k) A ℂ}
    (hc : ∑ i,(C i)ᴴ*C i=1) (hd : ∑ j,(D j)ᴴ*D j=1) {u : ℝ}
    (hu : u ≤ fidelity K C D) : feasible K k u := by
  let f := (Fintype.equivFin F).symm
  let g := (Fintype.equivFin G).symm
  refine ⟨_,_,fun i => C (f i),fun j => D (g j),?_,?_,?_⟩
  · exact (f.sum_comp (fun i => (C i)ᴴ * C i)).trans hc
  · exact (g.sum_comp (fun j => (D j)ᴴ * D j)).trans hd
  apply hu.trans_eq
  simp only [fidelity]
  rw [← f.sum_comp (fun i => ∑ e, ∑ j, Complex.normSq (D j*K e*C i).trace)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ =>
    (g.sum_comp (fun j => Complex.normSq (D j*K e*C (f i)).trace)).symm

theorem exp_decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-((n:ℝ)*c))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hc))

theorem achievable_le {K : E → Matrix A A ℂ} {H R : ℝ}
    (hc : ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c)))
    (hr : achievable K R) : R ≤ H := by
  by_contra! h
  let g := (R-H)/2
  have hg : 0 < g := by unfold g; linarith
  let ε := min g (1/2)
  have hε : 0 < ε := lt_min hg (by norm_num)
  obtain ⟨c,hc',hbound⟩ := hc g hg
  obtain ⟨n,h₁,h₂,h₃⟩ := ((hr.2 ε hε).and (hbound.and
    ((exp_decay hc').eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))).exists
  obtain ⟨k,hk,hlog,hf⟩ := h₁
  have hlog' : (n:ℝ)*(H+g) ≤ Real.log k :=
    (mul_le_mul_of_nonneg_left (by unfold g; linarith [show ε ≤ (R-H)/2 from min_le_left _ _])
      (Nat.cast_nonneg _)).trans hlog
  have := h₂ k hk hlog' _ hf
  linarith [show ε ≤ 1/2 from min_le_right _ _]

theorem equality_of_rates {K : E → Matrix A A ℂ} {H : ℝ}
    (hd : ∀ R : ℝ, 0 ≤ R → R < H → achievable K R)
    (hz : achievable K 0)
    (hc : ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 0 < k → (n:ℝ)*(H+g) ≤ Real.log k →
      ∀ u : ℝ, feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c))) :
    capacity K=H := by
  have hu : H ∈ upperBounds {R : ℝ | achievable K R} := fun _ h => achievable_le hc h
  have hb : BddAbove {R : ℝ | achievable K R} := ⟨H,hu⟩
  have hl : 0 ≤ capacity K := le_csSup hb hz
  have hne : {R : ℝ | achievable K R}.Nonempty := ⟨0,hz⟩
  apply le_antisymm (csSup_le hne (fun _ h => hu h))
  by_contra! h
  obtain ⟨R,hR,hR'⟩ := exists_between h
  exact hR.not_ge (le_csSup hb (hd R (hl.trans hR.le) hR'))

theorem unit_feasible [Nonempty A] {K : E → Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) {u : ℝ} (hu : u ≤ 1) :
    feasible K 1 u := by
  obtain ⟨C,_,hc⟩ := Completion.fill (C := fun _ : Empty => (0 : Matrix A (Fin 1) ℂ))
    (by rw [Fintype.sum_empty];exact zero_le_one)
  obtain ⟨D,_,hd⟩ := Completion.fill (C := fun _ : Empty => (0 : Matrix (Fin 1) A ℂ))
    (by rw [Fintype.sum_empty];exact zero_le_one)
  refine reindex (K := K) hc hd (hu.trans_eq ?_)
  have h := tp_mass (composite_tp ht hc hd)
  have he (T : Matrix (Fin 1) (Fin 1) ℂ) : Operators.hsSq T=Complex.normSq T.trace := by
    simp [Operators.hsSq_entries, Matrix.trace, Matrix.diag]
  simp only [fidelity,Fintype.card_fin,Nat.cast_one,one_pow,div_one]
  simpa only [Fintype.sum_prod_type,he,composite,Fintype.card_fin,Nat.cast_one] using h.symm

theorem zero_achievable [Nonempty A] {K : E → Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) : achievable K 0 := by
  classical
  refine ⟨le_rfl,fun ε hε => Eventually.of_forall fun n => ⟨1,one_pos,?_,?_⟩⟩
  · rw [Nat.cast_one,Real.log_one]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · exact unit_feasible (prodK_tp (fun _ => ht)) (by linarith)

theorem feasible_aligned {M : Type} [Fintype M]
    {K : E → Matrix A A ℂ} {L : M → Matrix A A ℂ} {U : Matrix A A ℂ}
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (he : recv (Distance.rotate U K)=recv L) {k : ℕ} (hk : 0 < k) (u : ℝ) :
    feasible K k u ↔ feasible L k u := by
  let : NeZero k := ⟨hk.ne'⟩
  constructor
  · rintro ⟨f,g,C,D,hc,hd,h⟩
    rw [rotate_fidelity hu',fidelity_congr he] at h
    exact ⟨f,g,C,fun j => D j*U,hc,decode_rotation hu hd,h⟩
  · rintro ⟨f,g,C,D,hc,hd,h⟩
    have hU : (Uᴴ)ᴴ*Uᴴ=1 := by rwa [conjTranspose_conjTranspose]
    refine ⟨f,g,C,fun j => D j*Uᴴ,hc,decode_rotation hU hd,?_⟩
    rw [rotate_fidelity hu',fidelity_congr he]
    simpa only [Matrix.mul_assoc,hu,Matrix.mul_one] using h

theorem powers_aligned {M : Type} [Fintype M]
    {K : E → Matrix A A ℂ} {L : M → Matrix A A ℂ} {U : Matrix A A ℂ}
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (he : recv (Distance.rotate U K)=recv L)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (u : ℝ) :
    feasible (power K n) k u ↔ feasible (power L n) k u := by
  classical
  obtain ⟨h,h'⟩ := Transport.unitary_tensor (S := Fin n) (B := fun _ => A)
    (U := fun _ => U) (fun _ => hu) (fun _ => hu')
  refine feasible_aligned h h' ?_ hk u
  rw [power,power,Transport.prod_rotate]
  exact Transport.prod_recv_eq (fun _ => he)

theorem achievable_aligned {M : Type} [Fintype M]
    {K : E → Matrix A A ℂ} {L : M → Matrix A A ℂ} {U : Matrix A A ℂ}
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (he : recv (Distance.rotate U K)=recv L) (R : ℝ) :
    achievable K R ↔ achievable L R := by
  constructor
  · refine fun h => ⟨h.1,fun ε hε => (h.2 ε hε).mono ?_⟩
    rintro n ⟨k,hk,hr,hc⟩
    exact ⟨k,hk,hr,(powers_aligned hu hu' he n hk _).mp hc⟩
  · refine fun h => ⟨h.1,fun ε hε => (h.2 ε hε).mono ?_⟩
    rintro n ⟨k,hk,hr,hc⟩
    exact ⟨k,hk,hr,(powers_aligned hu hu' he n hk _).mpr hc⟩

end UnitaryCapacity.Operational

