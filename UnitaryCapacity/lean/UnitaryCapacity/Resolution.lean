module

public import UnitaryCapacity.Estimates
public import UnitaryCapacity.Construction
public import UnitaryCapacity.Interior
public import UnitaryCapacity.Traceless
public import UnitaryCapacity.Compression
public import UnitaryCapacity.Transport

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Construction at one site. The conclusion exhibits the matrices, proves
the stationarity equation on *all* complex matrices, and bounds the local
quadratic form. The diamond hypothesis is the dual completely bounded norm. -/
namespace UnitaryCapacity.Resolution
open Operators Spectral Channel Exchange Distance Stationary Optimization Products
open Interior Compression Transport Estimates Frames Packing Construction
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

omit [Fintype E] in
theorem faithful {r : E → ℝ} (hr : ∀ i, 0 < r i) : (spec r).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact pow_pos (lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨(hr i).le,rfl⟩)
    (Ne.symm (Complex.ofReal_ne_zero.mpr (hr i).ne'))) _

omit [DecidableEq A] in
theorem dims (h : 2 ≤ Fintype.card A) :
    Fintype.card (Option (Fin (Fintype.card A^2-1))) = Fintype.card A^2 ∧
    1 ≤ (Fintype.card (Fin (Fintype.card A^2-1)):ℝ) ∧
    (Fintype.card (Fin (Fintype.card A^2-1)):ℝ) ≤ (Fintype.card A:ℝ)^2 := by
  have h' : 4 ≤ Fintype.card A^2 := by nlinarith
  simp only [Fintype.card_option,Fintype.card_fin]
  exact ⟨by omega,by exact_mod_cast (show 1 ≤ Fintype.card A^2-1 by omega),
    by exact_mod_cast Nat.sub_le (Fintype.card A^2) 1⟩

theorem resolve {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hd : 2 ≤ Fintype.card A) (htp : ∑ i, (K i)ᴴ*K i=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hδ : 0 ≤ δ)
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) (hn : diamondAtMost K U δ) :
    ∃ (p : E → ℝ) (L : {i // 0 < p i} → Matrix A A ℂ) (r : {i // 0 < p i} → ℝ)
      (D R V : Option (Fin (Fintype.card A^2-1)) → Matrix A A ℂ),
      recv (rotate U K)=recv L ∧ (∑ i, (L i)ᴴ*L i=1) ∧
      (R none).PosDef ∧ (R none).trace=1 ∧ (recv L (R none)).PosDef ∧
      (∀ i, 0 < r i) ∧ env L (R none)=spec r ∧
      (∀ X, tangent L (R none) X=X.trace*(coherent L (R none):ℂ)) ∧
      Q₁ K=coherent L (R none) ∧
      (∀ i j, (D i*R j).trace=if i=j then 1 else 0) ∧
      (∀ i, (D i).IsHermitian) ∧ (∀ i, (R i).IsHermitian) ∧ D none=1 ∧ V none=1 ∧
      (∀ x, (signs D x).PosDef) ∧ (∀ x, (signs V x).PosDef) ∧
      (∀ i j, (V j*recv L (R i)).trace=(centre i j:ℂ)) ∧
      ∀ w : Pair (Fin (Fintype.card A^2-1)) → ℝ, ∃ b : ℂ,
        hsSq (synthesis L r R V w - b • root r) ≤ budget (fun i j => w (i,j)) := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hd' : 2 ≤ (Fintype.card A:ℝ) := by exact_mod_cast hd
  have ht' := rotate_tp hu' htp
  have hnear := rotated_near hu hu' hn.1
  have hamp := amplification hu hu' hn A
  obtain ⟨θ,hθ,ht,hm⟩ := exists_maximum ht'
  have h0 := uniform_mem (A := A)
  obtain ⟨hf,hb'⟩ := interior ht' hδ hd' hb hnear hamp hθ ht (hm _ h0.1 h0.2)
  have hd0 : 0 < (2*(Fintype.card A:ℝ))⁻¹ := by positivity
  obtain ⟨p,L,r,hL,htL,he,hr,hs,hc,hne⟩ := compress ht' hθ ht hd0 hf
  let : Nonempty {i // 0 < p i} := hne
  rw [hL] at hb'
  have hmL (ρ : Matrix A A ℂ) (hp : ρ.PosSemidef) (htρ : ρ.trace=1) :
      coherent L ρ ≤ coherent L θ := by
    rw [← coherent_eq_recv hL hp,← coherent_eq_recv hL hθ]
    exact hm ρ hp htρ
  have hst := stationary htL ht hd0 hf hb' (by rw [he]; exact faithful hr) hmL
  have hval : Q₁ K=coherent L θ :=
    (optimized_eq (fun _ hp => aligned hu hu' hL hp)).trans (value hθ ht hmL)
  have he' : env L θ=diagR (fun i => r i^4) := by
    simp only [he,spec,diagR,Complex.ofReal_pow]
  obtain ⟨e,htop⟩ := diagonal_peak ht' hL hamp hθ ht he' (fun i => (pow_pos (hr i) _).le)
  have hnear' : near L δ := by
    intro X
    rw [← dual_eq hL]
    exact hnear X
  obtain ⟨_,_,_,hδ',_⟩ := radius_budget hd' hb
  obtain ⟨hinv,hnorm⟩ := recoverable hnear' hδ'
  obtain ⟨_,hm',hm''⟩ := dims hd
  obtain ⟨F,hF,htt,ho⟩ := Traceless.basis_exists A
  obtain ⟨D,R,V,hr0,hd₀,hv₀,hdu,hD,hR,hDP,hVP,hmatch,horth,hv⟩ :=
    frames htL hinv hnorm hθ ht (lt_of_lt_of_le zero_lt_one hm') hF htt ho
  subst θ
  refine ⟨p,L,r,D,R,V,hL,htL,of_floor hd0 hf,ht,hb',hr,he,hst,hval,hdu,hD,hR,
    hd₀,hv₀,hDP,hVP,hmatch,?_⟩
  exact local_residual e hd' hm' hm'' hb (by exact_mod_cast hc) hr hs htop he hf hR
    (purity_le_one hθ ht) horth hv₀ (v := fun i => ‖V i‖^2)
    (fun _ => square_upper _ le_rfl) hv

end UnitaryCapacity.Resolution

