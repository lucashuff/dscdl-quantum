module

public import UnitaryCapacity.Site
public import UnitaryCapacity.BinaryStep
public import UnitaryCapacity.Resolution

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The diamond-norm hypotheses supply all the one-site data for
the common comparison, including strict receiver effects. -/
namespace UnitaryCapacity.BinarySite
open Operators Channel Stationary Transport Distance Frames Packing Resolution Site
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

theorem supply {K : E → Matrix A A ℂ} {U : Matrix A A ℂ} {δ : ℝ}
    (hd : 2 ≤ Fintype.card A) (htp : ∑ i,(K i)ᴴ*K i=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (hδ : 0 ≤ δ)
    (hb : δ ≤ 1/(10^10*(Fintype.card A:ℝ)^14)) (hn : diamondAtMost K U δ) :
    Nonempty (Witness K (Q₁ K)) := by
  obtain ⟨p,L,r,D,R,V,hL,ht,hp,htr,htau,hr,he,hst,hval,hdu,hD,hR,hd₀,hv₀,hDP,
    hVP,hmatch,hf⟩ := resolve hd htp hu hu' hδ hb hn
  have hn' : near L δ := by
    intro X
    rw [← Compression.dual_eq hL]
    exact rotated_near hu hu' hn.1 X
  obtain ⟨_,_,_,hδ',_⟩ := Interior.radius_budget (by exact_mod_cast hd) hb
  have h1 : (spec r).trace=1 := by
    rw [← he,env,joint_trace,Matrix.one_mul,recv_trace ht,htr]
  have hbound := Packing.compare (hsGram_psd (cylinder L r R V))
    (fun w => local_bound hr h1 hmatch w (hf w))
  rw [physical_gram] at hbound
  have hh (i) : (V i*recv L (R none)).trace=if i=none then 1 else 0 := by
    rw [hmatch]; cases i <;> simp [centre]
  exact ⟨{
    U := U
    F := {i // 0 < p i}
    L := L
    θ := R none
    r := r
    I := Option (Fin (Fintype.card A^2-1))
    Y := Fin (Fintype.card A^2-1) → Bool
    D := D
    R := R
    V := signs V
    G := classicalGram
    a := SignsLocal.reply Binary.v
    q := SignsLocal.reply 1
    tpK := htp
    left := hu
    right := hu'
    aligned := hL
    tp := ht
    faithful := hp
    normalized := htr
    receiver := htau
    weights := hr
    diagonal := he
    stationarity := hst
    at_ref := hval.symm
    surjective := (recoverable hn' hδ').1.2
    dimension := (dims hd).1
    dual := hdu
    selfD := hD
    selfR := hR
    definite := hVP
    total := SignsLocal.header hv₀
    uniform := fun y => by rw [Matrix.trace_mul_comm];exact uniform_trace hh y
    majorant := hbound
    two_copy := BinaryStep.pair_first hDP
    start := SignsLocal.strict ⟨le_rfl,Binary.v_lt.le⟩ hDP
    finish := SignsLocal.strict ⟨Binary.v_lt.le,le_rfl⟩ hDP
    start_total := SignsLocal.total _ hd₀
    finish_total := SignsLocal.total _ hd₀
    transition := BinaryStep.transition hDP
  }⟩

end UnitaryCapacity.BinarySite

