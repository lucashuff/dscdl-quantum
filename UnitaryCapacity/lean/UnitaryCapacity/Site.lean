module

public import UnitaryCapacity.Filters
public import UnitaryCapacity.Stationary
public import UnitaryCapacity.Distance

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! One-site data for the two applications. The record exposes
the algebraic tests and the local transition. In particular it has
no optimality, product entropy or coding fields. -/
namespace UnitaryCapacity.Site
open Operators Local Context Expect Stationary Channel Distance Hybrid FilterGram
open scoped ComplexOrder

structure Witness {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]
    (K : E → Matrix A A ℂ) (h : ℝ) where
  U : Matrix A A ℂ
  F : Type
  [finF : Fintype F]
  [decF : DecidableEq F]
  L : F → Matrix A A ℂ
  θ : Matrix A A ℂ
  r : F → ℝ
  I : Type
  [finI : Fintype I]
  [decI : DecidableEq I]
  Y : Type
  [finY : Fintype Y]
  [decY : DecidableEq Y]
  [neY : Nonempty Y]
  D : I → Matrix A A ℂ
  R : I → Matrix A A ℂ
  V : Y → Matrix A A ℂ
  G : Matrix (I × Y) (I × Y) ℝ
  a : Y → I → ℝ
  q : Y → I → ℝ
  tpK : ∑ e,(K e)ᴴ*K e=1
  left : Uᴴ*U=1
  right : U*Uᴴ=1
  aligned : recv (rotate U K)=recv L
  tp : ∑ e,(L e)ᴴ*L e=1
  faithful : θ.PosDef
  normalized : θ.trace=1
  receiver : (recv L θ).PosDef
  weights : ∀ i,0 < r i
  diagonal : env L θ=spec r
  stationarity : ∀ X,tangent L θ X=X.trace*(coherent L θ:ℂ)
  at_ref : coherent L θ=h
  surjective : Function.Surjective (dualL L)
  dimension : Fintype.card I=Fintype.card A^2
  dual : ∀ i j,(D i*R j).trace=if i=j then 1 else 0
  selfD : ∀ i,(D i).IsHermitian
  selfR : ∀ i,(R i).IsHermitian
  definite : ∀ y,(V y).PosDef
  total : ∑ y,V y=(Fintype.card Y:ℂ) • (1 : Matrix A A ℂ)
  uniform : ∀ y,(V y*recv L θ).trace=1
  majorant : hsGram (column L r R V) ≤ G
  two_copy : ∀ y z,(pair D (slice G y z)).PosSemidef
  start : ∀ y,(avg D (a y)).PosDef
  finish : ∀ y,(avg D (q y)).PosDef
  start_total : ∑ y,avg D (a y)=(Fintype.card Y:ℂ) • (1 : Matrix A A ℂ)
  finish_total : ∑ y,avg D (q y)=(Fintype.card Y:ℂ) • (1 : Matrix A A ℂ)
  transition : Transition D G a q

attribute [local instance] Witness.finI Witness.finY Witness.finF
  Witness.decI Witness.decY Witness.decF Witness.neY

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
  [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)] [∀ s,Nonempty (A s)]
  [∀ s,Fintype (E s)] {K : Family E A} {h : S → ℝ}

theorem comparison (W : ∀ s,Witness (K s) (h s))
    {ρ : Matrix (Tuple A) (Tuple A) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace=1) :
    let L := prodK (E := fun s => (W s).F) (fun s => (W s).L)
    let r := prodR (E := fun s => (W s).F) (fun s => (W s).r)
    let V := FilterGram.measure (Y := fun s => (W s).Y) (fun s => (W s).V)
    let τ := tensor (fun s => recv (W s).L (W s).θ)
    ∃ f : Tuple (fun s => (W s).Y) → ℝ,(∀ y,0 < f y) ∧
      (∑ y,(τ*V y).trace.re*(f y)⁻¹^2)=1 ∧
      hsSq (weighted L r ρ (avg V f)) ≤ 1 ∧ (avg V f).PosDef ∧
      ∀ T : Matrix (Tuple A) (Tuple A) ℂ,T.IsHermitian → T*T=τ →
        (T*(avg V f)⁻¹*T*(avg V f)⁻¹).trace.re ≤ 1 := by
  exact Filters.criterion (I := fun s => (W s).I) (Y := fun s => (W s).Y)
    (E := fun s => (W s).F) (D := fun s => (W s).D) (R := fun s => (W s).R)
    (V := fun s => (W s).V) (G := fun s => (W s).G)
    (a := fun s => (W s).a) (q := fun s => (W s).q)
    (τ := fun s => recv (W s).L (W s).θ) (fun s => (W s).L) (fun s => (W s).r)
    (fun s => (W s).dimension) (fun s => (W s).dual)
    (fun s => (W s).selfD) (fun s => (W s).selfR)
    (fun s => (W s).definite) (fun s => (W s).total) (fun s => (W s).uniform)
    (fun s => (W s).majorant) (fun s => (W s).two_copy)
    (fun s => (W s).start) (fun s => (W s).finish)
    (fun s => (W s).start_total) (fun s => (W s).finish_total)
    (fun s => (W s).transition) hp ht

end UnitaryCapacity.Site

