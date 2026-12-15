module

public import UnitaryCapacity.Optimization
public import UnitaryCapacity.Products
public import UnitaryCapacity.Distance

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Representation independence, output rotations and the optimized
one-use functional. -/
namespace UnitaryCapacity.Transport
open Operators Spectral Channel Exchange Distance Stationary Optimization Products
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E F : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq F]

/-- Optimized one-use coherent information in nats. -/
def Q₁ (K : E → Matrix B A ℂ) : ℝ := sSup (coherent K '' states A)

omit [DecidableEq A] in
theorem value {K : E → Matrix B A ℂ}
    {θ : Matrix A A ℂ} (hp : θ.PosSemidef) (ht : θ.trace=1)
    (hm : ∀ ρ : Matrix A A ℂ, ρ.PosSemidef → ρ.trace=1 → coherent K ρ ≤ coherent K θ) :
    Q₁ K=coherent K θ := by
  have h : IsGreatest (coherent K '' states A) (coherent K θ) := by
    refine ⟨⟨θ,⟨hp,ht⟩,rfl⟩,?_⟩
    rintro _ ⟨ρ,⟨hρ,hn⟩,rfl⟩
    exact hm ρ hρ hn
  exact h.csSup_eq

theorem maximizing [Nonempty A] {K : E → Matrix B A ℂ} (htp : ∑ e, (K e)ᴴ*K e=1) :
    IsGreatest (coherent K '' states A) (Q₁ K) := by
  obtain ⟨θ,hθ,ht,hm⟩ := exists_maximum htp
  rw [value hθ ht hm]
  refine ⟨⟨θ,⟨hθ,ht⟩,rfl⟩,?_⟩
  rintro _ ⟨ρ,⟨hρ,hn⟩,rfl⟩
  exact hm ρ hρ hn

theorem coherent_eq_recv {K : E → Matrix B A ℂ} {L : F → Matrix B A ℂ}
    (h : recv K=recv L) {ρ : Matrix A A ℂ} (hp : ρ.PosSemidef) :
    coherent K ρ=coherent L ρ := by
  rw [coherent,coherent,h,env_entropy_congr h hp]

omit [DecidableEq A] in
theorem coherent_rotate {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (K : E → Matrix B A ℂ) {ρ : Matrix A A ℂ} (hp : ρ.PosSemidef) :
    coherent (rotate U K) ρ=coherent K ρ := by
  have ha : (Uᴴ)ᴴ*Uᴴ=1 := by rw [conjTranspose_conjTranspose,hu']
  have hb : Uᴴ*(Uᴴ)ᴴ=1 := by rw [conjTranspose_conjTranspose,hu]
  have h := unitary_entropy ha hb (recv_pos K hp).1
  rw [conjTranspose_conjTranspose] at h
  rw [coherent,coherent,env_rotate hu',recv_rotate,h]

theorem aligned {U : Matrix B B ℂ} {K : E → Matrix B A ℂ} {L : F → Matrix B A ℂ}
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (he : recv (rotate U K)=recv L)
    {ρ : Matrix A A ℂ} (h : ρ.PosSemidef) :
    coherent K ρ=coherent L ρ :=
  (coherent_rotate hu hu' K h).symm.trans (coherent_eq_recv he h)

omit [DecidableEq A] in
theorem optimized_eq {K : E → Matrix B A ℂ} {L : F → Matrix B A ℂ}
    (he : ∀ ρ : Matrix A A ℂ, ρ.PosSemidef → coherent K ρ=coherent L ρ) :
    Q₁ K=Q₁ L := by
  unfold Q₁
  exact congrArg sSup (Set.EqOn.image_eq fun _ h => he _ h.1)

section Many
variable {S : Type*} [Fintype S] [DecidableEq S] {A B E F : S → Type*}
    [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)]
    [∀ t,Fintype (B t)] [∀ t,DecidableEq (B t)]
    [∀ t,Fintype (E t)] [∀ t,DecidableEq (E t)]
    [∀ t,Fintype (F t)] [∀ t,DecidableEq (F t)]
    [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,B t)]
    [DecidableEq (∀ t,E t)] [DecidableEq (∀ t,F t)]

omit [(t : S) → Fintype (B t)] [(t : S) → DecidableEq (B t)] [(t : S) → DecidableEq (E t)] [(t : S) → DecidableEq (F t)] [DecidableEq ((t : S) → B t)] [DecidableEq ((t : S) → E t)] [DecidableEq ((t : S) → F t)] in
theorem prod_recv_eq {K : ∀ t,E t → Matrix (B t) (A t) ℂ}
    {L : ∀ t,F t → Matrix (B t) (A t) ℂ} (h : ∀ t, recv (K t)=recv (L t)) :
    recv (prodK K)=recv (prodK L) := by
  have he (i j : ∀ t,A t) :
      recvL (prodK K) (Matrix.single i j 1)=recvL (prodK L) (Matrix.single i j 1) := by
    change recv _ _=recv _ _
    rw [← tensor_single i j,recv_tensor,recv_tensor]
    exact congrArg tensor (funext fun t => congrFun (h t) _)
  funext X
  change recvL (prodK K) X=recvL (prodK L) X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hm : Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hm,map_smul,map_smul,he]

omit [(t : S) → Fintype (A t)] [(t : S) → DecidableEq (A t)] [(t : S) → DecidableEq (B t)] [(t : S) → Fintype (E t)] [(t : S) → DecidableEq (E t)] [DecidableEq ((t : S) → A t)] [DecidableEq ((t : S) → B t)] [DecidableEq ((t : S) → E t)] in
theorem prod_rotate (U : ∀ t, Matrix (B t) (B t) ℂ) (K : ∀ t,E t → Matrix (B t) (A t) ℂ) :
    rotate (tensor U) (prodK K)=prodK (fun t => rotate (U t) (K t)) := by
  funext i
  rw [rotate,prodK,prodK,tensor_conj,tensor_mul]
  rfl

theorem unitary_tensor {U : ∀ t, Matrix (B t) (B t) ℂ}
    (hu : ∀ t,(U t)ᴴ*U t=1) (hu' : ∀ t,U t*(U t)ᴴ=1) :
    (tensor U)ᴴ*tensor U=1 ∧ tensor U*(tensor U)ᴴ=1 := by
  constructor
  · rw [tensor_conj,tensor_mul]
    simp_rw [hu,tensor_one]
  · rw [tensor_conj,tensor_mul]
    simp_rw [hu',tensor_one]

omit [(t : S) → DecidableEq (E t)] [(t : S) → DecidableEq (F t)] in
theorem prod_aligned {K : ∀ t,E t → Matrix (B t) (A t) ℂ}
    {L : ∀ t,F t → Matrix (B t) (A t) ℂ} {U : ∀ t, Matrix (B t) (B t) ℂ}
    (hu : ∀ t,(U t)ᴴ*U t=1) (hu' : ∀ t,U t*(U t)ᴴ=1)
    (he : ∀ t, recv (rotate (U t) (K t))=recv (L t))
    {ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ} (hp : ρ.PosSemidef) :
    coherent (prodK K) ρ=coherent (prodK L) ρ := by
  obtain ⟨h,h'⟩ := unitary_tensor hu hu'
  apply aligned h h' _ hp
  rw [prod_rotate]
  exact prod_recv_eq he

end Many

end UnitaryCapacity.Transport

