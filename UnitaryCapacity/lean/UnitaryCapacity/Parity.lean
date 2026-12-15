module

public import UnitaryCapacity.UniformGap
public import UnitaryCapacity.Additivity
public import UnitaryCapacity.Nondegradable

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A sequence far from the unique optimizer. A single high weight
parity check may have exponentially small total loss. The estimate
uses the relative entropy at the receiver and holds before any
optimality assertion about the uniform state. -/
namespace UnitaryCapacity.Parity
open Channel Spectral Stationary Operators Optimization TraceNorm
open Additivity Pauli PauliData PauliChannel PauliReference Physical
open scoped ComplexOrder

abbrev Reg (n : ℕ) := Fin n → Qubit

def word (i : Label) (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  tensor (A := fun _ : Fin n => Qubit) (B := fun _ => Qubit) (fun _ => P i)

theorem properties {i : Label} {n : ℕ} (hi : i ≠ 0) (hn : 0 < n) :
    (word i n).IsHermitian ∧ (word i n).trace=0 ∧ word i n*word i n=1 := by
  have ht := orthogonal i 0
  rw [PauliChannel.theta,Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul,
    ite_eq_right hi] at ht
  have ht' : (P i).trace=0 := (mul_eq_zero.mp ht).resolve_left (by norm_num)
  refine ⟨tensor_self (fun _ => hermitian i),?_,?_⟩
  · rw [word,tensor_trace]
    simp only [ht',Finset.prod_const,Finset.card_univ,Fintype.card_fin,zero_pow hn.ne']
  rw [word,tensor_mul]
  simp only [Bloch.involution,tensor_one]

theorem reference (n : ℕ) :
    tensor (A := fun _ : Fin n => Qubit) (B := fun _ => Qubit)
      (fun _ => R 0)=Optimization.uniform (Reg n) := by
  simp_rw [PauliChannel.theta,tensor_smul,tensor_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,inv_pow]
  simp [Optimization.uniform,Reg,Qubit]

theorem identity {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) :
    recv (L p) (1 : One)=1 := by
  rw [← same_output,formula hp]
  simp only [Matrix.mul_one,Bloch.involution,← Finset.sum_smul,← Complex.ofReal_sum,
    hm,Complex.ofReal_one,one_smul]

theorem axis_image {p : Weights} (hp : ∀ i,0 ≤ p i) (i : Label) :
    recv (L p) (P i)=(eta p i:ℂ) • P i := by
  have he : P i=(2:ℂ) • R i := by rw [R,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]
  rw [← same_output,he]
  change recvL (K p) ((2:ℂ) • R i)=_
  rw [map_smul]
  change (2:ℂ) • recv (K p) (R i)=_
  rw [Nondegradable.eigen hp,smul_comm]

theorem image {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1) (n : ℕ)
    (i : Label) (b : ℂ) :
    recv (power (L p) n) (b • (1+word i n)) =
      b • (1+((eta p i^n:ℝ):ℂ) • word i n) := by
  have h₁ : recv (power (L p) n) 1=1 := by
    have h := recv_tensor (A := fun _ : Fin n => Qubit)
      (B := fun _ => Qubit) (E := fun _ => Support p) (fun _ => L p) (fun _ => 1)
    simp only [tensor_one,identity hp hm] at h
    exact h
  have h₂ : recv (power (L p) n) (word i n)=((eta p i^n:ℝ):ℂ) • word i n := by
    rw [word,Additivity.power,recv_tensor]
    simp only [axis_image hp,tensor_smul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Complex.ofReal_pow]
  change recvL (power (L p) n) (b • (1+word i n))=_
  rw [map_smul,map_add]
  change b • (recv (power (L p) n) 1+recv (power (L p) n) (word i n))=_
  rw [h₁,h₂]

theorem comparison {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    {n : ℕ} {ρ : Matrix (Reg n) (Reg n) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    n*hashing p-coherent (power (K p) n) ρ ≤
      rel (recv (power (L p) n) ρ) (Optimization.uniform (Reg n)) := by
  let M := Optimization.uniform (Reg n)
  have htL := reduced_tp hp hm
  have ht' : ∑ e,(power (L p) n e)ᴴ*power (L p) n e=1 :=
    prodK_tp (A := fun _ : Fin n => Qubit) (B := fun _ => Qubit)
      (E := fun _ => Support p) (K := fun _ => L p) (fun _ => htL)
  have he : (env (L p) (R 0)).PosDef := by
    rw [spectrum hp]
    exact Resolution.faithful (r_pos p)
  have hr : (recv (L p) (R 0)).PosDef := by
    rw [fixed_ref hp hm]
    exact faithful
  have hT := Products.product_tangent (A := fun _ : Fin n => Qubit)
    (B := fun _ => Qubit) (E := fun _ => Support p) (K := fun _ => L p) (θ := fun _ => R 0)
    (fun _ => htL) (fun _ => hr) (fun _ => he) (fun _ => PauliReference.stationary hp hm) ρ
  rw [ht,one_mul,reference n] at hT
  simp only [PauliReference.value hp hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hT
  have hu : (tangent (power (L p) n) M ρ).re=n*hashing p := by
    exact (congrArg Complex.re hT).trans (Complex.ofReal_re _)
  have hb : recv (power (L p) n) M=M := by
    unfold M
    rw [← reference n,Additivity.power,recv_tensor]
    simp only [fixed_ref hp hm]
  have hd : (env (power (L p) n) M).PosDef := by
    unfold M
    rw [← reference n,Additivity.power,env_tensor]
    simp only [spectrum hp]
    rw [← spec_tensor]
    exact Resolution.faithful (fun _ => Finset.prod_pos fun _ _ => r_pos p _)
  have hx := Quadratic.rel_nonneg (env_pos (power (L p) n) hρ) hd
    ((env_trace ht' _).trans ht) ((env_trace ht' _).trans uniform_mem.2)
  have hf : recv (power (K p) n)=recv (power (L p) n) :=
    Transport.prod_recv_eq (A := fun _ : Fin n => Qubit) (B := fun _ => Qubit)
      (E := fun _ => Label) (F := fun _ => Support p) (K := fun _ => K p)
      (L := fun _ => L p) (fun _ => same_output p)
  rw [Transport.coherent_eq_recv hf hρ,coherent_eq _ M,hu,hb]
  change _ ≤ rel _ M
  linarith

theorem competitor {p : Weights} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    {i : Label} (hi : i ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ ρ : Matrix (Reg n) (Reg n) ℂ,ρ.PosSemidef ∧ ρ.trace=1 ∧
      traceNorm (ρ-Optimization.uniform (Reg n))=1 ∧
      n*hashing p-coherent (power (K p) n) ρ ≤ (eta p i^n)^2 := by
  obtain ⟨hg,hz,hg'⟩ := properties hi hn
  obtain ⟨hρ,ht,hn'⟩ := UniformGap.parity hg hz hg'
  refine ⟨_,hρ,ht,hn',(comparison hp hm hρ ht).trans ?_⟩
  have hL : ∑ e,(power (L p) n e)ᴴ*power (L p) n e=1 :=
    prodK_tp (A := fun _ : Fin n => Qubit) (B := fun _ => Qubit)
      (E := fun _ => Support p) (K := fun _ => L p) (fun _ => reduced_tp hp hm)
  exact UniformGap.bound hg hz hg' (eta p i^n) (recv_pos _ hρ)
    ((recv_trace hL _).trans ht) (image hp hm n i _)

end UnitaryCapacity.Parity

