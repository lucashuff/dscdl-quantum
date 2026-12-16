module

public import GaussianActivation.Observable

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Receiver
open Matrix Fixed WaveSpace Schmidt
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {F J L : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [Fintype J] {p : J → Point} (U : Frame (probes p))
  {f : L → L → Phase → ℂ} (v : L → Phase → F)

def columnImage (i : L) (k : U.Idx) (a : Point) :=
  combine (fun b => conj (U.Y b k)) (fun b => projected v i a (p b))

def component (i : L) (k : U.Idx) :=
  combine (fun a => U.Y a k) (fun a => columnImage U v i k (p a))

def kept (i : L) := ∑ k, component U v i k
def lost (i : L) := v i 0 - kept U v i

variable [CompleteSpace F] {v} (h : IsGram f v) (hf : Input f)
include h hf

lemma columns (i j : L) (k l : U.Idx) (a c : Point) :
    ⟪columnImage U v i k a,columnImage U v j l c⟫_ℂ =
      (coherent a c:ℂ) * entry U (f i j) k l := by
  simp only [columnImage,combine_ip,h.project hf,Complex.conj_conj,
    entry,unit_exact _ _ (hf.cont i j) (hf.bounded i j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma component_mixed (i j : L) (k : U.Idx) :
    ⟪v i 0,component U v j k⟫_ℂ = entry U (f i j) k k := by
  simp only [component,columnImage,combine,inner_sum,inner_smul_right,
    h.mixed hf,entry,unit_exact _ _ (hf.cont i j) (hf.bounded i j),Finset.mul_sum]

lemma components (i j : L) (k l : U.Idx) :
    ⟪component U v i k,component U v j l⟫_ℂ =
      (1 : Mat U.Idx) k l * entry U (f i j) k l := by
  rw [component,component,combine_ip,← basisReal_on U k l,basisReal,basisReal,combine_ip]
  simp only [columns U h hf,realKet_gram,Finset.sum_mul,mul_assoc]

lemma kept_ip (i j : L) :
    ⟪kept U v i,kept U v j⟫_ℂ = ∑ k, entry U (f i j) k k := by
  simp only [kept,sum_inner,inner_sum,components U h hf,Matrix.one_apply,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma mixed (i j : L) : ⟪v i 0,kept U v j⟫_ℂ = ⟪kept U v i,kept U v j⟫_ℂ := by
  rw [kept_ip U h hf]
  simp only [kept,inner_sum,component_mixed U h hf]

lemma lost_ip (i j : L) :
    ⟪lost U v i,lost U v j⟫_ℂ = f i j 0 - ∑ k, entry U (f i j) k k := by
  have he := congrArg conj (mixed U h hf j i)
  simp only [inner_conj_symm] at he
  rw [lost,lost,inner_sub_left,inner_sub_right,inner_sub_right,he,sub_self,sub_zero,
    mixed U h hf,kept_ip U h hf,h i j,cocycle_self,one_mul,sub_self]

end GaussianActivation.Boson.Receiver

namespace GaussianActivation.Boson.Receiver
open Matrix Fixed WaveSpace
open scoped InnerProductSpace ComplexOrder

variable {J L I : Type} [Fintype J] [Fintype I] {p : J → Point} (U : Frame (probes p))

theorem Input.psd {f : L → L → Phase → ℂ} (hf : Input f)
    (a : I → L) (k : I → Option U.Idx) :
    (Matrix.of fun i j => readout U (f (a i) (a j)) (k i) (k j)).PosSemidef := by
  obtain ⟨F,_,_,_,v,h⟩ := hf.gram
  let good (i : I) (b : Option U.Idx) : F :=
    match b with
    | some l => columnImage U v (a i) l 0
    | none => 0
  let bad (i : I) (b : Option U.Idx) : F :=
    match b with
    | some _ => 0
    | none => lost U v (a i)
  convert (branch_pos (fun i => good i (k i))).add (branch_pos (fun i => bad i (k i))) using 1
  ext i j
  change flagged U (f (a i) (a j)) (k i) (k j) =
    ⟪good i (k i),good j (k j)⟫_ℂ + ⟪bad i (k i), bad j (k j)⟫_ℂ
  cases k i <;> cases k j <;> simp [flagged,good,bad,columns U h hf,lost_ip U h hf]

end GaussianActivation.Boson.Receiver
end
