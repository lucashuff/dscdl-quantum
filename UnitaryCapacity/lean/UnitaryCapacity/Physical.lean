module

public import UnitaryCapacity.Phases
public import UnitaryCapacity.Corners

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Exact comparison of the physical squares to the eight corner
forms on the entire permitted probability box. All zero weights are
included in the sums, without any division by them. -/
namespace UnitaryCapacity.Physical
open PauliData Pauli UnitaryCapacity.Path Walsh Bloch Phases Corners
open scoped ComplexOrder

def eta (p : Vec) (i : Label) : ℝ := ∑ j,p j*(Bloch.commute j i:ℝ)
def tilt (p : Vec) (i : Label) : ℝ := z/eta p i

theorem ranges {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) (i : Label) :
    1-4*pMax ≤ eta p i ∧ eta p i ≤ 1 := by
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  have h1' := hp 1
  have h2' := hp 2
  have h3' := hp 3
  have h : 0 < pMax := by norm_num [pMax]
  fin_cases i <;> norm_num [eta,Bloch.commute,Fin.sum_univ_succ] at hm ⊢ <;>
    constructor <;> linarith

theorem eta_pos {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) (i : Label) : 0 < eta p i :=
  lt_of_lt_of_le (by norm_num [pMax]) (ranges hp hm hb i).1

theorem tilt_box {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) (i : Label) :
    tilt p i ∈ Set.Icc z upper := by
  have h := ranges hp hm hb i
  have hz : 0 < z := by norm_num [z]
  rw [tilt]
  refine ⟨(le_div_iff₀ (eta_pos hp hm hb i)).mpr (mul_le_of_le_one_right hz.le h.2),?_⟩
  exact div_le_div_of_nonneg_left hz.le (by norm_num [pMax]) h.1

theorem tilt_zero {p : Vec} (hm : ∑ i,p i=1) : tilt p 0=z := by
  simp [tilt,eta,Bloch.commute,hm]

theorem tight {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) (i : Label) :
    eta p i*gate (tilt p) i=centre i := by
  by_cases h : i=0
  · subst i; simp [eta,Bloch.commute,hm,gate,centre]
  rw [gate,centre,ite_eq_right h,ite_eq_right h,tilt,mul_div_cancel₀ _ (eta_pos hp hm hb i).ne']

theorem mean {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) (x : Vec) :
    ∑ j,p j * diagonalEntry (tilt p) x j=centre ⬝ᵥ x := by
  simp only [diagonalEntry,Finset.mul_sum,dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tight hp hm hb i,eta,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem variance {p a : Vec} (hm : ∑ i,p i=1) {v : ℝ} (he : ∑ i,p i*a i=v) (t : ℝ) :
    ∑ i,p i*(a i)^2 ≤ v^2 + ∑ i,p i*(a i-t)^2 := by
  have h : ∑ i,p i*(a i-t)^2=(∑ i,p i*(a i)^2)-2*t*v+t^2 := by
    simp_rw [show ∀ i,p i*(a i-t)^2=p i*(a i)^2-2*t*(p i*a i)+p i*t^2 from fun i => by ring]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
      hm,he,one_mul]
  linarith [sq_nonneg (v-t)]

theorem jump (t x : Vec) (j : Label) (hj : j ≠ 0) :
    diagonalEntry t x j - diagonalEntry t x 0= -2*(off t j ⬝ᵥ x) := by
  simp only [diagonalEntry,dotProduct,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i=0 ∨ i=j
  · rcases h with rfl|rfl <;> simp [Bloch.commute,gate,off]
  have h0 : i ≠ 0 := fun he => h (.inl he)
  have he : i ≠ j := fun he => h (.inr he)
  simp [Bloch.commute,gate,off,h0,he,he.symm,hj]
  ring

theorem four (f : Label → ℝ) : (∑ i,f i) = f 0+f 1+f 2+f 3 := by
  simp [Fin.sum_univ_succ,add_assoc]

def quad (B : Square) (x : Vec) : ℝ := x ⬝ᵥ (B *ᵥ x)

theorem quad_add (A B : Square) (x : Vec) : quad (A+B) x=quad A x+quad B x := by
  rw [quad,quad,quad,Matrix.add_mulVec,dotProduct_add]

theorem quad_scale (s : ℝ) (A : Square) (x : Vec) : quad (s • A) x=s*quad A x := by
  simp only [quad,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem outer (w x : Vec) : quad (qform w) x=(w ⬝ᵥ x)^2 := by
  simp only [quad,qform,dotProduct,Matrix.mulVec,Matrix.of_apply,sq,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem basis (i : Label) (x : Vec) : Corners.unit i ⬝ᵥ x=x i := by
  simp [Corners.unit,point,dotProduct,ite_mul]

theorem single_quad (t x : Vec) (i : Label) :
    quad (singleBlock t i) x=2*R*(x i+t i*x 0)^2+2*pMax*(x i-t i*x 0)^2 := by
  simp only [singleBlock,quad_add,quad_scale,outer,add_dotProduct,sub_dotProduct,
    smul_dotProduct,basis,smul_eq_mul]

theorem pair_quad (t x : Vec) (i j : Label) :
    quad (pairBlock t i j) x=
      2*R*(t j*x i-t i*x j)^2+2*pMax*(t j*x i+t i*x j)^2 := by
  simp only [pairBlock,quad_add,quad_scale,outer,add_dotProduct,sub_dotProduct,
    smul_dotProduct,basis,smul_eq_mul]

theorem diagonal {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) (x : Vec) :
    ∑ j,p j*(diagonalEntry (tilt p) x j)^2 ≤ quad (constantBlock (tilt p)) x := by
  let a := diagonalEntry (tilt p) x
  have h (j : Label) (hj : j ≠ 0) :
      p j*(a j-a 0)^2 ≤ pMax*4*(off (tilt p) j ⬝ᵥ x)^2 := by
    rw [show a j-a 0=_ from jump (tilt p) x j hj,mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (hb j hj) (by positivity)) (le_of_eq (by ring))
  refine (variance hm (mean hp hm hb x) (a 0)).trans ?_
  simp only [constantBlock,quad_add,quad_scale,outer]
  change _ + (∑ j,p j*(a j-a 0)^2) ≤ _
  rw [four,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  linarith only [h 1 (by decide),h 2 (by decide),h 3 (by decide)]

theorem half_bound {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) {i : Label} (hi : i ≠ 0) :
    Real.sqrt (p 0)*Real.sqrt (p i) ≤ R := by
  have h0 : p 0 ≤ 1 := (Finset.single_le_sum (f := p) (fun a _ => hp a) (mem_univ 0)).trans_eq hm
  apply le_of_sq_le_sq _ (by norm_num [R])
  rw [mul_pow,Real.sq_sqrt (hp _),Real.sq_sqrt (hp _)]
  exact (mul_le_of_le_one_left (hp _) h0).trans ((hb i hi).trans (by norm_num [R,pMax]))

theorem double_bound {p : Vec} (hp : ∀ i,0 ≤ p i)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) {i j : Label} (hi : i ≠ 0) (hj : j ≠ 0) :
    Real.sqrt (p i)*Real.sqrt (p j) ≤ pMax := by
  apply le_of_sq_le_sq _ (by norm_num [pMax])
  rw [mul_pow,Real.sq_sqrt (hp _),Real.sq_sqrt (hp _),sq]
  exact mul_le_mul (hb i hi) (hb j hj) (hp _) (by norm_num [pMax])

def piece (p : Vec) (x : Mask → Vec) (j k : Label) :=
  Real.sqrt (p j)*Real.sqrt (p k)*Complex.normSq (mix (tilt p) x j k)

theorem symmetric (p : Vec) (x : Mask → Vec) (j k : Label) :
    piece p x k j=piece p x j k := by
  unfold piece
  rw [mix_sym (tilt p) x j k,Complex.star_def,Complex.normSq_conj,mul_comm (Real.sqrt (p k))]

theorem split (p : Vec) (x : Mask → Vec) :
    let w := piece p x
    ∑ j,∑ k,w j k=(∑ i,w i i)+2*(w 0 1+w 0 2+w 0 3+w 1 2+w 1 3+w 2 3) := by
  intro w
  simp only [four]
  rw [show w 1 0=w 0 1 from symmetric _ _ _ _,show w 2 0=w 0 2 from symmetric _ _ _ _,
    show w 3 0=w 0 3 from symmetric _ _ _ _,show w 2 1=w 1 2 from symmetric _ _ _ _,
    show w 3 1=w 1 3 from symmetric _ _ _ _,show w 3 2=w 2 3 from symmetric _ _ _ _]
  ring

theorem eight (f : Mask → ℝ) :
    (∑ d,f d) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem decompose (t : Vec) (x : Mask → Vec) :
    (∑ d,quad (B t d) (x d)) =
      quad (constantBlock t) (x 0)+quad (singleBlock t 1) (x 1)+
      quad (singleBlock t 2) (x 2)+quad (pairBlock t 1 2) (x 3)+
      quad (singleBlock t 3) (x 4)+quad (pairBlock t 1 3) (x 5)+
      quad (pairBlock t 2 3) (x 6) := by
  rw [eight,show B t 7=0 from rfl,show quad 0 (x 7)=0 by simp [quad],add_zero]
  rfl

set_option maxHeartbeats 1300000 in
theorem blocks {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) (x : Mask → Vec) :
    (∑ j,∑ k,piece p x j k) ≤ (∑ d,quad (B (tilt p) d) (x d)) := by
  have hdiag : ∑ i,piece p x i i ≤ quad (constantBlock (tilt p)) (x 0) := by
    simp only [piece,Real.mul_self_sqrt (hp _),Phases.normal]
    exact diagonal hp hm hb _
  have h (i : Label) (hi : i ≠ 0) :
      piece p x 0 i ≤ R*Complex.normSq (mix (tilt p) x 0 i) :=
    mul_le_mul_of_nonneg_right (half_bound hp hm hb hi) (Complex.normSq_nonneg _)
  have g (i j : Label) (hi : i ≠ 0) (hj : j ≠ 0) :
      piece p x i j ≤ pMax*Complex.normSq (mix (tilt p) x i j) :=
    mul_le_mul_of_nonneg_right (double_bound hp hb hi hj) (Complex.normSq_nonneg _)
  have hh := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (h 1 (by decide)) (h 2 (by decide))) (h 3 (by decide)))
    (g 1 2 (by decide) (by decide))) (g 1 3 (by decide) (by decide)))
    (g 2 3 (by decide) (by decide))
  rw [split,decompose]
  refine (add_le_add hdiag (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [square_01,square_02,square_03,square_12,square_13,square_23]
  simp only [single_quad,pair_quad]
  exact le_of_eq (by ring)

theorem bound {p : Vec} (hp : ∀ i,0 ≤ p i) (hm : ∑ i,p i=1)
    (hb : ∀ i,i ≠ 0 → p i ≤ pMax) (x : Mask → Vec) :
    (∑ j,∑ k,piece p x j k) ≤ ∑ d,quad (Matrix.of (G 0 (edge 0) d)) (x d) := by
  refine (blocks hp hm hb x).trans (Finset.sum_le_sum fun d _ => ?_)
  have h := (Matrix.le_iff.mp
    (box _ (tilt_zero hm) (tilt_box hp hm hb) d)).dotProduct_mulVec_nonneg (x d)
  simpa only [quad,star_trivial,Matrix.sub_mulVec,dotProduct_sub,sub_nonneg] using h

end UnitaryCapacity.Physical

