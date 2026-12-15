module

public import UnitaryCapacity.Binary

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! ## The local Gram bound -/

namespace UnitaryCapacity.Packing
open Binary
variable {I : Type*} [Fintype I]

def price : Bool × Bool → ℝ
  | (false, false) => 1
  | (false, true) => d
  | (true, false) => a - b^2/d
  | (true, true) => e

def feat (x y : Bool) : Bool × Bool → ℝ
  | (false, false) => 1+z*sign x*sign y
  | (false, true) => sign y+(b/d)*sign x
  | (true, false) => sign x
  | (true, true) => sign x*sign y

theorem local_identity (x y X Y : Bool) :
    ∑ s, price s*feat x y s*feat X Y s = 4*law v x y X Y := by
  rw [law_start, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, price, feat, w]
  have hd : 0 < d := by norm_num [d]
  field_simp
  ring

theorem price_pos (s : Bool × Bool) : 0 < price s := by
  obtain ⟨x,y⟩ := s
  cases x <;> cases y <;> norm_num [price,a,b,d,e]

def wt (l : I → Bool × Bool) := ∏ t, price (l t)
def feature (l : I → Bool × Bool) (x y : I → Bool) :=
  ∏ t, feat (x t) (y t) (l t)

theorem expand [DecidableEq I] (x y X Y : I → Bool) :
    ∑ l, wt l*feature l x y*feature l X Y =
    (2^Fintype.card I : ℝ)^2 * ∏ t, law v (x t) (y t) (X t) (Y t) := by
  have h := Fintype.prod_sum (κ := fun _ : I => Bool × Bool)
    (fun t s => price s*feat (x t) (y t) s*feat (X t) (Y t) s)
  simp_rw [local_identity, Finset.prod_mul_distrib] at h
  unfold wt feature
  rw [← h, Finset.prod_const, card_univ, ← pow_mul, mul_comm (Fintype.card I), pow_mul]
  norm_num

/-- A common bound for the two singleton variables, with one higher
receiver coefficient per other coordinate. -/
theorem eliminate (X : ℝ) (r : I → ℝ) :
    d*e/(e+Fintype.card I*z^2)*X^2 ≤
      d*(X+z*∑ i, r i)^2 + ∑ i, d*e*(r i)^2 := by
  let n := (Fintype.card I:ℝ)
  let D := e+n*z^2
  have he : 0 < e := by norm_num [e]
  have hd : 0 < d := by norm_num [d]
  have hD : 0 < D := by unfold D n; positivity
  let p := z*X/D
  have hid : p*D=z*X := div_mul_cancel₀ _ hD.ne'
  have hsq := Finset.sum_nonneg (s := univ) fun i _ => sq_nonneg (r i+p)
  have hh : 0 ≤ (∑ i, (r i)^2)+2*p*(∑ i, r i)+n*p^2 := by
    simp_rw [show ∀ i, (r i+p)^2=(r i)^2+2*p*r i+p^2 from by intro i; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ, nsmul_eq_mul] at hsq
    exact hsq
  rw [← Finset.mul_sum]
  change d*e/D*X^2 ≤ _
  apply sub_nonneg.mp
  have hid' : p*(e+n*z^2)=z*X := hid
  have h2 : d*e/D*X^2 = d*(X^2 - n*z*X*p) := by
    rw [div_mul_eq_mul_div, div_eq_iff hD.ne']
    change d*e*X^2 = d*(X^2-n*z*X*p)*(e+n*z^2)
    linear_combination d*n*z*X * hid'
  rw [h2]
  have H := mul_nonneg (mul_pos hd he).le hh
  have T := mul_nonneg hd.le (sq_nonneg (z*((∑ i, r i)+n*p)))
  linear_combination H + T + d*(2*(∑ i, r i)+n*p)*hid'

theorem singleton_lower (x y : ℝ) (n : ℝ) (hn : 0 ≤ n) :
    (x^2+y^2)/(125*(n+1)) ≤
    d*e/(e+n*z^2)*(x+b/d*y)^2 + (a-b^2/d)*y^2 := by
  have he : 0 < e := by norm_num [e]
  have hd : 0 < d := by norm_num [d]
  have hz : 0 < z := by norm_num [z]
  have hprice : 0 < a-b^2/d := price_pos (true,false)
  have h1 : e+n*z^2 ≤ (n+1)*z^2 := by linarith [show e < z^2 by norm_num [e,z]]
  have h2 : 0 < n+1 := by positivity
  have h3 : 0 < d*e/z^2 := by positivity
  have hh : (x^2+y^2)/125 ≤ d*e/z^2*(x+b/d*y)^2+(a-b^2/d)*y^2 := by
    have hx : 0 ≤ d*e/z^2/2 - 1/125 := by norm_num [d,e,z]
    have hy : 0 ≤ (a-b^2/d)-d*e/z^2*(b/d)^2-1/125 := by norm_num [a,b,d,e,z]
    linear_combination (x^2)*hx + (y^2)*hy + (d*e/z^2/2)*sq_nonneg (x+2*(b/d)*y)
  rw [← div_div, div_le_iff₀ h2]
  apply hh.trans
  rw [add_mul, mul_right_comm (_ / _) _ (n+1)]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination (d*e)*h1
  · exact le_mul_of_one_le_right (by positivity) (by linarith)

section Mark
variable [DecidableEq I]

def mark₀ (s : Option I) (t : I) := (false, decide (s = some t))
def mark₁ (i : I) (b : Bool) (s : Option {r : I // r ≠ i}) (t : I) :=
  if t = i then (true,b) else mark₀ (s.map Subtype.val) t

abbrev Picks (I : Type*) := (Option I) ⊕ ((i : I) × Bool × Option {r : I // r ≠ i})

def pick : Picks I → I → Bool × Bool
  | .inl s => mark₀ s
  | .inr ⟨i,b,s⟩ => mark₁ i b s

omit [Fintype I] in
theorem mark₀_inj : Function.Injective (mark₀ (I := I)) := by
  rintro (_|i) (_|j) h
  · rfl
  · simpa [mark₀] using congrFun h j
  · simpa [mark₀] using congrFun h i
  · have : i=j := by simpa [mark₀] using congrFun h j
    rw [this]

omit [Fintype I] in
theorem pick_inj : Function.Injective (pick (I := I)) := by
  rintro (s|⟨i,b,s⟩) (t|⟨j,c,t⟩) h
  · exact congrArg Sum.inl (mark₀_inj h)
  · simpa [pick,mark₀,mark₁] using congrFun h j
  · simpa [pick,mark₀,mark₁] using congrFun h i
  · have ij : i=j := by
      by_contra ne
      simpa [pick,mark₁,mark₀,ne] using congrFun h i
    subst j
    have bc : b=c := by simpa [pick,mark₁] using congrFun h i
    subst c
    have eq : s=t := by
      cases s with
      | none =>
        cases t with
        | none => rfl
        | some k => simpa [pick,mark₀,mark₁,k.property] using congrFun h k.val
      | some k =>
        cases t with
        | none => simpa [pick,mark₀,mark₁,k.property] using congrFun h k.val
        | some l =>
          have kl : k.val = l.val := by
            simpa [pick,mark₀,mark₁,l.property] using congrFun h l.val
          rw [Subtype.ext kl]
    rw [eq]

theorem wt₀ (s : Option I) :
    wt (mark₀ s) = s.elim (1:ℝ) (fun _ => d) := by
  cases s with
  | none => simp [wt,mark₀,price]
  | some i =>
    unfold wt
    rw [Finset.prod_eq_single i]
    · simp [mark₀,price]
    · intro j _ hj
      simp [mark₀,Ne.symm hj,price]
    · simp

theorem wt₁ (i : I) (b : Bool) (s : Option {r : I // r ≠ i}) :
    wt (mark₁ i b s) = price (true,b)*s.elim (1:ℝ) (fun _ => d) := by
  unfold wt
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [mark₁, ite_true]
  congr 1
  have h : (∏ r ∈ univ.erase i,
      price (if r = i then (true,b) else mark₀ (s.map Subtype.val) r)) =
      ∏ r ∈ univ.erase i, price (mark₀ (s.map Subtype.val) r) := by
    exact Finset.prod_congr rfl fun r hr => by simp only [(mem_erase.mp hr).1, ite_false]
  rw [h]
  have H := wt₀ (s.map Subtype.val)
  unfold wt at H
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)] at H
  cases s with
  | none => simp [mark₀,price]
  | some j => simpa [mark₀,price,j.property] using H

theorem picked_cost (g : (I → Bool × Bool) → ℝ) :
    (∑ s : Picks I, wt (pick s)*g (pick s)^2) ≤ ∑ s, wt s*g s^2 := by
  rw [← Finset.sum_image (f := fun s => wt s*g s^2) (pick_inj.injOn)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun i _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => (price_pos _).le) (sq_nonneg _)
end Mark

/- The finite comparison with the symmetric-difference Schur blocks written
as a sum of squares. The argument does not assume that any of the
coefficient arrays factor. -/
section Coefficients
variable [DecidableEq I]

def budget (C : Option I → Option I → ℝ) :=
  ∑ i : I, (e*(C (some i) (some i))^2 +
    ((d*e/(e + (Fintype.card {j : I // j ≠ i} : ℝ)*z^2)) *
      (C none (some i)+b/d*C (some i) none)^2 + (a-b^2/d)*(C (some i) none)^2) +
    ∑ j : {j : I // j ≠ i}, (a*d-b^2)*(C (some i) (some j.val))^2)

def mass (C : Option I → Option I → ℝ) :=
  ∑ i : I, ((C (some i) (some i))^2 +
    ((C none (some i))^2 + (C (some i) none)^2) +
    ∑ j : {j : I // j ≠ i}, (C (some i) (some j.val))^2)

theorem budget_lower (C : Option I → Option I → ℝ) :
    mass C / (125*Fintype.card I) ≤ budget C := by
  unfold mass budget
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : (Fintype.card {j : I // j ≠ i} : ℝ) + 1 = Fintype.card I := by
    exact_mod_cast (show Fintype.card {j : I // j ≠ i} + 1 = Fintype.card I by
      simpa using Fintype.card_congr (Equiv.optionSubtypeNe i))
  have hm : (1:ℝ) ≤ Fintype.card I := by
    rw [← hn]
    exact le_add_of_nonneg_left (by positivity)
  have l (x w : ℝ) (hw : 1/125 ≤ w) :
      x^2/(125*Fintype.card I) ≤ w*x^2 := by
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact le_trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)) hw
  rw [add_div, add_div, Finset.sum_div]
  refine add_le_add (add_le_add (l _ _ (by norm_num [e])) ?_) (Finset.sum_le_sum fun j _ =>
    l _ _ (by norm_num [a,b,d]))
  have h := singleton_lower (C none (some i)) (C (some i) none)
      (Fintype.card {j : I // j ≠ i}) (by positivity)
  rw [hn] at h
  exact h

def recover (g : (I → Bool × Bool) → ℝ) : Option I → Option I → ℝ
  | none, none => g (mark₀ none) - z*∑ i, g (mark₁ i true none)
  | none, some i => g (mark₀ (some i)) - b/d*g (mark₁ i false none) -
      z*∑ j : {j : I // j ≠ i}, g (mark₁ j.val true (some ⟨i,Ne.symm j.property⟩))
  | some i, none => g (mark₁ i false none)
  | some i, some j => if h : j = i then g (mark₁ i true none)
    else g (mark₁ i false (some ⟨j,h⟩))

def first (C : Option I → Option I → ℝ) := C none none + z*∑ i, C (some i) (some i)

theorem first_recover (g : (I → Bool × Bool) → ℝ) :
    first (recover g) = g (mark₀ none) := by simp [first,recover]

/-- Transpose the ordered off-diagonal pairs. -/
theorem sum_other (f : (i : I) → {j : I // j ≠ i} → ℝ) :
    (∑ i, ∑ j, f i j) =
    ∑ j, ∑ i : {i : I // i ≠ j}, f i.val ⟨j,Ne.symm i.property⟩ := by
  let p : ((i : I) × {j : I // j ≠ i}) → ((i : I) × {j : I // j ≠ i}) :=
    fun x => ⟨x.2.val,x.1,Ne.symm x.2.property⟩
  have h : Function.Involutive p := fun _ => rfl
  simpa [Fintype.sum_sigma,p] using (Equiv.sum_comp h.toPerm (fun x => f x.1 x.2)).symm

theorem pack (g : (I → Bool × Bool) → ℝ) :
    first (recover g)^2+budget (recover g) ≤ ∑ s, wt s*g s^2 := by
  apply le_trans _ (picked_cost g)
  have h (i : I) : d*e/(e+(Fintype.card {j : I // j ≠ i} : ℝ)*z^2) *
      (recover g none (some i)+b/d*recover g (some i) none)^2 ≤
      d*g (mark₀ (some i))^2 + ∑ j : {j : I // j ≠ i},
        d*e*g (mark₁ j.val true (some ⟨i,Ne.symm j.property⟩))^2 := by
    have h₀ := eliminate (recover g none (some i)+b/d*recover g (some i) none)
      (fun j : {j : I // j ≠ i} => g (mark₁ j.val true (some ⟨i,Ne.symm j.property⟩)))
    have h₁ : recover g none (some i)+b/d*recover g (some i) none +
        z*(∑ j : {j : I // j ≠ i}, g (mark₁ j.val true (some ⟨i,Ne.symm j.property⟩))) =
        g (mark₀ (some i)) := by rw [recover, recover]; ring
    rw [h₁] at h₀
    exact h₀
  rw [first_recover]
  unfold budget
  refine le_trans (b := g (mark₀ none)^2 + ∑ i : I,
      (e*(recover g (some i) (some i))^2 +
      (d*g (mark₀ (some i))^2 + (∑ j : {j : I // j ≠ i},
        d*e*g (mark₁ j.val true (some ⟨i,Ne.symm j.property⟩))^2) +
        (a-b^2/d)*(recover g (some i) none)^2) +
      ∑ j : {j : I // j ≠ i}, (a*d-b^2)*(recover g (some i) (some j.val))^2))
      (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        add_le_add (add_le_add le_rfl (add_le_add (h i) le_rfl)) le_rfl)) ?_
  have hne (i : I) (j : {j : I // j ≠ i}) : j.val ≠ i := j.property
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,
    Fintype.sum_bool,Fintype.sum_option,pick,wt₀,wt₁,price,Option.elim,one_mul,mul_one,
    recover,dite_true,hne,dite_false,Finset.sum_add_distrib]
  have hz := sum_other (fun i j => d*e*g (mark₁ i true (some j))^2)
  rw [← hz]
  have hd : 0 < d := by norm_num [d]
  have hc : (a-b^2/d)*d = a*d-b^2 := by field_simp
  rw [hc]
  exact le_of_eq (by ring_nf)

end Coefficients

section Moments
variable [DecidableEq I]

def ch (i : Option I) (x : I → Bool) : ℝ := i.elim 1 (fun j => sign (x j))

def localMoment (r : Bool) (y : Bool) (s : Bool × Bool) :=
  (∑ x, (if r then sign x else 1) * feat x y s)/2

def moment (i : Option I) (y : I → Bool) (l : I → Bool × Bool) :=
  ∏ t, localMoment (decide (i=some t)) (y t) (l t)

omit [Fintype I] [DecidableEq I] in
theorem local_table (y b' : Bool) :
    localMoment false y (false,b') = (if b' then sign y else 1) ∧
    localMoment true y (false,b') = (if b' then b/d else z*sign y) ∧
    localMoment false y (true,b') = 0 ∧
    localMoment true y (true,b') = (if b' then sign y else 1) := by
  cases b' <;> simp [localMoment,sign,feat] <;> ring

theorem ch_prod (i : Option I) (x : I → Bool) :
    ch i x = ∏ t, (if i=some t then sign (x t) else 1) := by
  cases i <;> simp [ch]

theorem moment_avg (i : Option I) (y : I → Bool) (l : I → Bool × Bool) :
    moment i y l = (∑ x, ch i x * feature l x y)/2^Fintype.card I := by
  unfold moment localMoment
  simp only [decide_eq_true_eq]
  rw [Finset.prod_div_distrib, Finset.prod_const, card_univ]
  congr 1
  rw [Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun t x => (if i=some t then sign x else 1) * feat x (y t) (l t))]
  simp_rw [Finset.prod_mul_distrib,← ch_prod, feature]

theorem moment₀ (y : I → Bool) (s : Option I) :
    moment none y (mark₀ s) = ch s y := by
  unfold moment
  rw [ch_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp [mark₀,(local_table _ _).1]

theorem moment₀_empty (y : I → Bool) (i : I) :
    moment (some i) y (mark₀ none) = z*sign (y i) := by
  unfold moment
  rw [Finset.prod_eq_single i]
  · simpa [mark₀] using (local_table (y i) false).2.1
  · intro t _ ht
    simp [mark₀, Ne.symm ht,(local_table _ _).1]
  · simp

theorem moment₀_single (y : I → Bool) (i j : I) :
    moment (some i) y (mark₀ (some j)) =
    if i=j then b/d else z*sign (y i)*sign (y j) := by
  unfold moment
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  have h : (∏ t ∈ univ.erase i, localMoment (decide (some i=some t)) (y t)
      (mark₀ (some j) t)) =
      ∏ t ∈ univ.erase i, if j=t then sign (y t) else 1 := by
    refine Finset.prod_congr rfl fun t ht => ?_
    simp [mark₀,Ne.symm (mem_erase.mp ht).1,(local_table _ _).1]
  rw [h]
  simp only [mark₀,decide_true, (local_table _ _).2.1]
  by_cases hij : i=j
  · subst j; simp
  · simp [hij,Ne.symm hij]

theorem moment₁ (y : I → Bool) (r : Option I) (i : I) (bits : Bool)
    (s : Option {j : I // j ≠ i}) :
    moment r y (mark₁ i bits s) = if r = some i then
      (if bits then sign (y i) else 1)*ch (s.map Subtype.val) y else 0 := by
  unfold moment
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  by_cases he : r = some i
  · subst r
    have hs : s.map Subtype.val ≠ some i := by
      cases s with
      | none => simp
      | some j => simp [j.property]
    rw [ch_prod, ← Finset.mul_prod_erase
      (f := fun t => if s.map Subtype.val = some t then sign (y t) else (1:ℝ)) _ (mem_univ i)]
    simp only [mark₁,ite_true,decide_true, (local_table _ _).2.2.2,hs,ite_false,one_mul]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    simp [mark₀,(mem_erase.mp ht).1,Ne.symm (mem_erase.mp ht).1,(local_table _ _).1]
  · simp [mark₁,he,(local_table _ _).2.2.1]

theorem recover_moment (i j k' : Option I) (y : I → Bool) :
    recover (moment i y) j k' = if i=j then ch k' y else 0 := by
  cases j with
  | none =>
    cases i with
    | none =>
      cases k' <;> simp [recover,moment₀,moment₁]
    | some i =>
      cases k' with
      | none => simp [recover,moment₀_empty,moment₁,ch]
      | some j =>
        rw [recover,moment₀_single,moment₁]
        by_cases hij : i=j
        · subst j
          have hh (t : {t : I // t ≠ i}) : i ≠ t.val := Ne.symm t.property
          simp [moment₁,hh,ch]
        · have eq : (∑ t : {t : I // t ≠ j}, moment (some i) y
                (mark₁ t.val true (some ⟨j,Ne.symm t.property⟩))) = sign (y i)*sign (y j) := by
            rw [Finset.sum_eq_single (⟨i,hij⟩ : {t : I // t ≠ j})]
            · simp [moment₁,ch]
            · intro k _ hne
              have hne' : i ≠ k.val := fun he => hne (Subtype.ext he.symm)
              simp [moment₁,hne']
            · simp
          rw [eq]
          simp [hij,mul_assoc]
  | some j =>
    cases k' with
    | none => simp [recover,moment₁,ch]
    | some r =>
      rw [recover]
      split
      · subst r; simp [moment₁,ch]
      · simp [moment₁,ch]

end Moments

section GramOrder

variable {J K L' : Type*} [Fintype J] [Fintype K] [Fintype L']

def form (G : Matrix J J ℝ) (w : J → ℝ) := ∑ i, ∑ j, w i*G i j*w j

theorem form_eq (G : Matrix J J ℝ) (w : J → ℝ) :
    form G w = star w ⬝ᵥ (G *ᵥ w) := by
  simp [form,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]

theorem le_of_form {G H : Matrix J J ℝ} (hg : G.IsHermitian) (hh : H.IsHermitian)
    (h : ∀ x : J → ℝ, form G x ≤ form H x) : G ≤ H := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hh.sub hg) fun x => ?_
  rw [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg,← form_eq,← form_eq]
  exact h x

theorem form_le {G H : Matrix J J ℝ} (h : G ≤ H) (x : J → ℝ) :
    form G x ≤ form H x := by
  have hu := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x
  rwa [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg,← form_eq,← form_eq] at hu

def gram (T : Matrix K J ℝ) (G : Matrix K K ℝ) := Tᴴ * G * T
theorem gram_psd (T : Matrix K J ℝ) {G : Matrix K K ℝ} (h : G.PosSemidef) :
    (gram T G).PosSemidef := h.conjTranspose_mul_mul_same T

theorem gram_form (T : Matrix K J ℝ) (G : Matrix K K ℝ) (w : J → ℝ) :
    form (gram T G) w = form G (T *ᵥ w) := by
  rw [form_eq,form_eq,gram,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
  simp

omit [Fintype J] in
theorem gram_entries (T : Matrix K J ℝ) (G : Matrix K K ℝ) (i j : J) :
    gram T G i j = ∑ k, ∑ l, T k i * G k l * T l j := by
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply,star_trivial,
    Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype J] in
theorem gram_diag (T : Matrix K J ℝ) [DecidableEq K] (w : K → ℝ) (i j : J) :
    gram T (diagonal w) i j = ∑ k, w k*T k i*T k j := by
  simp [gram, Matrix.mul_apply,diagonal_apply,mul_comm,mul_left_comm]

theorem gram_cost (T : Matrix K J ℝ) [DecidableEq K] (w : K → ℝ) (c : J → ℝ) :
    form (gram T (diagonal w)) c = ∑ k, w k*(T *ᵥ c) k ^ 2 := by
  rw [gram_form, form_eq]
  simp [dotProduct, Matrix.mulVec_diagonal, pow_two, mul_left_comm]

def rows [DecidableEq I] (i : Option I) (j : Option I) (r : Option I × (I → Bool)) :=
  if r.1=i then ch j r.2 else 0

def push [DecidableEq I] : Matrix (Option I × Option I) (Option I × (I → Bool)) ℝ :=
  Matrix.of fun q r => rows q.1 q.2 r

variable [DecidableEq I]
def moments : Matrix (I → Bool × Bool) (Option I × (I → Bool)) ℝ :=
  Matrix.of fun t r => moment r.1 r.2 t

theorem recover_sum (p : J → ℝ) (f : J → (I → Bool × Bool) → ℝ)
    (i j : Option I) :
    recover (fun s => ∑ t, p t*f t s) i j = ∑ t, p t*recover (f t) i j := by
  cases i <;> cases j
  · simp only [recover, mul_sub,Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_left_comm (p _) z, ← Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_comm
  · simp only [recover, mul_sub,Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum,mul_left_comm (p _) (b/d)]
    · simp_rw [mul_left_comm (p _) z, ← Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_comm
  · rfl
  · simp only [recover]
    split <;> rfl

theorem recover_push (w : Option I × (I → Bool) → ℝ) :
    recover (moments *ᵥ w) = fun i j => (push *ᵥ w) (i,j) := by
  funext i j
  have e : moments *ᵥ w = fun s => ∑ t, w t*moment t.1 t.2 s := by
    ext
    simp [Matrix.mulVec,dotProduct,moments,mul_comm]
  rw [e,recover_sum w (fun t s => moment t.1 t.2 s)]
  simp only [Matrix.mulVec, dotProduct, push, Matrix.of_apply, rows, recover_moment]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

def classicalGram : Matrix (Option I × (I → Bool)) (Option I × (I → Bool)) ℝ :=
  gram moments (diagonal wt)

theorem classical_psd : (classicalGram (I := I)).PosSemidef := by
  exact gram_psd _ (Matrix.PosSemidef.diagonal fun l => Finset.prod_nonneg
    fun _ _ => (price_pos _).le)

theorem compare {G : Matrix (Option I × Option I) (Option I × Option I) ℝ}
    (hG : G.PosSemidef)
    (h : ∀ w, form G w ≤ first (fun i j => w (i,j)) ^ 2 +
      budget (fun i j => w (i,j))) : gram push G ≤ classicalGram := by
  apply le_of_form (gram_psd _ hG).1 classical_psd.1
  intro c
  rw [gram_form, classicalGram, gram_cost]
  have H := pack (moments *ᵥ c)
  rw [recover_push] at H
  exact (h _).trans H

end GramOrder

section Tensor
variable {J K : Type*} [Fintype J] [Fintype K]

def localLaw (x y X Y : I → Bool) := ∏ i, law v (x i) (y i) (X i) (Y i)

theorem classical_entries [DecidableEq I] (i j : Option I × (I → Bool)) :
    classicalGram i j =
      ∑ x, ∑ X, ch i.1 x * localLaw x i.2 X j.2 * ch j.1 X := by
  let N := (2:ℝ)^Fintype.card I
  have hn : 0 < N := by unfold N; positivity
  have H (l : I → Bool × Bool) :
      wt l*moment i.1 i.2 l*moment j.1 j.2 l =
      ∑ x, ∑ X, ch i.1 x * (wt l*feature l x i.2*feature l X j.2) *
        ch j.1 X/N^2 := by
    rw [moment_avg,moment_avg]
    simp only [N, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun X _ => by ring
  rw [classicalGram,gram_diag]
  simp only [moments, Matrix.of_apply]
  simp_rw [H]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_div,← Finset.sum_mul,← Finset.mul_sum, expand]
  change ch i.1 x*(N^2*localLaw x i.2 X j.2)*ch j.1 X/N^2=_
  field_simp

omit [Fintype J] in
/-- Schur products preserve the order on positive kernels, including
kernels indexed by the whole tuple of sites. -/
theorem had_mono {G H R S : Matrix J J ℝ}
    (hg : G.PosSemidef) (hr : R.PosSemidef) (h : G ≤ H) (k : R ≤ S) :
    (Matrix.of fun i j => G i j*R i j) ≤ (Matrix.of fun i j => H i j*S i j) := by
  have hs := (hr.nonneg.trans k).posSemidef
  rw [Matrix.le_iff]
  convert ((Matrix.le_iff.mp h).hadamard hs).add
    (hg.hadamard (Matrix.le_iff.mp k)) using 1
  ext
  simp
  ring

omit [Fintype K] in
theorem prod_mono (s : Finset K) (G H : K → Matrix J J ℝ)
    (hg : ∀ t, (G t).PosSemidef) (h : ∀ t, G t ≤ H t) :
    (Matrix.of fun i j => ∏ t ∈ s, G t i j) ≤ (Matrix.of fun i j => ∏ t ∈ s, H t i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    have hp := psd_prod s (fun t i j => G t i j) (fun t _ => hg t)
    simpa only [Matrix.of_apply,Finset.prod_insert ht] using had_mono (hg t) hp (h t) ih

omit [Fintype J] in
theorem pull_mono {R : Type*} {G H : Matrix R R ℝ} (h : G ≤ H) (f : J → R) :
    G.submatrix f f ≤ H.submatrix f f := by
  rw [Matrix.le_iff]
  exact (Matrix.le_iff.mp h).submatrix f

theorem sum_pairs [DecidableEq K] {X : K → Type*} [∀ k, Fintype (X k)]
    (f : ∀ k, X k → X k → ℝ) :
    (∏ k, ∑ i, ∑ j, f k i j) =
      ∑ i : ∀ k, X k, ∑ j : ∀ k, X k, ∏ k, f k (i k) (j k) := by
  rw [Fintype.prod_sum (κ := X) (fun k i => ∑ j, f k i j)]
  exact Finset.sum_congr rfl fun i _ => Fintype.prod_sum (κ := X) (fun k j => f k (i k) j)

variable [DecidableEq K]
def mix (A : J → K → ℝ) : Matrix (K × K) (J × K) ℝ :=
  Matrix.of fun r i => if r.2 = i.2 then A i.1 r.1 else 0

omit [Fintype J] in
theorem mix_entry (A : J → K → ℝ) (G : Matrix (K × K) (K × K) ℝ) (i j : J × K) :
    gram (mix A) G i j = ∑ x, ∑ X, A i.1 x*G (x,i.2) (X,j.2)*A j.1 X := by
  rw [gram_entries]
  simp [Fintype.sum_prod_type,mix,ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem mix_vec (A : J → K → ℝ) (a : J → ℝ) (h : K → ℝ) (r : K × K) :
    (mix A *ᵥ (fun i => a i.1 * h i.2)) r = (∑ i, a i*A i r.1)*h r.2 := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mix,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Tensor

section Product
variable {S : Type*} [Fintype S] [DecidableEq S] {T : S → Type*}
  [∀ t, Fintype (T t)] [∀ t, DecidableEq (T t)]

abbrev Cube (T : S → Type*) := (t : S) → T t → Bool
abbrev Rows (T : S → Type*) := (t : S) → Option (T t)
abbrev Basis (I : Type*) := Option I × (I → Bool)
abbrev Pair (I : Type*) := Option I × Option I

def flatten (T : S → Type*) : Cube T ≃ (Sigma T → Bool) where
  toFun x i := x i.1 i.2
  invFun y t i := y ⟨t,i⟩
  left_inv _ := rfl
  right_inv _ := rfl

def signLaw (T : S → Type*) [∀ t, Fintype (T t)] :
    Matrix (Cube T × Cube T) (Cube T × Cube T) ℝ :=
  Matrix.of fun i j => ∏ t, localLaw (i.1 t) (i.2 t) (j.1 t) (j.2 t)

def factor (r : Rows T) (x : Cube T) := ∏ t, ch (r t) (x t)

def block (G : ∀ t, Matrix (Basis (T t)) (Basis (T t)) ℝ) :
    Matrix (Rows T × Cube T) (Rows T × Cube T) ℝ :=
  Matrix.of fun i j => ∏ t, G t (i.1 t,i.2 t) (j.1 t,j.2 t)

theorem block_classical :
    block (T := T) (fun _ => classicalGram) = gram (mix factor) (signLaw T) := by
  ext i j
  rw [mix_entry,block, Matrix.of_apply]
  simp_rw [classical_entries]
  rw [sum_pairs (X := fun t => T t → Bool)
    (fun t x X => ch (i.1 t) x*localLaw x (i.2 t) X (j.2 t)*ch (j.1 t) X)]
  simp [signLaw, factor,Finset.prod_mul_distrib]

theorem block_mono {G H : ∀ t, Matrix (Basis (T t)) (Basis (T t)) ℝ}
    (hg : ∀ t, (G t).PosSemidef) (h : ∀ t, G t ≤ H t) : block G ≤ block H := by
  let coord (t : S) (i : Rows T × Cube T) : Basis (T t) := (i.1 t,i.2 t)
  exact prod_mono univ (fun t => (G t).submatrix (coord t) (coord t))
    (fun t => (H t).submatrix (coord t) (coord t))
    (fun t => (hg t).submatrix _) (fun t => pull_mono (h t) _)

theorem sign_comparison {p : Cube T → ℝ} (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) :
    ∃ h : Cube T → ℝ, (∀ y, 0 < h y) ∧
      (∑ y, (h y)⁻¹ ^ 2) = 2^Fintype.card (Sigma T) ∧
      form (signLaw T) (fun i => p i.1*h i.2) ≤ 1 := by
  obtain ⟨h,h₁,h₂,h₃⟩ := comparison hp hn (flatten T)
  refine ⟨fun y => h (flatten T y),fun y => h₁ _,?_,?_⟩
  · exact ((flatten T).sum_comp (fun y => (h y)⁻¹ ^ 2)).trans h₂
  · let E := Equiv.prodCongr (Equiv.refl (Cube T)) (flatten T)
    apply le_trans _ h₃
    unfold cost form
    rw [← E.sum_comp]
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.prod_sigma]
    change p i.1*h (flatten T i.2)*(signLaw T i j)*(p j.1*h (flatten T j.2)) =
      p i.1*p j.1*(signLaw T i j)*(h (flatten T i.2)*h (flatten T j.2))
    ring

/-- Transfer to arbitrary arrays of moments. The density hypothesis
asserts only positivity and normalization of their sign-frame function. -/
theorem transfer {G : ∀ t, Matrix (Pair (T t)) (Pair (T t)) ℝ}
    (hg : ∀ t, (G t).PosSemidef)
    (hk : ∀ t w, form (G t) w ≤ first (fun i j => w (i,j)) ^ 2 +
      budget (fun i j => w (i,j)))
    (a : Rows T → ℝ) (hp : ∀ x, 0 ≤ ∑ i, a i*factor i x)
    (hn : ∑ x, ∑ i, a i*factor i x = 1) :
    ∃ h : Cube T → ℝ, (∀ y, 0 < h y) ∧
      (∑ y, (h y)⁻¹ ^ 2) = 2^Fintype.card (Sigma T) ∧
      form (block (fun t => gram push (G t))) (fun i => a i.1*h i.2) ≤ 1 := by
  obtain ⟨h,h₁,h₂,h₃⟩ := sign_comparison hp hn
  refine ⟨h,h₁,h₂,?_⟩
  have hblock := block_mono (T := T) (fun t => gram_psd push (hg t))
    (fun t => compare (hg t) (hk t))
  apply le_trans (form_le hblock _)
  rw [block_classical, gram_form]
  have hev : mix factor *ᵥ (fun i => a i.1*h i.2) =
      fun i => (∑ j, a j*factor j i.1)*h i.2 := funext (mix_vec factor a h)
  rwa [hev]

end Product

end UnitaryCapacity.Packing
