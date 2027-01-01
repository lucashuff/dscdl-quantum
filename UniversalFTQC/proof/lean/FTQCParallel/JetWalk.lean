module

public import FTQCParallel.JetGroup
public import FTQCParallel.Geometry

/-! # A simultaneous trace estimate on prime powers

Use determinant-one lifts until the mixing estimate is proved. The
two directions of a walk are adjoints, and a step followed by its
adjoint gives the symmetric walk used for the trace argument.
-/

@[expose] public section
noncomputable section
namespace FTQC.JetWalk
open JetGroup JetGroup.Trunc Matrix Polynomial
open scoped BigOperators Classical

namespace LocalRing
variable {F : Type} [Field F] {i d e : ℕ}

def cut (F : Type) [Field F] (h : d ≤ e) : A F e →+* A F d :=
  Ideal.Quotient.lift (Ideal.span {(X : F[X])^e}) (put F d) (by
    intro P hp
    exact AdjoinRoot.mk_eq_zero.mpr ((pow_dvd_pow X h).trans
      (Ideal.mem_span_singleton.mp hp)))

theorem cut_put (h : d ≤ e) (P : F[X]) :
    cut F h (put F e P) = put F d P := rfl

theorem cut_x (h : d ≤ e) : cut F h (τ F e) = τ F d := rfl

theorem onto (h : d ≤ e) : Function.Surjective (cut F h) := by
  intro x
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨put F e P,rfl⟩

theorem zero (h : d ≤ e) (x : A F e) :
    cut F h x = 0 ↔ τ F e ^ d ∣ x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [divisibility h]
  exact AdjoinRoot.mk_eq_zero

theorem eq (h : d ≤ e) (x y : A F e) :
    cut F h x = cut F h y ↔ τ F e ^ d ∣ x-y := by
  rw [← sub_eq_zero,← map_sub,zero]

theorem comp (h : i ≤ d) (k : d ≤ e) (x : A F e) :
    cut F h (cut F k x) = cut F (h.trans k) x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rfl

theorem unit (x : A F e) (h : ¬τ F e ∣ x) : IsUnit x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  have hx : ¬X ∣ P := fun a => h (map_dvd (put F e) a)
  have hy : X ∣ P - C (P.coeff 0) := X_dvd_iff.mpr (by simp)
  have hu := ((isUnit_iff_ne_zero.mpr (mt X_dvd_iff.mpr hx)).map C).map (put F e)
  have hw : IsNilpotent (put F e (P-C (P.coeff 0))) := by
    obtain ⟨y,k⟩ := (show τ F e ∣ put F e (P-C (P.coeff 0)) from map_dvd _ hy)
    exact ⟨e,by rw [k,mul_pow,nil,zero_mul]⟩
  have a := hw.isUnit_add_right_of_commute hu (Commute.all _ _)
  simpa using a

theorem one_more (x : A F e) : IsUnit x ∨ IsUnit (x+1) := by
  by_cases h : τ F e ∣ x
  · obtain ⟨y,rfl⟩ := h
    exact Or.inr (IsNilpotent.isUnit_add_one (show IsNilpotent (τ F e * y) from
      ⟨e,by rw [mul_pow,nil,zero_mul]⟩))
  exact Or.inl (unit x h)

theorem deepest {x : A F e} (hx : x ≠ 0) : x ∣ τ F e ^ (e-1) := by
  have ex : ∃ k : ℕ, ¬τ F e ^ k ∣ x := ⟨e,by rw [nil,zero_dvd_iff]; exact hx⟩
  have a := Nat.find_spec ex
  have b := Nat.find_min' ex (show ¬τ F e ^ e ∣ x by rw [nil,zero_dvd_iff]; exact hx)
  generalize hn : Nat.find ex = n at *
  rcases n with _|n
  · simp at a
  have lo : τ F e ^ n ∣ x := not_not.mp (Nat.find_min ex (m:=n) (by omega))
  obtain ⟨z,hz⟩ := lo
  have u : IsUnit z := unit z (fun k => a (by rw [hz,pow_succ]; exact mul_dvd_mul_left _ k))
  rw [hz]
  have h := mul_dvd_mul (pow_dvd_pow (τ F e) (show n ≤ e-1 by omega)) (show z ∣ 1 from u.dvd)
  rwa [mul_one] at h

theorem cardinal [Finite F] : Nat.card (A F e) = Nat.card F ^ e := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' (monic_X_pow (R:=F) e)).equivFun.toEquiv]
  let := Fintype.ofFinite F
  simp [Nat.card_eq_fintype_card]

theorem unit_one (h : d ≤ e) (hd : 0 < d) {x : A F e} (hx : cut F h x = 1) :
    IsUnit x := by
  have a : τ F e ∣ x-1 :=
    (dvd_pow_self _ hd.ne').trans ((eq h x 1).mp (hx.trans (map_one _).symm))
  obtain ⟨z,hz⟩ := a
  have b := IsNilpotent.isUnit_add_one
    (show IsNilpotent (τ F e * z) from ⟨e,by rw [mul_pow,nil,zero_mul]⟩)
  rwa [← hz,sub_add_cancel] at b

theorem lift_unit (h : d ≤ e) (hd : 0 < d) {x : A F e} (hx : IsUnit (cut F h x)) :
    IsUnit x := by
  obtain ⟨y,a⟩ := hx.exists_right_inv
  obtain ⟨z,rfl⟩ := onto h y
  rw [← map_mul] at a
  exact isUnit_of_mul_isUnit_left (unit_one h hd a)

theorem first_col (M : Special (A F e)) : IsUnit (M 0 0) ∨ IsUnit (M 1 0) := by
  by_cases a : τ F e ∣ M 0 0
  · by_cases b : τ F e ∣ M 1 0
    · have h := dvd_sub (dvd_mul_of_dvd_left a (M 1 1)) (dvd_mul_of_dvd_right b (M 0 1))
      rw [← Matrix.det_fin_two,M.property] at h
      have d := pow_dvd_pow_of_dvd h e
      rw [nil,one_pow,zero_dvd_iff] at d
      have : Subsingleton (A F e) := subsingleton_of_zero_eq_one d.symm
      exact Or.inl (by rw [Subsingleton.elim (M 0 0) 1]; exact isUnit_one)
    exact Or.inr (unit _ b)
  exact Or.inl (unit _ a)

theorem finite_card [Finite F] :
    Nat.card (Special (A F e)) ≤ Nat.card (A F e)^3 := by
  let f (M : Special (A F e)) := (M 0 0,M 1 0,if IsUnit (M 0 0) then M 0 1 else M 1 1)
  have inj : Function.Injective f := by
    intro P Q h
    obtain ⟨a,c,g⟩ := (show P 0 0 = Q 0 0 ∧ P 1 0 = Q 1 0 ∧ (f P).2.2 = (f Q).2.2 by
      simpa only [f,Prod.mk.injEq] using h)
    change (if IsUnit (P 0 0) then P 0 1 else P 1 1) =
      if IsUnit (Q 0 0) then Q 0 1 else Q 1 1 at g
    have u : P.val.det = Q.val.det := P.property.trans Q.property.symm
    rw [Matrix.det_fin_two,Matrix.det_fin_two,a,c] at u
    rw [a] at g
    have k : P 0 1 = Q 0 1 ∧ P 1 1 = Q 1 1 := by
      by_cases hq : IsUnit (Q 0 0)
      · rw [ite_eq_left hq,ite_eq_left hq] at g
        exact ⟨g,hq.mul_left_cancel (sub_left_inj.mp (by rwa [g] at u))⟩
      rw [ite_eq_right hq,ite_eq_right hq] at g
      exact ⟨((first_col Q).resolve_left hq).mul_right_cancel
        (sub_right_inj.mp (by rwa [g] at u)),g⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact a | exact c | exact k.1 | exact k.2
  simpa only [Nat.card_prod,pow_succ,pow_zero,one_mul,mul_assoc] using Nat.card_le_card_of_injective _ inj

def drop (F : Type) [Field F] (h : d ≤ e) : Special (A F e) →* Special (A F d) :=
  Matrix.SpecialLinearGroup.map (cut F h)

theorem drop_entry (h : d ≤ e) (M : Special (A F e)) (j k : Fin 2) :
    drop F h M j k = cut F h (M j k) := rfl

theorem drop_onto (h : d ≤ e) : Function.Surjective (drop F h) := by
  intro M
  by_cases hd : d = 0
  · subst d
    have u : Subsingleton (A F 0) := subsingleton_of_zero_eq_one
      ((pow_zero (τ F 0)).symm.trans (nil F 0)).symm
    exact ⟨1,by ext; apply Subsingleton.elim⟩
  obtain ⟨a,ha⟩ := onto h (M 0 0)
  obtain ⟨b,hb⟩ := onto h (M 0 1)
  obtain ⟨c,hc⟩ := onto h (M 1 0)
  obtain ⟨r,hr⟩ := onto h (M 1 1)
  have p : cut F h (a*r-b*c) = 1 := by
    rw [map_sub,map_mul,map_mul,ha,hb,hc,hr,← Matrix.det_fin_two]
    exact M.property
  obtain ⟨u,hu⟩ := (unit_one h (Nat.pos_of_ne_zero hd) p).exists_left_inv
  have q : cut F h u = 1 := by
    simpa only [map_mul,p,mul_one,map_one] using congrArg (cut F h) hu
  let B : Special (A F e) := ⟨!![u*a,u*b;c,r],by
    rw [Matrix.det_fin_two_of,mul_assoc,mul_assoc,← mul_sub,hu]⟩
  refine ⟨B,?_⟩
  ext i j
  rw [drop_entry]
  fin_cases i <;> fin_cases j <;> simp [B,map_mul,q,ha,hb,hc,hr]

theorem at_cut (h : d ≤ e) (M : Special (A F e)) :
    drop F h M = 1 ↔ M ∈ level (τ F e) d := by
  rw [at_level,Matrix.SpecialLinearGroup.ext_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro k
  have a : (1 : Two (A F d)) j k = cut F h ((1 : Two (A F e)) j k) := by
    simp [Matrix.one_apply,apply_ite (cut F h)]
  rw [drop_entry]
  exact (Iff.of_eq (congrArg (cut F h (M j k) = ·) a)).trans (eq h _ _)

theorem trans (h : i ≤ d) (k : d ≤ e) (x : Special (A F e)) :
    drop F h (drop F k x) = drop F (h.trans k) x := by
  ext j l
  exact comp h k _

/-- Four conjugate root elements suffice for the last kernel, also
at residue depth. Each parameter is in the same deepest ideal. -/
def Needle {R : Type} [CommRing R] (t : R) (d : ℕ) (M : Special R) : Prop :=
  ∃ (g : Special R) (x : R), t^d ∣ x ∧ g * U x = M * g

section
variable {S : Type} [CommRing S] [CharP S 2] {t x : S} {r : ℕ}

omit [CharP S 2] in
theorem needle_U (h : t^r ∣ x) : Needle t r (U x) := ⟨1,x,h,by simp⟩

omit [CharP S 2] in
theorem needle_one : Needle t r 1 := by
  have a : U (0 : S) = 1 := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [U]
  exact a ▸ needle_U (t:=t) (r:=r) (dvd_zero _)

def flip (S : Type) [CommRing S] [CharP S 2] : Special S :=
  ⟨!![0,1;1,0],by simp [CharTwo.neg_eq]⟩

theorem needle_L (h : t^r ∣ x) : Needle t r (L x) := by
  refine ⟨flip S,x,h,?_⟩
  ext j k
  rw [times,times]
  fin_cases j <;> fin_cases k <;> simp [flip,U,L]

theorem needle_V (h : t^r ∣ x) : Needle t r (V x) := ⟨L 1,x,h,Rail.slant _⟩

omit [CharP S 2] in
theorem three (M : Special S) (u : IsUnit (M 1 0)) :
    ∃ x y, M = U x * L (M 1 0) * U y := by
  obtain ⟨z,hz⟩ := u.exists_right_inv
  let x := (M 0 0 - 1)*z
  let y := (M 1 1 - 1)*z
  let P := U x * L (M 1 0) * U y
  have a : M 0 0 = P 0 0 := by
    simp only [P,times]
    simp [U,L,x]
    linear_combination -(M 0 0 - 1)*hz
  have c : M 1 0 = P 1 0 := by simp only [P,times]; simp [U,L]
  have b : M 1 1 = P 1 1 := by
    simp only [P,times]
    simp [U,L,y]
    linear_combination -(M 1 1 - 1)*hz
  have g : M.val.det = P.val.det := M.property.trans P.property.symm
  rw [Matrix.det_fin_two,Matrix.det_fin_two,← a,← b,← c] at g
  have w := u.mul_right_cancel (sub_right_inj.mp g)
  refine ⟨x,y,show M = P from ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact w
end

variable [CharP F 2] [NeZero e]

theorem four (M : Special (A F e)) (h : drop F (Nat.sub_le e 1) M = 1) :
    ∃ B C D E : Special (A F e), M = (B*C)*(D*E) ∧
      Needle (τ F e) (e-1) B ∧ Needle (τ F e) (e-1) C ∧
      Needle (τ F e) (e-1) D ∧ Needle (τ F e) (e-1) E := by
  by_cases he : e = 1
  · have p : ∃ z : A F e, IsUnit ((L z * M) 1 0) := by
      by_cases hc : IsUnit (M 1 0)
      · exact ⟨0,by rw [times]; simpa [L]⟩
      have t0 : τ F e = 0 := by have n := nil F e; rw [← pow_one (τ F e)]; exact (congrArg (τ F e ^ ·) he.symm).trans n
      have c : M 1 0 = 0 := by
        have a := not_not.mp (mt (unit _) hc)
        rwa [t0,zero_dvd_iff] at a
      exact ⟨1,by rw [times]; simpa [L,c] using (first_col M).resolve_right hc⟩
    obtain ⟨z,hz⟩ := p
    obtain ⟨x,y,k⟩ := three _ hz
    have l : L z * L z = 1 := by
      rw [← L_add,CharTwo.add_self_eq_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L]
    refine ⟨L z,U x,L ((L z * M) 1 0),U y,?_,needle_L ?_,needle_U ?_,needle_L ?_,needle_U ?_⟩
    · rw [mul_assoc (L z),← mul_assoc (U x),← k,← mul_assoc,l,one_mul]
    all_goals rw [show e-1 = 0 by omega,pow_zero]; exact one_dvd _
  have m := (at_level M).mp ((at_cut _ _).mp h)
  let z := M 1 1 - 1
  have hz : τ F e ^ (e-1) ∣ z := by simpa [z] using m 1 1
  have w : τ F e ^ (e-1) ∣ M 1 0 := by simpa using m 1 0
  have van {a : A F e} (u : τ F e ^ (e-1) ∣ a) : a*z = 0 := by
    have p := (pow_dvd_pow (τ F e) (show e ≤ (e-1)+(e-1) by have := NeZero.pos e; omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul u hz : _ ∣ a*z)
    rwa [nil,zero_dvd_iff] at p
  have norm : (M * V z) 1 1 = 1 := by
    rw [right_V,show M 1 1 = z+1 by simp [z],add_mul,van w,add_mul,van hz,one_mul,zero_add,zero_add]
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  have v : V z ∈ level (τ F e) (e-1) := by
    rw [at_level]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [V,hz]
  have p := (at_level _).mp ((level (τ F e) (e-1)).mul_mem ((at_cut _ _).mp h) v)
  refine ⟨_,_,V z,1,?_,needle_U (x:=(M*V z) 0 1) ?_,needle_L (x:=(M*V z) 1 0) ?_,
    needle_V hz,needle_one⟩
  · rw [mul_one,← normalized _ norm,mul_assoc,V_sq,mul_one]
  · simpa using p 0 1
  simpa using p 1 0

end LocalRing

namespace Diagonal
open LocalRing

variable (F : Type) [Field F] (e : ℕ)
abbrev Index := (A F (half e))ˣ

theorem many [Finite F] : Nat.card (A F e) ≤ (2*Nat.card (Index F e))^2 := by
  let f (p : Bool × Index F e) := if p.1 then (p.2.val-1) else p.2.val
  have sur : Function.Surjective f := by
    intro x
    rcases one_more x with h|h
    · exact ⟨(false,h.unit),rfl⟩
    exact ⟨(true,h.unit),add_sub_cancel_right x 1⟩
  have le : Nat.card (A F (half e)) ≤ 2*Nat.card (Index F e) := by
    simpa only [Nat.card_prod,show Nat.card Bool = 2 by simp] using Nat.card_le_card_of_surjective f sur
  apply le_trans _ (Nat.pow_le_pow_left le 2)
  rw [cardinal,cardinal,← pow_mul]
  exact Nat.pow_le_pow_right Nat.card_pos (by unfold half; omega)

variable {F e}
theorem short (e : ℕ) : half e ≤ e := by unfold half; omega

theorem rep (x : Index F e) : ∃ z : (A F e)ˣ, cut F (short e) z.val = x.val := by
  by_cases h : e = 0
  · subst e
    let : Subsingleton (A F (half 0)) := subsingleton_of_zero_eq_one
      ((pow_zero (τ F 0)).symm.trans (nil F 0)).symm
    exact ⟨1,Subsingleton.elim _ _⟩
  obtain ⟨a,k⟩ := LocalRing.onto (short e) x.val
  have u := lift_unit (short e) (by unfold half; omega) (x:=a) (by rw [k]; exact x.isUnit)
  exact ⟨u.unit,k⟩

def value (x : Index F e) := (rep x).choose

theorem different [NeZero e] [CharP F 2] {x y : Index F e} (h : x ≠ y) :
    (value x).val^2 + (value y).val^2 ≠ 0 := by
  intro p
  rw [← CharTwo.add_sq,← CharTwo.sub_eq_add,square,← LocalRing.eq (short e)] at p
  exact h (Units.ext (((rep x).choose_spec).symm.trans (p.trans (rep y).choose_spec)))

def spin (x : Index F e) : Special (A F e) :=
  Rail.diagSL (Units.val_inv (value x))

theorem conjugate (x : Index F e) (z : A F e) :
    U ((value x).val^2*z) * spin x = spin x * U z := by
  ext i j
  rw [times,times]
  fin_cases i <;> fin_cases j <;> simp [spin,Rail.diagSL,U]
  linear_combination (value x).val*z*(Units.val_inv (value x))

end Diagonal

open Geometry.Walk.Counting
namespace Detect
open LocalRing Diagonal

variable {F : Type} [Field F] [CharP F 2] {e : ℕ}
variable {G : Type} [Group G] [Fintype G]
variable {σ : Special (A F e) →* G} {T : Action G} {v : G → ℚ} {z c : ℚ}

abbrev Last (F : Type) [Field F] (e : ℕ) := (drop F (Nat.sub_le e 1)).ker

def tail (σ : Special (A F e) →* G) : Last F e →* G :=
  σ.comp (Last F e).subtype

def Primitive (σ : Special (A F e) →* G) (f : G → ℚ) : Prop :=
  ∀ _ : 0 < e, (∀ x, Sign (σ (U x)) f) ∧
    ∃ x, τ F e ^ (e-1) ∣ x ∧ left (σ (U x)) f = -f

omit [Fintype G] [CharP F 2] in
theorem preserve {J : Type} [Group J] {ρ : J →* G}
    (comm : ∀ b g, σ b * ρ g = ρ g * σ b) : Preserves ρ (Primitive σ) := by
  intro g f h
  have hs (l : 0 < e) (x : A F e) := preserves_sign (comm (U x)) g f ((h l).1 x)
  by_cases l : 0 < e
  · obtain ⟨x,d,hx⟩ := (h l).2
    have a := preserves_anti (comm (U x)) g f hx
    exact ⟨fun _ => ⟨fun y => (hs l y).1,x,d,a.1⟩,
      fun _ => ⟨fun y => (hs l y).2.1,x,d,a.2.1⟩,
      fun _ => ⟨fun y => (hs l y).2.2,x,d,a.2.2⟩⟩
  simp [Primitive,l]

theorem separates (h : Primitive σ v) (a b : G) {u w : Index F e} (ne : u ≠ w)
    (su : ∀ x, σ (U ((value u).val^2*x)) * a = a * σ (U x))
    (sw : ∀ x, σ (U ((value w).val^2*x)) * b = b * σ (U x)) :
    left a v ⬝ᵥ left b v = 0 := by
  have he : 0 < e := by
    by_contra! l
    have s : Subsingleton (A F (half e)) := by
      have k : half e = 0 := by unfold half; omega
      have z := nil F (half e)
      exact subsingleton_of_zero_eq_one (((congrArg (τ F (half e) ^ ·) k.symm).trans z).symm.trans
        (pow_zero _))
    exact ne (Units.ext (Subsingleton.elim _ _))
  let : NeZero e := ⟨he.ne'⟩
  obtain ⟨hs,d,hd,ha⟩ := h he
  obtain ⟨r,hr⟩ := (deepest (different (Ne.symm ne))).trans hd
  let x := (value w).val^2*r
  let y := (value u).val^2*r
  have xy : x+y = d := by unfold x y; rw [← add_mul,← hr]
  have sy : left (σ (U y)) v = -left (σ (U x)) v := by
    rw [← map_neg,← ha,left_left,← map_mul,← U_add,← xy,← add_assoc,
      CharTwo.add_self_eq_zero,zero_add]
  have o := isometry (σ (U ((value u).val^2*x))) (left a v) (left b v)
  rw [left_left,su,← left_left,left_left _ b,
    show (value u).val^2*x = (value w).val^2*y by unfold x y; ring,sw,← left_left b,sy,map_neg] at o
  rcases hs x with f|f
  · rw [f,dotProduct_neg] at o
    linarith only [o]
  rw [f,map_neg,map_neg,neg_neg,neg_dotProduct] at o
  linarith only [o]

theorem moving [NeZero e] [Fintype (Last F e)] (d : Dark (tail σ) v) :
    ∃ a : Special (A F e), Needle (τ F e) (e-1) a ∧
      energy v ≤ 16 * movement v (σ a) := by
  obtain ⟨g,hg⟩ := d.moves
  obtain ⟨a,b,c,d,h,ha,hb,hc,hd⟩ := four g.val g.property
  change energy v ≤ movement v (σ g.val) at hg
  rw [h,map_mul,map_mul,map_mul] at hg
  have m := movement_mul v (σ a * σ b) (σ c * σ d)
  have i := movement_mul v (σ a) (σ b)
  have k := movement_mul v (σ c) (σ d)
  by_contra! no
  linarith only [hg,m,i,k,no a ha,no b hb,no c hc,no d hd]

theorem signs [Finite F] [Fintype (Last F e)] {P : (G → ℚ) → Prop}
    (t : Homogeneous T) (hz : 0 < z) (hc : 0 < c) (stable : Preserves σ P)
    (h : Witness T z c v) (hv : P v) (d : 0 < e → Dark (tail σ) v) :
    ∃ f, Witness T z (64*c) f ∧ P f ∧ Primitive σ f := by
  by_cases he : 0 < e
  case neg =>
    exact ⟨v,⟨h.nz,h.lower.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hc]) (nonneg _))⟩,hv,fun l => (he l).elim⟩
  let : NeZero e := ⟨he.ne'⟩
  let := Fintype.ofFinite (A F e)
  have yne : T v ≠ 0 := by
    intro a
    have low := (mul_pos hz (positive h.nz)).trans_le h.lower
    simp [a] at low
  have invol (y : A F e) : U y * U y = 1 := by
    rw [← U_add,CharTwo.add_self_eq_zero]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [U]
  obtain ⟨a,⟨g,x,hx,ha⟩,hm⟩ := moving ((d he).via t)
  let w := v - left (σ a) v
  let f := left (σ g⁻¹) w
  have p : P f := (stable _ _ (stable a v hv).2.2).1
  have m : energy (T v) ≤ 16 * energy (T f) := by
    unfold f w
    rw [t,translate,map_sub,t]
    exact hm
  have win : Witness T z (64*c) f := by
    constructor
    · intro e
      have := (positive yne).trans_le m
      simp [e] at this
    have e : energy f ≤ 4 * energy v := by
      rw [show f = left (σ g⁻¹) w from rfl,translate]
      exact (energy_sub v (left (σ a) v)).trans_eq (by rw [translate]; ring)
    calc
      _ ≤ z * (4 * energy v) := mul_le_mul_of_nonneg_left e hz.le
      _ = 4 * (z * energy v) := by ring
      _ ≤ 4 * (c * (16 * energy (T f))) := by
        exact mul_le_mul_of_nonneg_left (h.lower.trans (mul_le_mul_of_nonneg_left m hc.le)) (by decide)
      _ = _ := by ring
  have anti : left (σ (U x)) f = -f := by
    have e : σ (U x) * σ g⁻¹ = σ g⁻¹ * σ a := by
      rw [← map_mul,← map_mul]
      congr 1
      rw [show a = g * U x * g⁻¹ from (eq_mul_inv_iff_mul_eq.mpr ha.symm)]
      group
    have inv : a*a = 1 := by
      rw [show a = g * U x * g⁻¹ from (eq_mul_inv_iff_mul_eq.mpr ha.symm)]
      calc
        _ = g * (U x * U x) * g⁻¹ := by group
        _ = 1 := by rw [invol,mul_one,mul_inv_cancel]
    have e' : left (σ a) w = -w := by
      unfold w
      rw [map_sub,left_left,← map_mul,inv,map_one,map_one,Module.End.one_apply,neg_sub]
    unfold f
    rw [left_left,e,← left_left,e',map_neg]
  let D := Finset.univ.image (fun b : A F e => σ (U b))
  have cm (a) (ha : a ∈ D) (b) (hb : b ∈ D) : a*b = b*a := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    rw [← map_mul,← map_mul,← U_add,← U_add,add_comm]
  have iv (a) (ha : a ∈ D) : a*a = 1 := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    rw [← map_mul,invol,map_one]
  have st : ∀ b ∈ D, ∀ y, P y ∧ left (σ (U x)) y = -y →
      (P (y + left b y) ∧ left (σ (U x)) (y + left b y) = -(y + left b y)) ∧
      (P (y - left b y) ∧ left (σ (U x)) (y - left b y) = -(y - left b y)) := by
    intro b hb y hy
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hb
    have e := cm _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have u : left (σ (U x)) (left (σ (U r)) y) = -left (σ (U r)) y := by
      rw [left_left,e,← left_left,hy.2,map_neg]
    have s' := (stable (U r) y hy.1).2
    exact ⟨⟨s'.1,by rw [map_add,hy.2,u,neg_add]⟩,s'.2,by rw [map_sub,hy.2,u,neg_sub]; abel⟩
  obtain ⟨y,hy,⟨py,ay⟩,sy⟩ := refine_signs (P := fun y => P y ∧ left (σ (U x)) y = -y)
    t D cm iv st win ⟨p,anti⟩
  exact ⟨y,hy,py,fun _ => ⟨fun b => sy _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)),x,hx,ay⟩⟩
end Detect

/-! The same letter acts simultaneously in every component. A depth
of zero means the one-element ring, hence a trivial group. -/
open LocalRing Diagonal Detect

local instance jetFinite (F : Type) [Field F] [Finite F] (d : ℕ) :
    Fintype (A F d) := Fintype.ofFinite _

local instance slFinite (F : Type) [Field F] [Finite F] (d : ℕ) :
    Fintype (Special (A F d)) := Fintype.ofFinite _

local instance lastFinite (F : Type) [Field F] [Finite F] (d : ℕ) :
    Fintype (Last F d) := Fintype.ofFinite _

variable {J : Type} [Fintype J] [DecidableEq J] (k : J → Type)
  [∀ i, Field (k i)] [∀ i, CharP (k i) 2] [∀ i, Finite (k i)] (d : J → ℕ)

abbrev Full := ∀ i, Special (A (k i) (d i))
abbrev Diag := ∀ i, Index (k i) (d i)

abbrev axis (i : J) : Special (A (k i) (d i)) →* Full k d :=
  MonoidHom.mulSingle (fun i => Special (A (k i) (d i))) i

def Exact (f : Full k d → ℚ) : Prop :=
  ∀ i, 0 < d i → Dark (tail (axis k d i)) f

def volume := ∏ i, Nat.card (A (k i) (d i))

omit [DecidableEq J] [∀ i, CharP (k i) 2] in
theorem upper : Nat.card (Full k d) ≤ (volume k d)^3 := by
  rw [Full,Nat.card_pi,volume,← Finset.prod_pow]
  exact Finset.prod_le_prod (fun _ _ => finite_card)

omit [DecidableEq J] [∀ i, CharP (k i) 2] in
theorem lower : volume k d ≤ (2^Fintype.card J * Nat.card (Diag k d))^2 := by
  rw [Diag,Nat.card_pi,← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib,
    ← Finset.prod_pow]
  exact Finset.prod_le_prod (fun _ _ => many _ _)

variable {k d} {T : Action (Full k d)} {v : Full k d → ℚ} {z : ℚ}

theorem activate (h : Homogeneous T) (hz : 0 < z) (w : Witness T z 1 v)
    (hf : Exact k d v) (u : Finset J) :
    ∃ g, Witness T z (64^u.card) g ∧
      (∀ j ∈ u, Primitive (axis k d j) g) ∧
      (∀ j ∉ u, 0 < d j → Dark (tail (axis k d j)) g) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨v,by simpa using w,by simp,fun j _ => hf j⟩
  | @insert i u hi ih =>
    obtain ⟨g,hg,h₁,h₂⟩ := ih
    have cm (j) (hj : j ≠ i) (a b) : axis k d j a * axis k d i b = axis k d i b * axis k d j a :=
      (Pi.mulSingle_commute (f := fun j => Special (A (k j) (d j))) hj a b).eq
    have p : Preserves (axis k d i) (fun v => ∀ j ∈ u, Primitive (axis k d j) v) :=
      Preserves.all (fun j hj => preserve (cm j (ne_of_mem_of_not_mem hj hi)))
    have q : Preserves (axis k d i)
        (fun v => ∀ j ∉ insert i u, 0 < d j → Dark (tail (axis k d j)) v) := by
      intro a f b
      have s (j) (hj : j ∉ insert i u) (l : 0 < d j) := preserves_dark
        (ρ:=tail (axis k d j)) (σ:=axis k d i)
        (fun c => cm j (fun e => hj (e.symm ▸ Finset.mem_insert_self _ _)) c.val) a f (b j hj l)
      exact ⟨fun j hj l => (s j hj l).1,fun j hj l => (s j hj l).2.1,fun j hj l => (s j hj l).2.2⟩
    obtain ⟨y,hy,⟨py,dy⟩,ay⟩ := signs h hz (by positivity)
      (p.and q) hg ⟨h₁,fun j hj => h₂ j (fun e => hj (Finset.mem_insert_of_mem e))⟩ (h₂ i hi)
    refine ⟨y,by rwa [Finset.card_insert_of_notMem hi,pow_succ'],?_,dy⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ay
    exact py j hj

variable {I : Type} [Fintype I]

theorem multiplicity [DecidableEq I] {tag : I → Full k d}
    (h : Symmetric (walk tag)) (n : ℕ)
    (hg : v ≠ 0) (ha : ∀ i, Primitive (axis k d i) v) :
    (Fintype.card (Diag k d) : ℚ) * energy ((walk tag ^ n) v) ≤
      energy v * (returning tag (n+n)).card * Fintype.card (Full k d) := by
  let s (u : Diag k d) : Full k d := fun i => spin (u i)
  apply orbit tag h n v hg s
  intro u w ne
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ w j := by
    by_contra! a
    exact ne (_root_.funext a)
  have p (u : Diag k d) (x : A (k j) (d j)) :
      axis k d j (U ((value (u j)).val^2*x)) * s u = s u * axis k d j (U x) := by
    funext i
    change Pi.mulSingle (M := fun j => Special (A (k j) (d j))) j _ i * spin (u i) =
      spin (u i) * Pi.mulSingle (M := fun j => Special (A (k j) (d j))) j (U x) i
    by_cases e : i = j
    · subst i
      rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same,conjugate]
    rw [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne e,one_mul,mul_one]
  exact separates (ha j) _ _ hj (p u) (p w)

section
variable {G : Type} [Group G] [Fintype G] (tag : I → G)

def pair (p : I × I) : G := (tag p.1)⁻¹ * tag p.2

theorem symmetric : Symmetric (walk (pair tag)) :=
  symmetry _ Prod.swap (fun _ => rfl) (by
    rintro ⟨x,y⟩
    simp [pair,mul_assoc])

theorem adjoint (v : G → ℚ) : energy (walk tag v) = v ⬝ᵥ walk (pair tag) v := by
  simp only [energy,dotProduct,walk_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (t:=Finset.univ) (s:=(Finset.univ : Finset G))]
  apply Finset.sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Equiv.mulRight (tag i))
  intro x
  simp [pair,← mul_assoc]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem square_bound {v : G → ℚ} (hz : 0 < z) (hv : Witness (walk tag) z 1 v) :
    z^2 * energy v ≤ energy (walk (pair tag) v) := by
  have hp := positive hv.nz
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (z * energy v)^2 := by ring
    _ ≤ energy (walk tag v)^2 := pow_le_pow_left₀ (by positivity) (hv.lower.trans_eq (one_mul _)) _
    _ ≤ _ := by rw [adjoint,mul_comm (energy _)]; exact cauchy _ _
end

private theorem combine {z c e u o r g : ℚ} (he : 0 < e) (hc : 0 ≤ c) (ho : 0 ≤ o)
    (h : z * e ≤ c * u) (b : o * u ≤ e * r * g) : o * z ≤ c * r * g := by
  apply le_of_mul_le_mul_right _ he
  calc
    _ = o * (z * e) := by ring
    _ ≤ o * (c * u) := mul_le_mul_of_nonneg_left h ho
    _ = c * (o * u) := by ring
    _ ≤ c * (e * r * g) := mul_le_mul_of_nonneg_left b hc
    _ = _ := by ring

private theorem moment {z : ℚ} {Q O R B M n d : ℕ} (hn : 0 < n) (ho : 0 < O)
    (hz : 0 < z)
    (le : (O:ℚ) * z^n ≤ 64^d * (R:ℚ) * (B:ℚ))
    (h : (64^d * R * B)^8 * Q^n ≤ (O * M^(n+n))^8) :
    z^8 * Q ≤ (M:ℚ)^16 := by
  have hn' : (64^d * (R:ℚ) * (B:ℚ))^8 * (Q:ℚ)^n ≤ ((O:ℚ) * (M:ℚ)^(n+n))^8 := by
    exact_mod_cast h
  have a := le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le 8)
    (show 0 ≤ (Q:ℚ)^n by positivity)) hn'
  rw [mul_pow,mul_pow (O:ℚ),mul_assoc] at a
  have u := le_of_mul_le_mul_left a (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
  rw [mul_pow,← pow_mul,mul_comm 8 n,pow_mul]
  exact u.trans_eq (by rw [← pow_mul,← pow_mul,show (n+n)*8 = 16*n by omega])
/-- A literal count of alternating, determinant-one returns suffices
at the active depths. The two letters of a pair are independent. The
components of each letter are not. -/
def Count (tag : I → Full k d) (Q n : ℕ) : Prop :=
  ∀ u : Finset (List (I × I)), (∀ l ∈ u, l.length = n+n ∧ (l.map (pair tag)).prod = 1) →
    (64^Fintype.card J * u.card * Nat.card (Full k d))^8 * Q^(2*n) ≤
      (Nat.card (Diag k d) * (Fintype.card I)^(2*n+2*n))^8

theorem conductor {tag : I → Full k d} {Q n : ℕ}
    (hz : 0 < z) (w : Witness (walk tag) z 1 v) (hf : Exact k d v)
    (hn : 0 < n) (b : Count tag Q n) : z^8 * Q ≤ (Fintype.card I : ℚ)^16 := by
  have h := symmetric tag
  have test : Witness (walk (pair tag) ^ n) (z^(2*n)) 1 v := by
    refine ⟨w.nz,?_⟩
    rw [one_mul,pow_mul]
    exact h.iterate (by positivity) w.nz (square_bound tag hz w) n
  obtain ⟨g,hg,ha,_⟩ := activate ((walks _).power n) (pow_pos hz _) test hf Finset.univ
  rw [Finset.card_univ] at hg
  have a := multiplicity h n hg.nz (fun j => ha j (Finset.mem_univ j))
  have e := combine (positive hg.nz) (by positivity) (by positivity) hg.lower a
  have r := b (returning (pair tag) (n+n)) fun l hl =>
    ⟨paths_len (Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl).2⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at r
  exact moment (by positivity : 0 < 2*n) Fintype.card_pos hz e r

section
variable {G H D : Type} [Group G] [Group H] [Group D]
  (π : G →* H) (sur : Function.Surjective π)

def bundle (sur : Function.Surjective π) : G ≃ H × π.ker where
  toFun x := (π x,⟨x * (Function.surjInv sur (π x))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,Function.surjInv_eq sur,mul_inv_cancel]⟩)
  invFun p := p.2.val * Function.surjInv sur p.1
  left_inv x := inv_mul_cancel_right _ _
  right_inv := by
    intro ⟨y,x⟩
    have q : π (x.val * Function.surjInv sur y) = y := by
      rw [map_mul,MonoidHom.mem_ker.mp x.property,one_mul,Function.surjInv_eq sur]
    exact Prod.ext q (Subtype.ext (by dsimp; rw [q,mul_inv_cancel_right]))

variable [Fintype G] [Fintype H]

include sur in
theorem push {σ : D →* G} (ker : ∀ g, π g = 1 → ∃ b, σ b = g)
    (tag : I → G) {f : G → ℚ} (w : Witness (walk tag) z 1 f) (p : ∑ g, f g = 0)
    (c : Calm σ f) :
    ∃ u, Witness (walk (fun i => π (tag i))) z 1 u ∧ ∑ x, u x = 0 := by
  let u (x : H) := f (Function.surjInv sur x)
  have a (x : G) : f x = u (π x) := by
    let y := Function.surjInv sur (π x)
    obtain ⟨b,h⟩ := ker (x * y⁻¹) (by
      rw [map_mul,map_inv,show π y = π x from Function.surjInv_eq sur _,mul_inv_cancel])
    have e := congrFun (c b) x
    rw [left_apply,h,_root_.mul_inv_rev,inv_inv,inv_mul_cancel_right] at e
    exact e.symm
  let t := bundle π sur
  let := Fintype.ofFinite π.ker
  have a' : f = fun x => u (t x).1 := _root_.funext a
  have a'' : walk tag f = fun x => walk (fun i => π (tag i)) u (t x).1 := by
    funext x
    simp only [walk_apply]
    exact Finset.sum_congr rfl (fun i _ => (a _).trans (congrArg u (map_mul π x (tag i))))
  have b := w.lower
  rw [a'',a',square_pull,square_pull,mul_left_comm z,mul_left_comm (1 : ℚ)] at b
  rw [a',sum_pull] at p
  refine ⟨u,⟨?_,le_of_mul_le_mul_left b (by positivity)⟩,(mul_eq_zero.mp p).resolve_left
    (by positivity)⟩
  intro zero
  apply w.nz
  rw [a',zero]
  rfl

include sur in
theorem pass (tag : I → G) {Q : ℕ} (h : Mixes tag Q) :
    Mixes (fun i => π (tag i)) Q := by
  let := Fintype.ofFinite π.ker
  exact h.quotient (bundle π sur) (fun i g => g*π (tag i)) (fun i g => map_mul π g (tag i))

end

variable (k) {a b : J → ℕ}

/-- Reducing a sublist of depths is a surjective group map. -/
def project (h : a ≤ b) : Full k b →* Full k a where
  toFun x i := drop (k i) (h i) (x i)
  map_one' := _root_.funext fun i => map_one (drop (k i) (h i))
  map_mul' x y := _root_.funext fun i => map_mul (drop (k i) (h i)) (x i) (y i)

omit [Fintype J] [DecidableEq J] [∀ i, Finite (k i)] [∀ i, CharP (k i) 2] in
theorem surject (h : a ≤ b) : Function.Surjective (project k h) :=
  fun y => ⟨fun i => (drop_onto (h i) (y i)).choose,
    _root_.funext fun i => (drop_onto (h i) (y i)).choose_spec⟩

omit [Fintype J] [DecidableEq J] [∀ i, Finite (k i)] [∀ i, CharP (k i) 2] in
theorem tower (h : a ≤ b) (l : b ≤ d) (x : Full k d) :
    project k h (project k l x) = project k (h.trans l) x :=
  _root_.funext fun i => LocalRing.trans (h i) (l i) (x i)

omit [Fintype J] [DecidableEq J] [∀ i, Finite (k i)] [∀ i, CharP (k i) 2] in
theorem project_self (x : Full k d) : project k le_rfl x = x := by
  funext i
  ext p q
  change cut (k i) (le_rfl : d i ≤ d i) (x i p q) = x i p q
  obtain ⟨P,h⟩ := AdjoinRoot.mk_surjective (x i p q)
  rw [← h]
  rfl

def fewer (d : J → ℕ) (i : J) (j : J) := if i = j then d j - 1 else d j

omit [Fintype J] in
theorem below (d : J → ℕ) (i : J) : fewer d i ≤ d := by
  intro j
  unfold fewer
  split
  · exact Nat.sub_le _ _
  exact le_rfl

theorem smaller {i : J} (h : 0 < d i) : ∑ j, fewer d i j < ∑ j, d j :=
  Finset.sum_lt_sum (fun j _ => below d i j) ⟨i,Finset.mem_univ _,by simp [fewer,h]⟩

omit [Fintype J] [∀ i, Finite (k i)] [∀ i, CharP (k i) 2] in
theorem fibre (i : J) (g : Full k d) (h : project k (below d i) g = 1) :
    ∃ m, tail (axis k d i) m = g := by
  have z (j : J) := (at_cut (below d i j) (g j)).mp (congrFun h j)
  have a : g i ∈ Last (k i) (d i) := by
    apply (at_cut _ _).mpr
    simpa [fewer] using z i
  refine ⟨⟨g i,a⟩,?_⟩
  funext j
  change Pi.mulSingle (M := fun l => Special (A (k l) (d l))) i (g i) j = g j
  by_cases ij : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne ij]
  symm
  ext p q
  have b := (at_level _).mp (z j) p q
  rw [fewer,ite_eq_right (Ne.symm ij),nil,zero_dvd_iff,sub_eq_zero] at b
  exact b

variable {k}

omit [∀ i, CharP (k i) 2] in
theorem resolve (t : Homogeneous T) (w : Witness T z 1 v) (mean : ∑ x, v x = 0)
    (s : Finset J) :
    ∃ g, Witness T z 1 g ∧ (∑ x, g x = 0) ∧
      ∀ i ∈ s, Calm (tail (axis k d i)) g ∨ Dark (tail (axis k d i)) g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,w,mean,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,eg,pg⟩ := ih
    let σ (j : J) := tail (axis k d j)
    have a (j : J) (hj : j ∈ s) := keep (σ i) (ρ := σ j)
      (fun a b => (Pi.mulSingle_commute (f := fun j => Special (A (k j) (d j)))
        (ne_of_mem_of_not_mem hj hi) a.val b.val).eq) (pg j hj)
    rcases select_coordinate (σ i) t hg with e|e
    · refine ⟨_,e,(centered_parts (σ i) eg).1,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact Or.inl (calm_total _ _)
      exact (a _ h).1
    refine ⟨_,e,(centered_parts (σ i) eg).2,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact Or.inr (dark_rest _ _)
    exact (a _ h).2

omit [∀ i, CharP (k i) 2] in
/-- Select one minimal depth vector admitting the same nonzero lower
witness. Any calm last coordinate there would descend one level further. -/
theorem descend (tag : I → Full k d) (w : Witness (walk tag) z 1 v)
    (mean : ∑ x, v x = 0) :
    ∃ a, ∃ h : a ≤ d, ∃ g, Witness (walk (fun i => project k h (tag i))) z 1 g ∧
      (∑ x, g x = 0) ∧ Exact k a g := by
  let P (m : ℕ) := ∃ a, ∃ h : a ≤ d, (∑ j, a j) = m ∧
    ∃ g, Witness (walk (fun i => project k h (tag i))) z 1 g ∧ (∑ x, g x = 0)
  have ex : ∃ m, P m := by
    refine ⟨_,d,le_rfl,rfl,v,?_,mean⟩
    simpa only [project_self] using w
  obtain ⟨a,h,c,f,e,m⟩ := Nat.find_spec ex
  obtain ⟨g,hg,eg,p⟩ := resolve (walks _) e m Finset.univ
  refine ⟨a,h,g,hg,eg,?_⟩
  intro j hj
  rcases p j (Finset.mem_univ _) with calm|done
  · obtain ⟨u,hu,s⟩ := push _ (surject k (below a j)) (fibre k j) _ hg eg calm
    exfalso
    apply Nat.find_min ex ((smaller hj).trans_eq c)
    refine ⟨fewer a j,(below a j).trans h,rfl,u,?_,s⟩
    simpa only [tower] using hu
  exact done

theorem from_mix {G : Type} [Group G] [Fintype G] {tag : I → G} {Q : ℕ}
    {f : G → ℚ} (w : Witness (walk tag) z 1 f) (hz : 0 < z) (m : ∑ x, f x = 0)
    (h : Mixes tag Q) : z^8 * Q ≤ (Fintype.card I : ℚ)^16 := by
  apply le_of_mul_le_mul_right _ (pow_pos (positive w.nz) 8)
  rw [mul_right_comm,← mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hz.le (nonneg _)) (w.lower.trans_eq (one_mul _)) 8)
    (by positivity)).trans (h f m)

theorem mixing (tag : I → Full k d) {Q : ℕ}
    (count : ∀ a, ∀ h : a ≤ d, Mixes (fun i => project k h (tag i)) Q ∨
      ∃ n, 0 < n ∧ Count (fun i => project k h (tag i)) Q n) : Mixes tag Q := by
  apply of_witness
  intro v m z hz w
  obtain ⟨a,h,g,hg,eg,ex⟩ := descend tag w m
  rcases count a h with b|⟨n,hn,b⟩
  · exact from_mix hg hz eg b
  exact conductor hz hg ex hn b

/-- Once some stationary degree is six times the walking degree, we
can choose an even alternating length and keep the old exponent. -/
theorem length_choice {m a : ℕ} (hm : 0 < m) (ha : 6*m ≤ a) :
    ∃ n : ℕ, 0 < n ∧ ((2:ℕ)^a)^3 ≤ (2^m)^(2*n) ∧ ((2^m)^(2*n))^3 ≤ (2^a)^10 := by
  let n := 3*a/(2*m)+1
  have r := Nat.mod_lt (3*a) (show 0 < 2*m by omega)
  have s := Nat.div_add_mod (3*a) (2*m)
  have c : 3*a < m * (2*n) ∧ 3*(m * (2*n)) ≤ a * 10 := by
    unfold n
    rw [← mul_assoc,mul_comm m 2,mul_add,mul_one]
    omega
  refine ⟨n,Nat.succ_pos _,?_,?_⟩
  · rw [← pow_mul,← pow_mul,mul_comm a 3]
    exact Nat.pow_le_pow_right (by decide) c.1.le
  rw [← pow_mul,← pow_mul,← pow_mul,mul_comm _ 3]
  apply Nat.pow_le_pow_right (by decide)
  simpa only [mul_left_comm 3 m] using c.2

private theorem absorb {Q B L H N O R s₀ c₀ : ℕ} (hL : 0 < L)
    (q : (8 * c₀ * (2*H)^s₀)^80 ≤ Q)
    (bl : (Q^L)^3 ≤ B^10) (bo : B ≤ (2^s₀ * O)^2)
    (r : (R * B^3)^160 ≤ (2^(3*L) * c₀ * N)^160 * Q^(2*L)) :
    (H^s₀ * R * B^3)^8 * Q^L ≤ (O * N)^8 := by
  have c : (2^(3*L) * c₀ * (2*H)^s₀)^160 ≤ Q^(2*L) := by
    have hu : 2^(3*L) * c₀ * (2*H)^s₀ ≤ (8 * c₀ * (2*H)^s₀)^L := by
      rw [pow_mul,mul_pow (8*c₀) _ L,mul_pow 8 c₀ L]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.le_self_pow hL.ne' _))
        (Nat.le_self_pow hL.ne' _)
    apply (Nat.pow_le_pow_left hu 160).trans
    apply le_trans _ (Nat.pow_le_pow_left q _)
    rw [← pow_mul,← pow_mul]
    exact le_of_eq (congrArg (fun n => (8 * c₀ * (2*H)^s₀)^n) (by omega))
  have p : (2^(3*L) * c₀ * (2*H)^s₀)^160 * Q^(2*L) * (Q^L)^20 ≤ (2^s₀ * O)^160 := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c))
    rw [← pow_add,← pow_mul Q L,← pow_add,show 2*L+2*L+L*20 = L*3*8 by omega,pow_mul,pow_mul]
    calc
      _ ≤ (B^10)^8 := Nat.pow_le_pow_left bl _
      _ ≤ (((2^s₀ * O)^2)^10)^8 := Nat.pow_le_pow_left (Nat.pow_le_pow_left bo _) _
      _ = _ := by rw [← pow_mul,← pow_mul]
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < (2:ℕ)) (s₀*8))
  rw [pow_mul 2 s₀ 8,← mul_assoc,← mul_pow,← mul_pow,← mul_assoc (2^s₀) O N]
  apply (Nat.pow_le_pow_iff_left (n := 20) (by decide)).mp
  rw [mul_pow _ (Q^L),← pow_mul _ 8 20,← pow_mul _ 8 20]
  rw [show 8*20 = (160 : ℕ) by decide]
  calc
    _ = ((2*H)^s₀)^160 * (R * B^3)^160 * (Q^L)^20 := by
        rw [← mul_pow, mul_pow 2 H s₀]
        simp only [mul_assoc,mul_left_comm,mul_comm]
    _ ≤ ((2*H)^s₀)^160 * ((2^(3*L) * c₀ * N)^160 * Q^(2*L)) * (Q^L)^20 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r)
    _ = ((2^(3*L) * c₀ * (2*H)^s₀)^160 * Q^(2*L) * (Q^L)^20) * N^160 := by
        simp only [mul_pow]
        simp only [mul_assoc,mul_left_comm,mul_comm]
    _ ≤ _ := by rw [mul_pow (2^s₀ * O) N]; exact Nat.mul_le_mul_right _ p

def threshold (loss breadth : ℕ) := (8 * loss * (2*64)^breadth)^80

omit [∀ i, CharP (k i) 2] [DecidableEq J] in
/-- Only a collision estimate remains to be supplied, at one length
for each depth vector containing a deep stationary coordinate. -/
theorem count_of {tag : I → Full k d} {m a C : ℕ}
    (hm : 0 < m) (ha : 6*m ≤ a) (hv : volume k d = 2^a)
    (q : threshold C (Fintype.card J) ≤ 2^m)
    (collision : ∀ n : ℕ, 0 < n → (volume k d)^3 ≤ (2^m)^(2*n) →
      ∀ u : Finset (List (I × I)), (∀ l ∈ u, l.length = n+n ∧ (l.map (pair tag)).prod = 1) →
        (u.card * (volume k d)^3)^160 ≤
        (2^(3*(2*n)) * C * (Fintype.card I)^(2*n+2*n))^160 * (2^m)^(2*(2*n))) :
    ∃ n, 0 < n ∧ Count tag (2^m) n := by
  obtain ⟨n,hn,lo,hi⟩ := length_choice hm ha
  rw [← hv] at lo hi
  refine ⟨n,hn,?_⟩
  intro u hu
  have a := collision n hn lo u hu
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (upper k d)) _))
    (absorb (by positivity : 0 < 2*n) q hi (lower k d) a)

namespace Taylor

variable {F K : Type} [Field F] [Field K] (r : F[X] →+* K) (e : ℕ)

def spread : F[X] →+* K[X] :=
  eval₂RingHom (C.comp (r.comp C)) (C (r X) + X)

theorem on_X : spread r X = C (r X) + X := by simp [spread]

theorem constant (x : F) : spread r (C x) = C (r (C x)) := by simp [spread]

theorem below_X (P : F[X]) : (spread r P).eval 0 = r P := by
  have w : (evalRingHom (0 : K)).comp (spread r) = r := by
    ext x
    · simp [constant]
    simp [on_X]
  exact DFunLike.congr_fun w P

theorem vanish (P : F[X]) : X ∣ spread r P ↔ r P = 0 := by
  rw [← below_X r P,X_dvd_iff,coeff_zero_eq_eval_zero]

theorem simple [CharP K 2] {n : ℕ} (hn : 1 ≤ n) (p : F[X])
    (hx : r X ^ (2^n) = r X) (h : p ∣ X^(2^n)-X) : ¬X^2 ∣ spread r p := by
  intro b
  have u := b.trans (map_dvd (spread r) h)
  rw [map_sub,map_pow,on_X,add_pow_char_pow,← map_pow,hx,add_sub_add_left_eq_sub] at u
  have d : 2 ≤ (2:ℕ)^n := Nat.le_self_pow (by omega : n ≠ 0) _
  have k : (X : K[X])^2 ∣ X := (dvd_sub_right (pow_dvd_pow _ d)).mp u
  have v := degree_le_of_dvd k X_ne_zero
  simp at v

theorem strip (p : F[X]) (hp : r p = 0) (hs : ¬X^2 ∣ spread r p)
    (a : F[X]) (d : ℕ) (h : X^(d+1) ∣ spread r (p*a)) : X^d ∣ spread r a := by
  obtain ⟨u,hu⟩ := (vanish r p).mpr hp
  have cop : IsCoprime X u := by
    apply (prime_X.irreducible.coprime_iff_not_dvd.mpr)
    intro k
    exact hs (by rw [hu,sq]; exact mul_dvd_mul_left _ k)
  rw [map_mul,hu,pow_succ',mul_assoc,mul_dvd_mul_iff_left X_ne_zero] at h
  exact cop.pow_left.dvd_of_dvd_mul_left h

def evalJet : F[X] →+* A K e := (put K e).comp (spread r)

theorem eval_zero (P : F[X]) : evalJet r e P = 0 ↔ X^e ∣ spread r P :=
  AdjoinRoot.mk_eq_zero

theorem coherent {d : ℕ} (h : d ≤ e) (P : F[X]) :
    cut K h (evalJet r e P) = evalJet r d P := rfl

def constants (K : Type) [Field K] (e : ℕ) : K →+* A K e := (put K e).comp C

theorem short_eval (h : e ≤ 1) (P : F[X]) :
    evalJet r e P = constants K e (r P) := by
  change put K e (spread r P) = put K e (C (r P))
  rw [← sub_eq_zero,← map_sub,AdjoinRoot.mk_eq_zero]
  apply (pow_dvd_pow _ h).trans
  rw [pow_one,X_dvd_iff,coeff_sub,coeff_C_zero,coeff_zero_eq_eval_zero,below_X,sub_self]

theorem invertible (P : F[X]) (h : r P ≠ 0) : IsUnit (evalJet r e P) := by
  by_cases u : e = 0
  · apply isUnit_iff_dvd_one.mpr
    rw [u]
    have k := nil K 0
    rw [pow_zero] at k
    rw [k]; exact dvd_zero _
  apply LocalRing.unit
  rw [← pow_one (τ K e)]
  change ¬τ K e ^ 1 ∣ put K e (spread r P)
  rw [divisibility (Nat.pos_of_ne_zero u),pow_one,vanish]
  exact h

def point (K : Type) [Field K] : A K 1 →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by simp)

theorem point_put (P : K[X]) : point K (put K 1 P) = P.eval 0 := by
  rw [point,AdjoinRoot.lift_mk]
  rfl

theorem right_inverse (x : A K 1) : constants K 1 (point K x) = x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [point_put]
  change put K 1 (C (P.eval 0)) = put K 1 P
  rw [← sub_eq_zero,← map_sub,AdjoinRoot.mk_eq_zero,pow_one,X_dvd_iff,coeff_sub,coeff_C_zero,
    coeff_zero_eq_eval_zero,sub_self]

theorem on_constants (K : Type) [Field K] {e : ℕ} (h : e ≤ 1) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n:=Fin 2) (constants K e)) := by
  intro M
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · have u : Subsingleton (A K 0) := subsingleton_of_zero_eq_one
      ((pow_zero (τ K 0)).symm.trans (nil K 0)).symm
    exact ⟨1,by ext; apply Subsingleton.elim⟩
  exact ⟨Matrix.SpecialLinearGroup.map (point K) M,by ext i j; exact right_inverse (M i j)⟩

end Taylor

section
variable {G : Type} [Group G] [Fintype G]

theorem change_origin {tag : I → G} {Q : ℕ} (h : Mixes tag Q) (z : G) :
    Mixes (fun i => tag i * z) Q := by
  intro v m
  have a : walk (fun i => tag i * z) v = walk tag (v ∘ Equiv.mulRight z) := by
    ext x
    simp [walk_apply,mul_assoc]
  rw [a]
  have b := h (v ∘ Equiv.mulRight z) ((Equiv.sum_comp (Equiv.mulRight z) v).trans m)
  have g : energy (v ∘ Equiv.mulRight z) = energy v :=
    Equiv.sum_comp (Equiv.mulRight z) (fun x => v x * v x)
  rwa [g] at b

end

namespace Return
open Taylor Geometry Geometry.Walk

variable {F : Type} [Field F] [CharP F 2] [Fintype F] [Four F]

omit [Four F] [Fintype F] in
theorem simple (P : Place F) : ¬X^2 ∣ spread P.red P.p := by
  have nz : 1 ≤ P.d+P.d := by have := P.pos; omega
  have fixed : P.red X ^ (2^(P.d+P.d)) = P.red X := by
    rw [← P.card]
    exact FiniteField.pow_card _
  apply Taylor.simple P.red nz P.p fixed
  apply P.kernel
  · rw [map_sub,map_pow,bar_X]
  rw [map_sub,map_pow,fixed,sub_self]

theorem both (P : Place F) (d : ℕ) {a : F[X]} (h : X^d ∣ spread P.red a)
    (g : X^d ∣ spread P.red (bar a)) : P.p^d ∣ a := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have z (b : F[X]) (u : X^(d+1) ∣ spread P.red b) : P.red b = 0 :=
      (vanish P.red b).mp ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans u)
    obtain ⟨b,rfl⟩ := P.both (z _ h) (z _ g)
    rw [map_mul,P.fixed] at g
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (strip _ _ P.root (simple P) _ _ h)
      (strip _ _ P.root (simple P) _ _ g))

theorem vanishes (P : Place F) (d : ℕ) {a c : F[X]}
    (e : (evalJet P.red d).mapMatrix (mat a c) = 0) :
    P.p^d ∣ a ∧ P.p^d ∣ c := by
  have h (i j : Fin 2) : evalJet P.red d (mat a c i j) = 0 :=
    congrArg (fun M : Geometry.Two (A P.k d) => M i j) e
  have f : evalJet P.red d (X * bar c) = 0 := h 1 0
  rw [map_mul] at f
  have g := (invertible _ d X P.x_ne).mul_left_cancel (f.trans (mul_zero _).symm)
  exact ⟨both P d ((Taylor.eval_zero ..).mp (h 0 0)) ((Taylor.eval_zero ..).mp (h 1 1)),
    both P d ((Taylor.eval_zero ..).mp (h 0 1)) ((Taylor.eval_zero ..).mp g)⟩

omit [Four F] [Fintype F] in
theorem disjoint (P Q : Place F) (h : P.p ≠ Q.p) : IsCoprime P.p Q.p := by
  let n := Fintype.card P.k - 2
  have k : n+1 = Fintype.card P.k-1 := by
    have : 1 < Fintype.card P.k := Fintype.one_lt_card
    unfold n; omega
  have a : P.red (Q.p^(n+1)-1) = 0 := by
    rw [map_sub,map_pow,k,FiniteField.pow_card_sub_one_eq_one _ (P.apart Q h),map_one,sub_self]
  obtain ⟨t,ht⟩ := P.kernel _ (by simp only [map_sub,map_pow,Q.fixed,map_one]) a
  refine ⟨-t,Q.p^n,?_⟩
  rw [neg_mul,mul_comm t,← ht,← pow_succ]
  abel

variable {D : Type} {S : Type} [Fintype S] (s : S → Place F) (d : S → ℕ)

def V := ∏ j, (s j).p ^ d j
def height := ∑ j, (s j).width * d j
abbrev fields (j : S) := (s j).k

omit [Four F] [Fintype F] in
theorem size_eq : volume (fields s) d = 2^(height s d) := by
  simp only [volume,fields,LocalRing.cardinal]
  simp only [Nat.card_eq_fintype_card,Place.card,height,
    Place.width,← pow_mul,Finset.prod_pow_eq_pow_sum]

omit [Four F] [Fintype F] in
theorem fixed : bar (V s d) = V s d := by simp [V,Place.fixed]

omit [Four F] [Fintype F] in
theorem degree : (V s d).degree = ↑(height s d) := by
  simp only [V,degree_prod,degree_pow,Place.deg,height,Place.width,Nat.cast_sum,Nat.cast_mul,
    nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

omit [Four F] [Fintype F] in
theorem collect (dist : Function.Injective fun j => (s j).p) {a : F[X]}
    (h : ∀ j, (s j).p ^ d j ∣ a) : V s d ∣ a := by
  apply Fintype.prod_dvd_of_coprime _ h
  exact fun i j e => (disjoint (s i) (s j) (mt (@dist i j) e)).pow

omit [Four F] [Fintype F] in
theorem twice {q a c : F[X]} (fq : bar q = q) (co : IsCoprime (V s d) q)
    (h : (mat a c).det = q^2) (ha : V s d ∣ a-q) (hc : V s d ∣ c) :
    V s d ^ 2 ∣ tr a := by
  have fc {u : F[X]} (hu : V s d ∣ u) : V s d ∣ bar u := by
    simpa only [fixed] using _root_.map_dvd bar hu
  apply co.pow_left.dvd_of_dvd_mul_left
  rw [← subtract_det fq h,mat_det,sq]
  exact dvd_add (mul_dvd_mul ha (fc ha)) (dvd_mul_of_dvd_right (mul_dvd_mul hc (fc hc)) _)

end Return

/-! Move the chart through the entire alternating product. -/
namespace Transport
open Geometry.Alphabet Geometry.Walk

variable {D R S : Type} [CommRing R] [CommRing S] (P : Geometry.Alphabet D R) {i : D}
  (r : R →+* S)

def frame (u : S) : JetGroup.Two S := !![u,0;0,1]

theorem frame_mul (x y : S) : frame x * frame y = frame (x*y) := by simp [frame]
theorem frame_one : frame (1 : S) = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [frame]

theorem smul (x : R) (M : JetGroup.Two R) :
    r.mapMatrix (x • M) = r x • r.mapMatrix M := by
  ext j k
  exact map_mul r x (M j k)

variable (h : IsUnit (r (P.p i)))

def tag (h : IsUnit (r (P.p i))) (a : P.Letter i) : Special S :=
  ⟨r.mapMatrix a.val * frame (↑h.unit⁻¹ : S),by
    rw [Matrix.det_mul,← RingHom.map_det,det_letter]
    simp only [frame,Matrix.det_fin_two_of,mul_one,zero_mul,sub_zero]
    exact h.unit.val_inv⟩

theorem mate (a : P.Letter i) :
    r.mapMatrix (P.back a).val = r (P.p i) •
      (frame (↑h.unit⁻¹ : S) * ((tag P r h a)⁻¹).val) := by
  have p : r.mapMatrix (P.back a).val * (tag P r h a).val =
      r (P.p i) • frame (↑h.unit⁻¹ : S) := by
    change r.mapMatrix (P.back a).val * (r.mapMatrix a.val * _) = _
    rw [← Matrix.mul_assoc,← map_mul,back_left,smul,map_one,Matrix.smul_mul,Matrix.one_mul]
  have q : (tag P r h a).val * ((tag P r h a)⁻¹).val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel]; rfl
  exact calc
    _ = (r.mapMatrix (P.back a).val * (tag P r h a).val) * ((tag P r h a)⁻¹).val := by
      rw [Matrix.mul_assoc,q,Matrix.mul_one]
    _ = _ := by rw [p,Matrix.smul_mul]

def expand : List (P.Letter i × P.Letter i) → List (P.Letter i)
  | [] => []
  | (a,b)::l => P.back a :: b :: expand l

theorem expand_length (l : List (P.Letter i × P.Letter i)) :
    (expand P l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp only [expand,List.length_cons,ih]
    omega

theorem expand_inj : Function.Injective (expand P (i:=i)) := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp [expand] at *
  | cons a l ih =>
    cases b with
    | nil => simp [expand] at h
    | cons b t =>
      obtain ⟨x,y⟩ := a
      obtain ⟨u,v⟩ := b
      simp only [expand,List.cons.injEq] at h
      obtain ⟨r,s,p⟩ := h
      have e := congrArg P.back r
      simp only [back_back] at e
      rw [e,s,ih p]

theorem alternating (l : List (P.Letter i × P.Letter i)) :
    r.mapMatrix (P.word (expand P l)) * frame (↑h.unit⁻¹ : S) =
    r (P.p i)^l.length •
      (frame (↑h.unit⁻¹ : S) * (l.map (pair (tag P r h))).prod.val) := by
  induction l with
  | nil => simp [expand]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    rw [expand,word_cons,word_cons,map_mul,map_mul,Matrix.mul_assoc,Matrix.mul_assoc,ih,
      Matrix.mul_smul,← Matrix.mul_assoc]
    change r.mapMatrix (P.back a).val *
        (r (P.p i)^l.length • ((tag P r h b).val * _)) = _
    rw [Matrix.mul_smul,mate P r h,Matrix.smul_mul,smul_smul,List.length_cons,pow_succ,
      List.map_cons,List.prod_cons,pair,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc]

theorem returned (l : List (P.Letter i × P.Letter i))
    (u : (l.map (pair (tag P r h))).prod = 1) :
    r.mapMatrix (P.word (expand P l)) = r (P.p i)^l.length • (1 : JetGroup.Two S) := by
  have a := alternating P r h l
  rw [u,Matrix.SpecialLinearGroup.coe_one,Matrix.mul_one] at a
  have k := congrArg (fun M => M * frame (r (P.p i))) a
  rwa [Matrix.mul_assoc,Matrix.smul_mul,frame_mul,
    show (↑h.unit⁻¹ : S)*r (P.p i) = 1 from h.unit.inv_val,frame_one,Matrix.mul_one] at k

theorem pop [DecidableEq (P.Letter i)] (l : List (P.Letter i)) :
    P.word l = (P.p i)^(Stack.record P.back l).erased.length •
      P.word (Stack.record P.back l).out := by
  induction l with
  | nil => simp [Stack.record]
  | cons a l ih =>
    rw [Stack.record,word_cons,ih,Matrix.mul_smul]
    split
    next e =>
      obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp e
      simp only [Stack.pop,hv,List.tail_cons,List.length_cons,pow_succ,word_cons,
        ← Matrix.mul_assoc,back_right,Matrix.smul_mul,Matrix.one_mul,smul_smul]
    · rfl

include h in
theorem reduce [DecidableEq (P.Letter i)] {l : List (P.Letter i)}
    {L t : ℕ} (len : l.length = L+L)
    (ret : r.mapMatrix (P.word l) = r (P.p i)^L • (1 : JetGroup.Two S))
    (short : (Stack.record P.back l).out.length = t+t) :
    r.mapMatrix (P.word (Stack.record P.back l).out) = r (P.p i)^t • (1 : JetGroup.Two S) := by
  have a := (Stack.size P.back l).2
  have b : L = (Stack.record P.back l).erased.length + t := by omega
  rw [pop P l,smul,map_pow,b,pow_add,mul_smul] at ret
  ext j k
  exact (h.pow _).mul_left_cancel (congrArg (fun M : JetGroup.Two S => M j k) ret)

end Transport

namespace Return
open Taylor Geometry Geometry.Walk

variable {F : Type} [Field F] [CharP F 2] [Fintype F] [Four F]
  {D S : Type} [Fintype S] (w : D → Place F)
  (inj : Function.Injective fun i => (w i).p) (s : S → Place F) (d : S → ℕ)
  (sep : ∀ i j, (s j).p ≠ (w i).p)

def Back {i : D} (l : List ((alphabet w inj).Letter i)) (t : ℕ) : Prop :=
  ∀ j, (evalJet (s j).red (d j)).mapMatrix ((alphabet w inj).word l) =
    evalJet (s j).red (d j) (w i).p ^ t • (1 : Geometry.Two (A (s j).k (d j)))

omit [Fintype S] in
theorem vanish_at {i : D} {l : List ((alphabet w inj).Letter i)}
    {t : ℕ} (ret : Back w inj s d l t) {a c : F[X]}
    (e : (alphabet w inj).word l = mat a c) (j : S) :
    (s j).p^(d j) ∣ a - (w i).p ^ t ∧ (s j).p^(d j) ∣ c := by
  have fq : bar ((w i).p ^ t) = (w i).p ^ t := by rw [map_pow,(w i).fixed]
  apply vanishes
  conv_lhs => rw [← sub_zero c,mat_sub,scalar_mat fq,map_sub]
  rw [Transport.smul,map_pow,map_one,← e,ret j,sub_self]

include sep in
theorem shell (distinct : Function.Injective fun j => (s j).p)
    {i : D} {l : List ((alphabet w inj).Letter i)}
    {t : ℕ} (ht : 0 < t) (len : l.length = t+t) (hr : (alphabet w inj).Reduced l)
    (ret : Back w inj s d l t) :
    Shell ((w i).p^t) (V s d) (t*((w i).d+(w i).d)) (coordinates w inj l) := by
  let q := (w i).p^t
  have fq : bar q = q := by simp only [q,map_pow,Place.fixed]
  obtain ⟨⟨a,c,ha,hc,eq⟩,hn⟩ := good_word w inj l
  rw [eq,len,pow_add,← sq] at hn
  have deg : q.degree = ↑(t*((w i).d+(w i).d)) := by
    rw [show q = (w i).p^t from rfl,degree_pow,(w i).deg,nsmul_eq_mul,Nat.cast_mul]
  have dh := head_degree ha hc (d := t*((w i).d+(w i).d))
    (by rw [hn,sq,degree_mul,deg,Nat.cast_add])
  have e := vanish_at w inj s d ret eq
  have hv := collect s d distinct (fun j => (e j).1)
  have hw := collect s d distinct (fun j => (e j).2)
  rw [coordinates,eq]
  refine ⟨ha,dh,hc.trans_eq dh,hn,hv,twice s d fq
    (IsCoprime.prod_left fun j _ => (disjoint (s j) (w i) (sep i j)).pow) hn hv hw,?_⟩
  change tr a ≠ 0
  intro hz
  have ed := subtract_det fq hn
  rw [hz,mul_zero] at ed
  obtain ⟨h₁,h₂⟩ := det_zero ed
  apply (alphabet w inj).reduced_rank l hr
  rw [eq,sub_eq_zero.mp h₁,h₂,scalar_mat fq,Alphabet.at_smul]
  have hq : (alphabet w inj).red i q = 0 := by
    change (w i).red ((w i).p ^ t) = 0
    rw [map_pow,(w i).root,zero_pow ht.ne']
  rw [hq,zero_smul]

include sep in
theorem reduced (distinct : Function.Injective fun j => (s j).p)
    {i : D} {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (u : Finset (List ((alphabet w inj).Letter i)))
    (ok : ∀ l ∈ u, l.length = t+t ∧ (alphabet w inj).Reduced l ∧
        Back w inj s d l t) :
    (u.card * (JetWalk.volume (fields s) d)^3)^r ≤ (loss r)^r * ((w i).size ^ t)^(2*r+2) := by
  classical
  have hi : Set.InjOn (coordinates w inj (i := i)) (↑u) := by
    intro l hl l' hl' e
    apply (alphabet w inj).reduced_inj (ok _ hl).2.1 (ok _ hl').2.1
      ((ok _ hl).1.trans (ok _ hl').1.symm)
    rw [← reconstruct w inj l,← reconstruct w inj l',e]
  rw [size_eq,← Finset.card_image_of_injOn hi,Place.size,← pow_mul 2 (w i).width t,mul_comm (w i).width t]
  apply Shell.count (q := (w i).p^t) (degree s d) (fixed s d) _ hr
  intro b hb
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨len,red,ret⟩ := ok l hl
  exact shell w inj s d sep distinct ht len red ret


private theorem slice {Q B L t r u v : ℕ} (hQ : 0 < Q)
    (hr : 0 < r) (large : B^3 ≤ Q^L) (ht : t ≤ L)
    (hu : u ≤ (2^(L+L) * (Q+1)^(L-t)) * v)
    (hv : t = 0 → v ≤ 1)
    (hv' : 0 < t → (v * B^3)^r ≤ (loss r)^r * (Q^t)^(2*r+2)) :
    (u * B^3)^r ≤ (2^(L+L) * loss r * (Q+1)^(L+L))^r * Q^(2*L) := by
  have q : 0 < Q+1 := by omega
  have le : Q ≤ Q+1 := Nat.le_succ _
  have bound : ((Q+1)^(L-t) * (v * B^3))^r ≤
      (loss r * (Q+1)^(L+L))^r * Q^(2*L) := by
    rcases Nat.eq_zero_or_pos t with h|h
    · subst t
      rw [Nat.sub_zero]
      have e : v * B^3 ≤ loss r * (Q+1)^L :=
        Nat.mul_le_mul ((hv rfl).trans (loss_pos hr)) (large.trans (Nat.pow_le_pow_left le L))
      apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ e) _)
      rw [mul_left_comm,pow_add]
      exact Nat.le_mul_of_pos_right _ (pow_pos hQ _)
    have e : (Q^t)^(2*r+2) ≤ ((Q+1)^(t+t))^r * Q^(2*L) := by
      rw [pow_add,← pow_mul,← pow_mul,← pow_mul]
      have e' : t*(2*r) = (t+t)*r := by ring
      rw [e']
      exact Nat.mul_le_mul (Nat.pow_le_pow_left le _) (Nat.pow_le_pow_right hQ (by omega))
    rw [mul_pow]
    apply le_trans (Nat.mul_le_mul_left _ ((hv' h).trans (Nat.mul_le_mul_left _ e)))
    rw [← mul_assoc _ _ (Q^(2*L)),← mul_pow,← mul_assoc,← mul_pow,
      mul_left_comm _ (loss r),← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right q (by omega))) _)
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hu) _)
  rw [mul_assoc _ v,mul_assoc, mul_pow, mul_assoc (2^(L+L)),mul_pow (2^(L+L)),
    mul_assoc]
  exact Nat.mul_le_mul_left _ bound

include sep in
theorem all_returns (distinct : Function.Injective fun j => (s j).p)
    {i : D} {L r : ℕ} (hr : 0 < r) (large : (JetWalk.volume (fields s) d)^3 ≤ (w i).size^L)
    (u : Finset (List ((alphabet w inj).Letter i)))
    (ok : ∀ l ∈ u, l.length = L+L ∧ Back w inj s d l L) :
    (u.card * (JetWalk.volume (fields s) d)^3)^r ≤
      (2^(3*L) * loss r * ((w i).size+1)^(L+L))^r * (w i).size^(2*L) := by
  classical
  let P := alphabet w inj
  let A := P.Letter i
  let : Fintype A := Fintype.ofFinite _
  let out (l : List A) := (Stack.record P.back l).out
  let index (l : List A) := (out l).length / 2
  have he (l) (hl : l ∈ u) : index l ≤ L ∧ (out l).length = index l + index l := by
    have e := (Stack.size P.back l).2
    rw [(ok l hl).1] at e
    unfold index out
    omega
  have hQ : 0 < (w i).size := by unfold Place.size; positivity
  let cut (t : ℕ) := u.filter fun l => index l = t
  have b (t) (ht : t ≤ L) : ((cut t).card * (JetWalk.volume (fields s) d)^3)^r ≤
      (2^(L+L) * loss r * ((w i).size+1)^(L+L))^r * (w i).size^(2*L) := by
    have hy (l) (hl : l ∈ cut t) : l ∈ u ∧ (out l).length = t+t := by
      obtain ⟨hu,hi⟩ := Finset.mem_filter.mp hl
      exact ⟨hu,by rw [← hi]; exact (he l hu).2⟩
    let v := (cut t).image out
    have hv (y) (h : y ∈ v) : y.length = t+t ∧ P.Reduced y ∧ Back w inj s d y t := by
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
      refine ⟨(hy l hl).2,Stack.reduced _ _,?_⟩
      intro j
      have a : IsUnit (evalJet (s j).red (d j) (w i).p) :=
        invertible _ _ _ ((s j).apart _ (sep i j))
      exact Transport.reduce P _ a (ok l (hy l hl).1).1 ((ok l (hy l hl).1).2 j) (hy l hl).2
    apply slice (v := v.card) hQ hr large ht
    · apply Finset.card_le_mul_card_image
      intro y h
      have cA : Fintype.card A = (w i).size+1 :=
        (Fintype.card_eq_nat_card).trans (directions_card w inj i)
      rw [← cA]
      apply Stack.multiplicity (back := P.back) _ (L+L) (L-t) y
      · intro l hl
        obtain ⟨hu,hout⟩ := Finset.mem_filter.mp hl
        exact ⟨(ok l (hy _ hu).1).1,hout⟩
      rw [(hv y h).1]
      omega
    · intro hz
      apply Finset.card_le_one.mpr
      have z (y) (h : y ∈ v) : y = [] := List.length_eq_zero_iff.mp (by rw [(hv _ h).1,hz])
      exact fun a ha b hb => (z _ ha).trans (z _ hb).symm
    exact fun h => reduced w inj s d sep distinct h hr v hv
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image (Finset.range (L+1)) (fun j => (cut j).card)
    (by simp)
  have c : u.card ≤ 2^L * (cut t).card := by
    calc
      _ ≤ (cut t).card * (Finset.range (L+1)).card :=
        Finset.card_le_mul_card_image_of_maps_to (f := index)
          (fun l h => Finset.mem_range.mpr (Nat.lt_succ_of_le (he _ h).1)) _ hmax
      _ ≤ _ := by
        rw [Finset.card_range,mul_comm]
        exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ c) _)
  rw [mul_assoc,mul_pow]
  refine (Nat.mul_le_mul_left _ (b t (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))).trans ?_
  rw [← mul_assoc,← mul_pow,← mul_assoc,← mul_assoc,← pow_add,show L+(L+L) = 3*L by omega]

omit [Fintype F] [Four F] [Fintype S] in
theorem p_unit (i : D) (j : S) (h : (s j).p ≠ (w i).p) :
    IsUnit (evalJet (s j).red (d j) (w i).p) :=
  invertible _ _ _ ((s j).apart _ h)

def tag (sep : ∀ i j, (s j).p ≠ (w i).p) {i : D} (a : (alphabet w inj).Letter i) : Full (fields s) d := fun j =>
  Transport.tag (alphabet w inj) (evalJet (s j).red (d j)) (p_unit w s d i j (sep i j)) a

omit [Fintype S] in
theorem empty_pair {i : D} (l : List ((alphabet w inj).Letter i × (alphabet w inj).Letter i))
    (h : (l.map (pair (tag w inj s d sep))).prod = 1) :
    Back w inj s d (Transport.expand (alphabet w inj) l) l.length := by
  intro j
  apply Transport.returned _ _ (p_unit w s d i j (sep i j))
  have b (v : List ((alphabet w inj).Letter i × (alphabet w inj).Letter i)) :
      (v.map (pair (tag w inj s d sep))).prod j =
      (v.map (pair (Transport.tag (alphabet w inj) (evalJet (s j).red (d j))
        (p_unit w s d i j (sep i j))))).prod := by
    induction v with
    | nil => rfl
    | cons p v ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,Pi.mul_apply,ih]
      rfl
  rw [← b,h]
  rfl

theorem collision {i : D} [Fintype ((alphabet w inj).Letter i)]
    (distinct : Function.Injective fun j => (s j).p)
    (large : 6*(w i).width ≤ height s d)
    (q : JetWalk.threshold (loss 160) (Fintype.card S) ≤ (w i).size) :
    ∃ n, 0 < n ∧ Count (tag w inj s d sep (i:=i)) (w i).size n := by
  apply count_of (by have := (w i).pos; unfold Place.width; omega : 0 < (w i).width)
    large (size_eq s d) q
  intro n hn low u hu
  have c : Fintype.card ((alphabet w inj).Letter i) = (w i).size + 1 :=
    Fintype.card_eq_nat_card.trans (directions_card w inj i)
  rw [c,← Finset.card_image_of_injective u (Transport.expand_inj (alphabet w inj))]
  apply all_returns w inj s d sep distinct (by decide) low
  intro x hx
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
  have t : l.length = 2*n := (hu l hl).1.trans (two_mul _).symm
  exact ⟨by rw [Transport.expand_length,t,two_mul (2*n)],
    by rw [← t]; exact empty_pair w inj s d sep l (hu l hl).2⟩

end Return

namespace Transport
variable {D R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  (P : Geometry.Alphabet D R) {i : D} {r : R →+* S} {r' : R →+* T}
  (f : S →+* T)

theorem maps (h : IsUnit (r (P.p i))) (h' : IsUnit (r' (P.p i)))
    (e : ∀ x, f (r x) = r' x) (a : P.Letter i) :
    Matrix.SpecialLinearGroup.map f (tag P r h a) = tag P r' h' a := by
  have g : f (↑h.unit⁻¹ : S) = (↑h'.unit⁻¹ : T) := by
    apply h'.mul_left_cancel
    calc
      _ = f (r (P.p i)) * f (↑h.unit⁻¹ : S) := congrArg (· * f (↑h.unit⁻¹ : S)) (e _).symm
      _ = 1 := by rw [← map_mul,show r (P.p i) * (↑h.unit⁻¹ : S) = 1 from h.unit.val_inv,map_one]
      _ = _ := h'.unit.val_inv.symm
  apply Subtype.ext
  change f.mapMatrix (r.mapMatrix a.val * frame (↑h.unit⁻¹ : S)) =
    r'.mapMatrix a.val * frame (↑h'.unit⁻¹ : T)
  rw [map_mul]
  congr 1
  · ext j k
    exact e _
  ext j k
  fin_cases j <;> fin_cases k <;> simp [frame,g]

variable {L : Type} [Field L] (l : R →+* L) (u : IsUnit (l (P.p i)))
  {x : L}

def correct (u : IsUnit (l (P.p i))) (sq : x^2 = l (P.p i)) : Special L :=
  ⟨x • frame (↑u.unit⁻¹ : L),by
    rw [Matrix.det_smul,Fintype.card_fin,sq]
    simp only [frame,Matrix.det_fin_two_of,mul_one,zero_mul,sub_zero]
    exact u.unit.val_inv⟩

theorem adjusted (sq : x^2 = l (P.p i)) (ne : x ≠ 0) (a : P.Letter i)
    (y : Special L) (h : y.val = x⁻¹ • l.mapMatrix a.val) :
    tag P l u a = y * correct P l u sq := by
  apply Subtype.ext
  change l.mapMatrix a.val * frame _ = y.val * (x • frame _)
  rw [h,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ ne,one_smul]
end Transport

namespace Return
open Taylor Geometry Geometry.Walk
variable {F : Type} [Field F] [CharP F 2] [Fintype F] [Four F]
  {D S : Type} [Fintype S] [DecidableEq S] (w : D → Place F)
  (inj : Function.Injective fun i => (w i).p) (s : S → Place F)
  {d b : S → ℕ} (sep : ∀ i j, (s j).p ≠ (w i).p)

omit [Fintype S] [DecidableEq S] in
theorem commute {i : D} (h : b ≤ d) (a : (alphabet w inj).Letter i) :
    project (fields s) h (tag w inj s d sep a) = tag w inj s b sep a := by
  funext j
  exact Transport.maps (alphabet w inj) (cut (s j).k (h j))
    (r:=evalJet (s j).red (d j)) (r':=evalJet (s j).red (b j))
    (p_unit w s d i j (sep i j)) (p_unit w s b i j (sep i j))
    (Taylor.coherent _ _ (h j)) a

def constProj (d : S → ℕ) : Direct s →* Full (fields s) d where
  toFun M j := Matrix.SpecialLinearGroup.map (constants (s j).k (d j)) (M j)
  map_mul' _ _ := _root_.funext fun _ => map_mul _ _ _
  map_one' := _root_.funext fun _ => map_one _

omit [Four F] [Fintype F] [Fintype S] [DecidableEq S] in
theorem constOnto (h : ∀ j, d j ≤ 1) : Function.Surjective (constProj s d) :=
  fun y => ⟨fun i => (on_constants _ (h i) (y i)).choose,
    _root_.funext fun i => (on_constants _ (h i) (y i)).choose_spec⟩

def offset (sep : ∀ i j, (s j).p ≠ (w i).p) (i : D) : Direct s := fun j =>
  Transport.correct (alphabet w inj) (s j).red (i:=i)
    (isUnit_iff_ne_zero.mpr ((s j).apart _ (sep i j))) ((levels w inj s sep).sq i j)

omit [Fintype S] [DecidableEq S] in
theorem base_tag {i : D} (h : ∀ j, d j ≤ 1) (a : (alphabet w inj).Letter i) :
    tag w inj s d sep a = constProj s d ((show Direct s from (levels w inj s sep).tag a) * offset w inj s sep i) := by
  funext j
  let l := (s j).red
  have u : IsUnit (l ((alphabet w inj).p i)) := isUnit_iff_ne_zero.mpr ((s j).apart _ (sep i j))
  have c := Transport.maps (alphabet w inj) (constants (s j).k (d j)) (r:=l)
    (r':=evalJet l (d j)) u (p_unit w s d i j (sep i j)) (fun x => (short_eval _ _ (h j) x).symm) a
  rw [Transport.adjusted _ _ u ((levels w inj s sep).sq i j)
      ((levels w inj s sep).nz i j) a ((levels w inj s sep).tag a j) rfl] at c
  exact c.symm

theorem residue_mix {i : D} [Fintype ((alphabet w inj).Letter i)]
    [∀ j, Fintype (Norm.SL (s j).k)] (h : ∀ j, d j ≤ 1)
    (old : Mixes (G:=Direct s) ((levels w inj s sep).tag (i:=i)) (w i).size) :
    Mixes (tag w inj s d sep (i:=i)) (w i).size := by
  have q := pass _ (constOnto s h) _ (change_origin old (offset w inj s sep i))
  have e : tag w inj s d sep (i:=i) = fun a =>
      constProj s d ((show Direct s from (levels w inj s sep).tag a) * offset w inj s sep i) :=
    _root_.funext (base_tag w inj s sep h)
  rw [e]
  exact q

/-- A common degree threshold suffices even for unbounded stationary
depths. The spectral exponent is the same as for the simple places. -/
def cutoff (n : ℕ) := max (Walk.threshold 1024 n) (JetWalk.threshold (loss 160) n)

theorem joint {i : D} [Fintype ((alphabet w inj).Letter i)]
    (distinct : Function.Injective fun j => (s j).p)
    (degrees : ∀ j, (w i).width ≤ 2 * (s j).width)
    (deep : ∀ j, 1 < d j → 3*(w i).width ≤ (s j).width)
    (q : cutoff (Fintype.card S) ≤ (w i).size) :
    Mixes (tag w inj s d sep (i:=i)) (w i).size := by
  apply JetWalk.mixing
  intro a h
  simp only [commute w inj s sep h]
  by_cases small : ∀ j, a j ≤ 1
  · left
    let : ∀ j, Fintype (Norm.SL (s j).k) := fun j => Fintype.ofFinite _
    apply residue_mix w inj s sep small
    exact Walk.mixing w inj s sep distinct degrees ((le_max_left _ _).trans q)
  right
  apply collision w inj s a sep distinct _ ((le_max_right _ _).trans q)
  push Not at small
  obtain ⟨j,hj⟩ := small
  have m := Nat.mul_le_mul (deep j (hj.trans_le (h j))) (show 2 ≤ a j from hj)
  have n := Finset.single_le_sum (f:=fun j => (s j).width * a j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  exact le_trans (by omega) n

end Return

namespace Transport
open Geometry.Alphabet Geometry.Point Geometry.Chart.Place

variable {T : Type} [CommRing T]

theorem kill (u : Tˣ) : frame (↑u : T) * frame (↑u⁻¹ : T) = 1 := by
  simp [frame_mul,frame_one]

theorem cancel (u : Tˣ) : frame (↑u⁻¹ : T) * frame (↑u : T) = 1 := kill u⁻¹

def gauge (u : Tˣ) : Special T →* Special T where
  toFun M := ⟨frame u.val * M.val * frame (↑u⁻¹ : T),by
    rw [Matrix.det_mul,Matrix.det_mul,M.property,mul_one]
    simp [frame]⟩
  map_one' := by
    apply Subtype.ext
    change frame u.val * 1 * frame (↑u⁻¹ : T) = 1
    rw [Matrix.mul_one,kill]
  map_mul' M N := by
    apply Subtype.ext
    change frame u.val * (M.val * N.val) * frame (↑u⁻¹ : T) =
      frame u.val * M.val * frame (↑u⁻¹ : T) * (frame u.val * N.val * frame (↑u⁻¹ : T))
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (frame (↑u⁻¹ : T)) (frame (↑u : T)),cancel,Matrix.one_mul]

theorem gauge_onto (u : Tˣ) : Function.Surjective (gauge u) := by
  intro x
  refine ⟨gauge u⁻¹ x,?_⟩
  apply Subtype.ext
  change frame u.val * (frame (↑u⁻¹ : T) * x.val * frame (↑(u⁻¹)⁻¹ : T)) * frame (↑u⁻¹ : T) = x.val
  rw [inv_inv,← Matrix.mul_assoc,← Matrix.mul_assoc,kill,Matrix.one_mul,Matrix.mul_assoc,
    kill,Matrix.mul_one]

def shift (p : Tˣ) (b : Bool) : Special T :=
  if b then Rail.diagSL p.val_inv else 1

variable {D R : Type} [CommRing R] (P : Geometry.Alphabet D R)
  (r : R →+* T) (h : ∀ i, IsUnit (r (P.p i))) [Fintype D] [DecidableEq D] {i j : D}

def side (p : D → Tˣ) (t : D → Bool) (i : D) : Tˣ := if t i then p i else 1

def origin (p : D → Tˣ) (t : D → Bool) : Tˣ := ∏ i, side p t i

omit [Fintype D] in
theorem opposite (p : D → Tˣ) (t : D → Bool) (i : D) :
    side p t i * side p (toggle i t) i = p i := by
  cases g : t i <;> simp [toggle,side,g]

omit [Fintype D] in
theorem unchanged (p : D → Tˣ) (t : D → Bool) (f : i ≠ j) :
    side p (toggle i t) j = side p t j := by simp [toggle,side,f.symm]

theorem nextOrigin (p : D → Tˣ) (t : D → Bool) (i : D) :
    origin p (toggle i t) = (if t i then (p i)⁻¹ else p i) * origin p t := by
  have m : ∏ j ∈ Finset.univ.erase i, side p (toggle i t) j =
      ∏ j ∈ Finset.univ.erase i, side p t j :=
    Finset.prod_congr rfl fun j hj => unchanged _ _ (Finset.mem_erase.mp hj).1.symm
  unfold origin
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),m,
    ← Finset.mul_prod_erase Finset.univ (side p t) (Finset.mem_univ i)]
  cases g : t i <;> simp [side,toggle,g,div_eq_mul_inv,mul_comm]

theorem chart_factor (u p : Tˣ) (b : Bool) :
    frame (↑p⁻¹ : T) * frame (↑u⁻¹ : T) * (shift p b).val =
      (↑(if b then p else 1)⁻¹ : T) • frame (↑((if b then p⁻¹ else p)*u)⁻¹ : T) := by
  cases b
  · simp [shift,frame_mul,mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift,Rail.diagSL,frame,mul_comm,mul_assoc]

def factors (h : ∀ i, IsUnit (r (P.p i))) (i : D) : Tˣ := (h i).unit

def step (h : ∀ i, IsUnit (r (P.p i))) (t : D → Bool) (a : P.Letter i) : Special T :=
  gauge (origin (factors P r h) t) (tag P r (h i) a) * shift (factors P r h i) (t i)

theorem formula (t : D → Bool) (a : P.Letter i) :
    (step P r h t a).val =
      frame (origin (factors P r h) t).val *
        ((↑(side (factors P r h) t i)⁻¹ : T) • r.mapMatrix a.val) *
        frame (↑(origin (factors P r h) (toggle i t))⁻¹ : T) := by
  let p := factors P r h
  let u := origin p t
  change frame u.val * (r.mapMatrix a.val * frame (↑(p i)⁻¹ : T)) * frame (↑u⁻¹ : T) *
      (shift (p i) (t i)).val =
    frame u.val * ((↑(side p t i)⁻¹ : T) • r.mapMatrix a.val) *
      frame (↑(origin p (toggle i t))⁻¹ : T)
  rw [nextOrigin,Matrix.mul_assoc (frame u.val) _ (frame (↑u⁻¹ : T)),
    Matrix.mul_assoc (frame u.val),Matrix.mul_assoc (r.mapMatrix _),
    Matrix.mul_assoc (r.mapMatrix _),chart_factor]
  simp only [u,side,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]

theorem twice (t : D → Bool) (a : P.Letter i) (b : P.Letter j) :
    (step P r h t a * step P r h (toggle i t) b).val =
      frame (origin (factors P r h) t).val *
        ((↑(side (factors P r h) t i * side (factors P r h) (toggle i t) j)⁻¹ : T) •
          r.mapMatrix (a.val * b.val)) *
        frame (↑(origin (factors P r h) (toggle j (toggle i t)))⁻¹ : T) := by
  rw [Matrix.SpecialLinearGroup.coe_mul,formula,formula,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (frame _) (frame _),cancel,Matrix.mul_one]
  simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv,Units.val_mul,map_mul]
  rw [mul_comm]

theorem reverse (t : D → Bool) (a : P.Letter i) :
    step P r h t a * step P r h (toggle i t) (P.back a) = 1 := by
  apply Subtype.ext
  rw [twice,opposite,P.back_right,toggle_twice,smul,map_one,smul_smul]
  have u : (↑(factors P r h i)⁻¹ : T) * r (P.p i) = 1 := (h i).unit.inv_val
  rw [u,one_smul,Matrix.mul_one,kill]
  rfl

theorem square [IsDomain R] (t : D → Bool) (ne : i ≠ j) (a : P.Letter i) (b : P.Letter j) :
    step P r h t a * step P r h (toggle i t) (P.move a b) =
    step P r h t b * step P r h (toggle j t) (P.move b a) := by
  apply Subtype.ext
  rw [twice,twice,P.square ne,unchanged _ _ ne,unchanged _ _ ne.symm,
    mul_comm (side _ t i),toggle_comm i j]

end Transport

/-! One corner-dependent letter on a quotient of the full stationary
product. Transverse letters remain in the original line coordinates. -/
namespace Faces
open Geometry Geometry.Walk Taylor
open Geometry.Point

variable {F : Type} [Field F] [CharP F 2] [Fintype F] [Four F]
  {D S : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
  (w : D → Place F) (inj : Function.Injective fun i => (w i).p)
  (s : S → Place F) (d : S → ℕ)
  (sep : ∀ i j, (s j).p ≠ (w i).p)
  {i j : D} {G : Type} [Group G] (π : Full (Return.fields s) d →* G)

local notation "P₀" => alphabet w inj
local notation "M₀" => Full (Return.fields s) d

omit [DecidableEq S] [Fintype S] [Fintype D] [DecidableEq D] in
theorem prime (sep : ∀ i j, (s j).p ≠ (w i).p) (j : S) (i : D) :
    IsUnit (evalJet (s j).red (d j) ((alphabet w inj).p i)) :=
  Return.p_unit w s d i j (sep i j)

def letter (sep : ∀ i j, (s j).p ≠ (w i).p) (t : D → Bool) (a : (P₀).Letter i) : G :=
  π (fun j => Transport.step P₀ (evalJet (s j).red (d j)) (prime w inj s d sep j) t a)

omit [Fintype S] [DecidableEq S] in
theorem back (t : D → Bool) (a : (P₀).Letter i) :
    letter w inj s d π sep t a * letter w inj s d π sep (toggle i t) ((P₀).back a) = 1 := by
  unfold letter
  rw [← map_mul]
  apply (congrArg π _).trans (map_one π)
  exact _root_.funext fun j => Transport.reverse _ _ _ _ _

omit [Fintype S] [DecidableEq S] in
theorem square (t : D → Bool) (h : i ≠ j) (a : (P₀).Letter i) (b : (P₀).Letter j) :
    letter w inj s d π sep t a * letter w inj s d π sep (toggle i t) ((P₀).move a b) =
    letter w inj s d π sep t b * letter w inj s d π sep (toggle j t) ((P₀).move b a) := by
  unfold letter
  rw [← map_mul,← map_mul]
  exact congrArg π (_root_.funext fun k => Transport.square P₀
    (evalJet (s k).red (d k)) (prime w inj s d sep k) t h a b)

def start (sep : ∀ i j, (s j).p ≠ (w i).p) (t : D → Bool) (j : S) :=
  Transport.origin (Transport.factors P₀ _ (prime w inj s d sep j)) t

def change (sep : ∀ i j, (s j).p ≠ (w i).p) (t : D → Bool) : M₀ →* G :=
  π.comp (MonoidHom.pi fun j =>
    (Transport.gauge (start w inj s d sep t j)).comp
      (Pi.evalMonoidHom (fun j => Special (A (s j).k (d j))) j))

def offset (sep : ∀ i j, (s j).p ≠ (w i).p) (t : D → Bool) (i : D) : G :=
  π (fun j => Transport.shift (prime w inj s d sep j i).unit (t i))

omit [Fintype S] [DecidableEq S] [DecidableEq D] in
theorem change_onto (sur : Function.Surjective π) (t : D → Bool) :
    Function.Surjective (change w inj s d π sep t) := by
  intro x
  obtain ⟨g,rfl⟩ := sur x
  let a (j : S) := Transport.gauge_onto (start w inj s d sep t j) (g j)
  exact ⟨fun j => (a j).choose,congrArg π (_root_.funext fun j => (a j).choose_spec)⟩

omit [Fintype S] [DecidableEq S] [DecidableEq D] in
theorem linear (t : D → Bool) (a : (P₀).Letter i) :
    letter w inj s d π sep t a =
    change w inj s d π sep t (Return.tag w inj s d sep a) * offset w inj s d π sep t i := by
  unfold letter change offset
  rw [MonoidHom.comp_apply,← map_mul]
  rfl

omit [DecidableEq D] in
theorem full [Fintype G] [Fintype ((P₀).Letter i)]
    (sur : Function.Surjective π) (t : D → Bool)
    (distinct : Function.Injective fun j => (s j).p)
    (degrees : ∀ j, (w i).width ≤ 2*(s j).width)
    (deep : ∀ j, 1 < d j → 3*(w i).width ≤ (s j).width)
    (q : Return.cutoff (Fintype.card S) ≤ (w i).size) :
    Mixes (letter w inj s d π sep t (i:=i)) (w i).size := by
  have h := Return.joint w inj s sep distinct degrees deep q
  have a := pass _ (change_onto w inj s d sep π sur t) _ h
  have e := _root_.funext (linear w inj s d sep π (i:=i) t)
  rw [e]
  exact change_origin a _

variable (I : Set D)

abbrev Rows := ∀ j : I, Norm.SL (w j.val).k

abbrev joint_depth : S ⊕ I → ℕ := Sum.elim d (fun _ => 1)

abbrev Upstairs := Full (Return.fields (Walk.joint w s I)) (joint_depth d I)

def view (G : Type) : G × Rows w I ≃
    (G × (∀ j : I, (P₀).Letter j.val)) × (∀ j : I, Transverse.Extra P₀ j.val) where
  toFun x := ((x.1,fun j => (Transverse.read P₀ j.val (x.2 j)).1),fun j =>
    (Transverse.read P₀ j.val (x.2 j)).2)
  invFun z := (z.1.1,fun j => (Transverse.read P₀ j.val).symm (z.1.2 j,z.2 j))
  left_inv _ := Prod.ext rfl (_root_.funext fun j => (Transverse.read P₀ j.val).symm_apply_apply _)
  right_inv _ := Prod.ext
    (Prod.ext rfl (_root_.funext fun j =>
      congrArg Prod.fst ((Transverse.read P₀ j.val).apply_symm_apply _)))
    (_root_.funext fun j => congrArg Prod.snd ((Transverse.read P₀ j.val).apply_symm_apply _))

def trim (sep : ∀ i j, (s j).p ≠ (w i).p) (t : D → Bool) :
    Upstairs w s d I →* G × Rows w I where
  toFun x := (change w inj s d π sep t (fun j => x (.inl j)),
    fun j => Matrix.SpecialLinearGroup.map (point (w j.val).k) (x (.inr j)))
  map_one' := Prod.ext (map_one (change w inj s d π sep t))
    (_root_.funext fun j => map_one (Matrix.SpecialLinearGroup.map (point (w j.val).k)))
  map_mul' x y := Prod.ext (map_mul (change w inj s d π sep t) (fun j => x (.inl j)) (fun j => y (.inl j)))
    (_root_.funext fun j => map_mul (Matrix.SpecialLinearGroup.map (point (w j.val).k))
      (x (.inr j)) (y (.inr j)))

theorem point_sur (K : Type) [Field K] :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n:=Fin 2) (point K)) := by
  intro x
  refine ⟨Matrix.SpecialLinearGroup.map (constants K 1) x,?_⟩
  ext j l
  change point K (put K 1 (C (x j l))) = x j l
  rw [point_put,eval_C]

omit [Fintype S] [DecidableEq S] [DecidableEq D] in
theorem trim_sur (sur : Function.Surjective π) (t : D → Bool) :
    Function.Surjective (trim w inj s d π I sep t) := by
  rintro ⟨g,x⟩
  obtain ⟨y,rfl⟩ := change_onto w inj s d sep π sur t g
  let lift (j : I) := point_sur (w j.val).k (x j)
  refine ⟨fun l => match l with
    | .inl j => y j
    | .inr j => (lift j).choose,?_⟩
  exact Prod.ext rfl (_root_.funext fun j => (lift j).choose_spec)

def mixed (sep : ∀ i j, (s j).p ≠ (w i).p) (hi : i ∉ I) (a : (P₀).Letter i) :
    Upstairs w s d I :=
  Return.tag (one_axis (w i)) (one_inj _) (Walk.joint w s I) (joint_depth d I)
    (fun _ j => crossed w s I hi j sep inj) (i:=()) a

def extra (sep : ∀ i j, (s j).p ≠ (w i).p) (hi : i ∉ I) : Rows w I := fun j =>
  Return.offset (one_axis (w i)) (one_inj _) (Walk.joint w s I)
    (fun _ j => crossed w s I hi j sep inj) () (.inr j)

omit [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D] in
theorem read (hi : i ∉ I) (a : (P₀).Letter i) (l : I) :
    Matrix.SpecialLinearGroup.map (point (w l.val).k) (mixed w inj s d I sep hi a (.inr l)) =
      (show Norm.SL (w l.val).k from joint_tag w inj s sep I hi a (.inr l)) * extra w inj s I sep hi l := by
  let R := alphabet (one_axis (w i)) (one_inj _)
  let T := joint_levels w inj s sep I hi
  let j : S ⊕ I := .inr l
  let v := (w l.val).red
  have u : IsUnit (v (R.p ())) := isUnit_iff_ne_zero.mpr
    ((w l.val).apart _ (crossed w s I hi j sep inj))
  have r : IsUnit (evalJet v 1 (R.p ())) := invertible _ _ _
    ((w l.val).apart _ (crossed w s I hi j sep inj))
  have p := Transport.maps R (point (w l.val).k) (i:=()) (r:=evalJet v 1) (r':=v) r u
    (fun b => (point_put (spread v b)).trans (below_X v b)) a
  exact p.trans (Transport.adjusted R v u (T.sq () j) (T.nz () j) a (T.tag (i:=()) a j) rfl)

def shift (sep : ∀ i j, (s j).p ≠ (w i).p) (hi : i ∉ I) (t : D → Bool) : G × Rows w I :=
  (offset w inj s d π sep t i,(extra w inj s I sep hi)⁻¹)

def charted (sep : ∀ i j, (s j).p ≠ (w i).p) (hi : i ∉ I) (t : D → Bool) (a : (P₀).Letter i) :
    G × Rows w I :=
  (letter w inj s d π sep t a,fun j => joint_tag w inj s sep I hi a (.inr j))

omit [Fintype S] [DecidableEq S] [DecidableEq D] in
theorem trim_mixed (hi : i ∉ I) (t : D → Bool) (a : (P₀).Letter i) :
    trim w inj s d π I sep t (mixed w inj s d I sep hi a) * shift w inj s d π I sep hi t =
      charted w inj s d π I sep hi t a := by
  apply Prod.ext
  · exact (linear w inj s d sep π t a).symm
  funext j
  exact (congrArg (· * (extra w inj s I sep hi j)⁻¹) (read w inj s d sep I hi a j)).trans
    (mul_inv_cancel_right _ _)

abbrev State (G : Type) := G × (∀ j : I, (P₀).Letter j.val)

def step (sep : ∀ i j, (s j).p ≠ (w i).p) (t : D → Bool) (a : (P₀).Letter i)
    (x : State w inj I G) : State w inj I G :=
  (x.1 * letter w inj s d π sep t a,fun j => (P₀).move a (x.2 j))

omit [Fintype S] [DecidableEq S] [DecidableEq D] in
theorem through (hi : i ∉ I) (t : D → Bool) (a : (P₀).Letter i) (x : G × Rows w I) :
    (view w inj I G (x * charted w inj s d π I sep hi t a)).1 =
      step w inj s d π I sep t a (view w inj I G x).1 := by
  apply Prod.ext
  · rfl
  funext j
  let T := joint_levels w inj s sep I hi
  have ne : i ≠ j.val := by rintro rfl; exact hi j.property
  exact Transverse.multiplied P₀ j.val ne a (x.2 j)
    (T.tag (i:=()) a (.inr j)) (T.root () (.inr j)) (T.nz _ _) rfl

/- Contraction on each layer of the lifted incidence walk, including
the transverse letters. No dependence on the stationary exponents. -/
omit [DecidableEq D] in
theorem transverse [Fintype I] [Fintype G] [Fintype ((P₀).Letter i)]
    [Fintype (State w inj I G)]
    (sur : Function.Surjective π) (hi : i ∉ I) (t : D → Bool)
    (distinct : Function.Injective fun j => (s j).p)
    (degrees : ∀ j, (w i).width ≤ 2*(s j).width)
    (deep : ∀ j, 1 < d j → 3*(w i).width ≤ (s j).width)
    (across : ∀ j : I, (w i).width ≤ 2*(w j.val).width)
    (q : Return.cutoff (Fintype.card S + Fintype.card I) ≤ (w i).size) :
    Contracts (step w inj s d π I sep t (i:=i)) (w i).size := by
  classical
  let r := Walk.joint w s I
  let : ∀ j : I, Fintype (Norm.SL (w j.val).k) := fun _ => Fintype.ofFinite _
  let : ∀ j, Fintype ((alphabet w inj).k j) := fun j => (w j).finite
  let : Fintype ((alphabet (one_axis (w i)) (one_inj _)).Letter ()) :=
    inferInstanceAs (Fintype ((P₀).Letter i))
  have dj : ∀ j, (w i).width ≤ 2 * (r j).width := by
    rintro (j|j)
    · exact degrees j
    exact across j
  have wide : ∀ j, 1 < joint_depth d I j → 3*(w i).width ≤ (r j).width := by
    rintro (j|j)
    · exact deep j
    exact fun h => False.elim (Nat.lt_irrefl _ h)
  have q' : Return.cutoff (Fintype.card (S ⊕ I)) ≤ (w i).size := by
    rwa [Fintype.card_sum]
  have a : Mixes (mixed w inj s d I sep hi) (w i).size :=
    Return.joint (one_axis (w i)) (one_inj _) r (fun _ j => crossed w s I hi j sep inj)
      (i:=()) (joint_distinct w s I inj distinct sep) dj wide q'
  have b := pass _ (trim_sur w inj s d sep π I sur t) _ a
  have c := change_origin b (shift w inj s d π I sep hi t)
  rw [_root_.funext (trim_mixed w inj s d sep π I hi t)] at c
  exact c.quotient (view w inj I G) _ (through w inj s d sep π I hi t)

end Faces

/-! Residue of the very same projective group used for the two
routing coordinates. The constant section splits the left action. -/
namespace Cover
open LocalRing Taylor

variable (K : Type) [Field K] [CharP K 2] (e : ℕ) [NeZero e]

abbrev factor := Project (A K e)

def atZero : A K e →+* K := (point K).comp (cut K (show 1 ≤ e from NeZero.pos e))

omit [CharP K 2] in
theorem res_one (x : A K e) : atZero K e x = point K (cut K (NeZero.pos e) x) := rfl

omit [CharP K 2] in
theorem constant (x : K) : atZero K e (constants K e x) = x := by
  change point K (put K 1 (C x)) = x
  rw [point_put,eval_C]

def evaluation := Matrix.SpecialLinearGroup.map (n:=Fin 2) (atZero K e)

omit [CharP K 2] in
theorem kernel (M : Special (A K e)) :
    evaluation K e M = 1 ↔ M ∈ level (τ K e) 1 := by
  rw [← at_cut (show 1 ≤ e from NeZero.pos e)]
  have eq : evaluation K e M =
      Matrix.SpecialLinearGroup.map (point K) (drop K (NeZero.pos e) M) := rfl
  rw [eq]
  refine ⟨fun h => ?_,fun h => by rw [h,map_one]⟩
  rw [← (Matrix.SpecialLinearGroup.map (n:=Fin 2) (point K)).map_one] at h
  ext j k
  exact (Function.LeftInverse.injective (show Function.LeftInverse
    (constants K 1) (point K) from right_inverse)) (congrArg (fun M : Special K => M j k) h)

theorem descends : Subgroup.center (Special (A K e)) ≤ (evaluation K e).ker := by
  intro M h
  have p : proj _ M = proj _ 1 := (QuotientGroup.eq_one_iff _ |>.mpr h).trans (map_one _).symm
  obtain ⟨c,v,t⟩ := scalar_match M 1 p
  have z : atZero K e c = 1 := by
    have a : (atZero K e c)^2 = 1 := by rw [← map_pow,v,map_one]
    exact (sq_eq_one_iff.mp a).elim id (fun g => g.trans (CharTwo.neg_eq _))
  rw [MonoidHom.mem_ker,← (evaluation K e).map_one]
  ext j k
  change atZero K e (M j k) = atZero K e ((1 : Special (A K e)) j k)
  rw [t,map_mul,z,one_mul]

def residue : factor K e →* Special K :=
  QuotientGroup.lift _ (evaluation K e) (descends K e)

theorem residue_proj (M : Special (A K e)) :
    residue K e (proj _ M) = evaluation K e M := rfl

def embed : Special K →* factor K e :=
  (proj _).comp (Matrix.SpecialLinearGroup.map (constants K e))

theorem split (x : Special K) : residue K e (embed K e x) = x := by
  ext j k
  exact constant K e _

theorem onto : Function.Surjective (residue K e) := Function.RightInverse.surjective (split K e)

theorem exact_ker : (residue K e).ker = sub (τ K e) 1 := by
  ext x
  constructor
  · obtain ⟨M,rfl⟩ := JetGroup.onto x
    intro h
    exact ⟨M,(kernel K e M).mp (MonoidHom.mem_ker.mp h),rfl⟩
  rintro ⟨M,h,rfl⟩
  exact MonoidHom.mem_ker.mpr ((kernel K e M).mpr h)

theorem disappears (x : factor K e) (hx : x ∈ sub (τ K e) 1) : residue K e x = 1 := by
  rw [← MonoidHom.mem_ker,exact_ker]
  exact hx

def chart : factor K e ≃ Special K × Kernel (τ K e) where
  toFun x := (residue K e x,⟨x * (embed K e (residue K e x))⁻¹, by
    rw [← exact_ker,MonoidHom.mem_ker,map_mul,map_inv,split,mul_inv_cancel]⟩)
  invFun y := y.2.val * embed K e y.1
  left_inv _ := inv_mul_cancel_right _ _
  right_inv := by
    rintro ⟨x,y⟩
    have a := disappears K e _ y.property
    have b : residue K e (y.val * embed K e x) = x := by rw [map_mul,a,one_mul,split]
    exact Prod.ext b (Subtype.ext (by dsimp; rw [b,mul_inv_cancel_right]))

theorem chart_left (z : Kernel (τ K e)) (x : factor K e) :
    chart K e (z.val * x) = ((chart K e x).1,z * (chart K e x).2) := by
  have a := disappears K e _ z.property
  apply Prod.ext
  · change residue K e (z.val*x) = residue K e x
    rw [map_mul,a,one_mul]
  apply Subtype.ext
  change z.val*x * (embed K e (residue K e (z.val*x)))⁻¹ =
    z.val*(x*(embed K e (residue K e x))⁻¹)
  rw [map_mul,a,one_mul,mul_assoc]


variable {F : Type} [Field F] [CharP F 2]

def basis (x : Geometry.Walk.Place F) : Binary x.k x.width := by
  let : Algebra (ZMod 2) x.k := ZMod.algebra _ _
  have h : Module.finrank (ZMod 2) x.k = x.width :=
    Nat.pow_right_injective (a:=2) (by decide)
      ((FiniteField.pow_finrank_eq_card 2 x.k).trans x.card)
  exact (Module.finBasisOfFinrankEq (ZMod 2) x.k h).equivFun.symm.toAddEquiv

variable (x y : Geometry.Walk.Place F) (g : ℕ) [NeZero g]

abbrev pair : Bool → Geometry.Walk.Place F
  | false => x
  | true => y

abbrev depths : Bool → ℕ
  | false => e
  | true => g

abbrev Group₂ := factor x.k e × factor y.k g
abbrev Base₂ := Special x.k × Special y.k
abbrev Deck₂ := Kernel (τ x.k e) × Kernel (τ y.k g)

def projection : Full (Return.fields (pair x y)) (depths e g) →* Group₂ e x y g :=
  ((proj _).comp (Pi.evalMonoidHom _ false)).prod ((proj _).comp (Pi.evalMonoidHom _ true))

omit [NeZero e] [NeZero g] in
theorem onto₂ : Function.Surjective (projection e x y g) := by
  rintro ⟨a,b⟩
  obtain ⟨M,rfl⟩ := JetGroup.onto a
  obtain ⟨N,rfl⟩ := JetGroup.onto b
  exact ⟨fun u => match u with
    | false => M
    | true => N,rfl⟩

def region : Group₂ e x y g ≃ Base₂ x y × Deck₂ e x y g :=
  (Equiv.prodCongr (chart x.k e) (chart y.k g)).trans (Equiv.prodProdProdComm _ _ _ _)

def translate : Deck₂ e x y g →* Group₂ e x y g :=
  (sub (τ x.k e) 1).subtype.prodMap (sub (τ y.k g) 1).subtype

theorem uniform (z : Deck₂ e x y g) (u : Group₂ e x y g) :
    region e x y g (translate e x y g z * u) =
      ((region e x y g u).1,z * (region e x y g u).2) := by
  change (((chart x.k e (z.1.val * u.1)).1,(chart y.k g (z.2.val*u.2)).1),
      (chart x.k e (z.1.val * u.1)).2,(chart y.k g (z.2.val*u.2)).2) = _
  rw [chart_left,chart_left]
  rfl

def base : Group₂ e x y g →* Base₂ x y :=
  (residue x.k e).prodMap (residue y.k g)

theorem sur : Function.Surjective (base e x y g) := by
  rintro ⟨u,v⟩
  exact ⟨(embed x.k e u,embed y.k g v),Prod.ext (split x.k e u) (split y.k g v)⟩

theorem at_base (z : Group₂ e x y g) :
    z ∈ (base e x y g).ker ↔ z.1 ∈ sub (τ x.k e) 1 ∧ z.2 ∈ sub (τ y.k g) 1 := by
  rw [← exact_ker,← exact_ker,MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact Prod.ext_iff

def kernel_region : (base e x y g).ker ≃ Deck₂ e x y g where
  toFun z := (⟨z.val.1,((at_base e x y g _).mp z.property).1⟩,
              ⟨z.val.2,((at_base e x y g _).mp z.property).2⟩)
  invFun z := ⟨(z.1.val,z.2.val),(at_base e x y g _).mpr ⟨z.1.property,z.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count :
    Nat.card (base e x y g).ker = size e x.width * size g y.width := by
  rw [Nat.card_congr (kernel_region e x y g),Nat.card_prod,
    Trunc.card e (basis x),Trunc.card g (basis y)]

theorem power : ∃ b, Nat.card (base e x y g).ker = 2^b := by
  rw [count,size,size,← pow_add]
  exact ⟨_,rfl⟩

theorem area :
    Nat.card (Group₂ e x y g) =
      Nat.card (Base₂ x y) * (size e x.width * size g y.width) := by
  rw [Nat.card_congr (region e x y g),Nat.card_prod,← Nat.card_congr (kernel_region e x y g),count]

end Cover

namespace Faces

theorem opposite {B G : Type} [Fintype B] [Group G] [Fintype G]
    {tag : B → G} {q : ℕ} (m : Mixes tag q) :
    Contracts (fun a x => (tag a)⁻¹ * x) q := by
  let e := (Equiv.inv G).trans (Equiv.prodPUnit G).symm
  exact m.quotient e _ (fun a x => mul_inv_rev x (tag a))

end Faces

namespace Transport
variable {D R T : Type} [CommRing R] [CommRing T] (P : Geometry.Alphabet D R)
  (r : R →+* T) (h : ∀ i, IsUnit (r (P.p i))) [Fintype D] {i : D}

theorem start (a : P.Letter i) :
    step P r h (fun _ => false) a = tag P r (h i) a := by
  have e : origin (factors P r h) (fun _ => false) = 1 := by simp [origin,side]
  rw [step,e,show shift (factors P r h i) false = 1 by rfl,mul_one]
  apply Subtype.ext
  change frame (↑(1:Tˣ) : T) * _ * frame (↑(1:Tˣ)⁻¹ : T) = _
  simp [frame_one]

/-- J2 for arbitrary determinant-one representatives of the projective
endpoints. Only a scalar whose square is one can occur. -/
theorem stationary (a : P.Letter i) (x y : Special T)
    (edge : proj _ y = proj _ x * proj _ (step P r h (fun _ => false) a)) :
    ∃ c : T, c^2 = 1 ∧
      r.mapMatrix (P.back a).val * (x⁻¹).val =
        (r (P.p i) * c) • (frame (↑(h i).unit⁻¹ : T) * (y⁻¹).val) := by
  rw [start,← map_mul] at edge
  have e : proj _ ((x * tag P r (h i) a)⁻¹) = proj _ (y⁻¹) := by rw [map_inv,map_inv,edge]
  obtain ⟨c,s,eq⟩ := scalar_match _ _ e
  have t : ((x * tag P r (h i) a)⁻¹).val = c • (y⁻¹).val := Matrix.ext eq
  refine ⟨c,s,?_⟩
  rw [mate P r (h i),Matrix.smul_mul,Matrix.mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,
    ← _root_.mul_inv_rev,t,Matrix.mul_smul,smul_smul]

end Transport

end FTQC.JetWalk

namespace FTQC.Geometry.Walk.Base
open FTQC.JetWalk
open Counting

variable {n M ν : ℕ} (B : Base n 2 M ν)

/-- All choices here are fixed before the two depths are given. -/
structure Stationary (B : Base n 2 M ν) where
  x : Place Coef
  y : Place Coef
  high : 3 * (∑ i, (B.w i).d) < x.d
  next : x.d < y.d
  big : Return.cutoff (2+n) ≤ 2^ν

namespace Stationary

theorem choose (big : Return.cutoff (2+n) ≤ 2^ν) : Nonempty B.Stationary := by
  let r := 3 * ∑ i, (B.w i).d
  obtain ⟨x,hx⟩ := Place.exists_d (F:=Coef) (r+1) (by omega)
  obtain ⟨y,hy⟩ := Place.exists_d (F:=Coef) (r+2) (by omega)
  exact ⟨⟨x,y,by rw [hx]; exact Nat.lt_succ_self _,by omega,big⟩⟩

theorem possible (n M ν : ℕ) (gap : 2*n ≤ M) (pos : 0 < ν)
    (big : Return.cutoff (2+n) ≤ 2^ν) : ∃ B : Base n 2 M ν, Nonempty B.Stationary := by
  obtain ⟨B⟩ := Base.make n 2 M ν gap pos ((le_max_left _ _).trans big)
  exact ⟨B,choose B big⟩

variable {B} (p : B.Stationary)
abbrev s := JetWalk.Cover.pair p.x p.y

theorem distinct : Function.Injective fun j => (p.s j).p := by
  have ne : p.x.p ≠ p.y.p := fun e => p.next.ne (Place.inj_degree e)
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (ne h)
  · exact False.elim (ne h.symm)
  · rfl

theorem height (j : Bool) : 3 * (∑ i, (B.w i).d) < (p.s j).d := by
  cases j
  · exact p.high
  exact p.high.trans p.next

theorem beyond (i : Fin n) (j : Bool) : 3 * (B.w i).d < (p.s j).d :=
  (Nat.mul_le_mul_left 3 (Finset.single_le_sum (f:=fun i => (B.w i).d)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans_lt (p.height j)

theorem apart (i : Fin n) (j : Bool) : (p.s j).p ≠ (B.w i).p := by
  intro h
  have u := p.beyond i j
  rw [Place.inj_degree h] at u
  omega

theorem wide (i : Fin n) (j : Bool) : 3*(B.w i).width ≤ (p.s j).width := by
  have := p.beyond i j
  unfold Place.width
  omega

theorem scale (i : Fin n) (j : Bool) : (B.w i).width ≤ 2*(p.s j).width := by
  have := p.wide i j
  omega

include p in
theorem ready (i : Fin n) {k : ℕ} (le : k ≤ 2+n) :
    Return.cutoff k ≤ (B.w i).size := by
  have z : ν ≤ (B.w i).d := by rw [B.spacing]; exact Nat.le_mul_of_pos_right _ (by omega)
  have u : ν ≤ (B.w i).width := z.trans (Nat.le_add_right _ _)
  refine le_trans ?_ (p.big.trans (Nat.pow_le_pow_right (by decide) u))
  exact max_le_max (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) le)) _) (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) le)) _)

variable (e g : ℕ)
abbrev Labels := JetWalk.Cover.Group₂ e p.x p.y g
abbrev π := JetWalk.Cover.projection e p.x p.y g
abbrev depth := JetWalk.Cover.depths e g

variable {i : Fin n}

def letter (t : Fin n → Bool) (a : B.model.Letter i) : p.Labels e g :=
  Faces.letter B.w B.unique p.s (depth e g) (p.π e g) p.apart t a

abbrev Side (I : Set (Fin n)) :=
  Faces.State B.w B.unique I (p.Labels e g)

def across (I : Set (Fin n)) (t : Fin n → Bool) (a : B.model.Letter i)
    (z : p.Side e g I) : p.Side e g I :=
  (z.1 * p.letter e g t a,fun j => B.model.move a (z.2 j))

theorem mixing [Fintype (p.Labels e g)] [Fintype (B.model.Letter i)]
    (t : Fin n → Bool) : Mixes (p.letter e g t (i:=i)) (B.w i).size := by
  let : Fintype ((alphabet B.w B.unique).Letter i) := inferInstanceAs (Fintype (B.model.Letter i))
  exact Faces.full B.w B.unique p.s (depth e g) p.apart (p.π e g)
    (JetWalk.Cover.onto₂ e p.x p.y g) t p.distinct (p.scale i) (fun j _ => p.wide i j)
    (p.ready i (by simp))

theorem right [Fintype (p.Labels e g)] [Fintype (B.model.Letter i)]
    (I : Set (Fin n)) [Fintype I] [Fintype (p.Side e g I)] (hi : i ∉ I)
    (t : Fin n → Bool) :
    Contracts (p.across e g I t (i:=i)) (B.w i).size := by
  let : Fintype ((alphabet B.w B.unique).Letter i) := inferInstanceAs (Fintype (B.model.Letter i))
  have h : Fintype.card I ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact Faces.transverse B.w B.unique p.s (depth e g) p.apart (p.π e g) I
    (JetWalk.Cover.onto₂ e p.x p.y g) hi t p.distinct (p.scale i) (fun j _ => p.wide i j)
    (fun j => B.comparable i j.val) (p.ready i (by simpa using Nat.add_le_add_left h 2))

def left (a : B.model.Letter i) : p.Labels e g := (p.letter e g (fun _ => false) a)⁻¹

theorem frozen [Fintype (p.Labels e g)] [Fintype (B.model.Letter i)] :
    Contracts (fun (a : B.model.Letter i) z => p.left e g a * z) (B.w i).size :=
  Faces.opposite (p.mixing e g (fun _ => false) (i:=i))

theorem commutes (a : B.model.Letter i) {j : Fin n} (b : B.model.Letter j)
    (t : Fin n → Bool) (z : p.Labels e g) :
    p.left e g a * (z * p.letter e g t b) = (p.left e g a * z) * p.letter e g t b :=
  (mul_assoc _ _ _).symm

open JetWalk.Taylor

def reduced (a : B.model.Letter i) : JetWalk.Cover.Base₂ p.x p.y :=
  (Transport.tag B.model p.x.red
    (isUnit_iff_ne_zero.mpr (p.x.apart _ (p.apart i false))) a,
   Transport.tag B.model p.y.red
    (isUnit_iff_ne_zero.mpr (p.y.apart _ (p.apart i true))) a)⁻¹

theorem reduces [NeZero e] [NeZero g] (a : B.model.Letter i) :
    JetWalk.Cover.base e p.x p.y g (p.left e g a) = p.reduced a := by
  rw [left,map_inv,reduced]
  apply congrArg Inv.inv
  apply Prod.ext
  · change JetWalk.Cover.residue p.x.k e
      (JetGroup.proj _ (Transport.step B.model (evalJet p.x.red e)
        (Faces.prime B.w B.unique p.s (depth e g) p.apart false) (fun _ => false) a)) = _
    erw [Transport.start B.model (evalJet p.x.red e) (Faces.prime B.w B.unique p.s (depth e g) p.apart false) a,JetWalk.Cover.residue_proj]
    exact Transport.maps B.model (JetWalk.Cover.atZero p.x.k e) (r:=evalJet p.x.red e) (r':=p.x.red) _ _
      (fun b => (point_put (spread p.x.red b)).trans (below_X p.x.red b)) a
  change JetWalk.Cover.residue p.y.k g
    (JetGroup.proj _ (Transport.step B.model (evalJet p.y.red g)
      (Faces.prime B.w B.unique p.s (depth e g) p.apart true) (fun _ => false) a)) = _
  erw [Transport.start B.model (evalJet p.y.red g) (Faces.prime B.w B.unique p.s (depth e g) p.apart true) a,JetWalk.Cover.residue_proj]
  exact Transport.maps B.model (JetWalk.Cover.atZero p.y.k g) (r:=evalJet p.y.red g) (r':=p.y.red) _ _
    (fun b => (point_put (spread p.y.red b)).trans (below_X p.y.red b)) a

end Stationary
end FTQC.Geometry.Walk.Base
