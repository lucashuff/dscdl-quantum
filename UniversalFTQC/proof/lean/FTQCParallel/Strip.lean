module

public import FTQCParallel.Morphism

/-! # Simultaneous cup tests on the suspended register

The same free row recovers the scalar section for every target.
Only the zero test will require solving for that section. The
physical maps act by products on the unprojected top arrays.
-/

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch
open Scalar Scalar.Cube Total
open scoped Classical BigOperators
variable {D Z K R J : Type} [DecidableEq D] [Fintype D] [Field K]

abbrev Strip (D Z K R J : Type) := Display (Option D) (R × Z) K J

theorem ends_delta (X : Data (Option D) (R × Z) K) (b : Bool) (u : R) :
    ends (Scalar.Cube.δ X) b u = Scalar.Cube.δ (ends X b u) := by
  funext I t z
  have h (i : D) (v : Bool) : Function.update (extend b t) (some i) v =
      extend b (Function.update t i v) := by
    funext j
    cases j with
    | none => simp [extend]
    | some j => by_cases a : j = i <;> simp [extend,a]
  have r (i : D) : (I.map Function.Embedding.some).erase (some i) =
      (I.erase i).map Function.Embedding.some := by
    ext j; cases j <;> simp
  simp only [ends,Scalar.Cube.δ,LinearMap.sum_apply,Finset.sum_apply,Fintype.sum_option,LinearMap.add_apply,Pi.add_apply]
  have v : step none X (I.map Function.Embedding.some) (extend b t) (u,z) = 0 := by
    simp [part]
  rw [v,zero_add]
  exact Finset.sum_congr rfl (fun i _ => by
    have e : some i ∈ I.map Function.Embedding.some ↔ i ∈ I := by simp
    by_cases m : i ∈ I <;> simp only [part,e,r,h,m,ite_true,ite_false] <;> rfl)

theorem edges_delta (X : Data (Option D) (R × Z) K) (u : R) :
    edges (Scalar.Cube.δ X) u = ends X false u + ends X true u + Scalar.Cube.δ (edges X u) := by
  funext I t z
  have h (i : D) (v : Bool) : Function.update (extend false t) (some i) v =
      extend false (Function.update t i v) := by
    funext j
    cases j with
    | none => simp [extend]
    | some j => by_cases a : j = i <;> simp [extend,a]
  have k (v : Bool) : Function.update (extend false t) none v = extend v t := by
    funext j; cases j <;> simp [extend]
  have g : I.insertNone.erase none = I.map Function.Embedding.some := by
    ext j; cases j <;> simp
  have r (i : D) : I.insertNone.erase (some i) = (I.erase i).insertNone := by
    ext j; cases j <;> simp
  simp only [edges,Scalar.Cube.δ,LinearMap.sum_apply,Finset.sum_apply,Fintype.sum_option,LinearMap.add_apply,Pi.add_apply]
  apply congrArg₂ (· + ·)
  · simp [part,g,k,ends]
  exact Finset.sum_congr rfl (fun i _ => by
    by_cases a : i ∈ I <;> simp [part,edges,r,h,a])

variable (Y : J → Data D Z K)

def applyCup (R : Type) : Strip D Z K R Unit →ₗ[K] Strip D Z K R J where
  toFun X j := Total.pack (fun b u => cup (ends (X ()) b u) (Y j))
    (fun u => cup (edges (X ()) u) (Y j))
  map_add' X V := by
    have e (b) (u) : ends (X () + V ()) b u = ends (X ()) b u + ends (V ()) b u := rfl
    have g (u) : edges (X () + V ()) u = edges (X ()) u + edges (V ()) u := rfl
    funext j I t z
    simp only [Pi.add_apply,e,g,map_add,LinearMap.add_apply,Total.pack]
    split <;> rfl
  map_smul' c X := by
    have e (b) (u) : ends (c • X ()) b u = c • ends (X ()) b u := rfl
    have g (u) : edges (c • X ()) u = c • edges (X ()) u := rfl
    funext j I t z
    simp only [Pi.smul_apply,RingHom.id_apply,e,g,map_smul,LinearMap.smul_apply,Total.pack]
    split <;> rfl

theorem applied (X : Strip D Z K R Unit) (j) :
    applyCup Y R X j = Total.pack (fun b u => cup (ends (X ()) b u) (Y j))
      (fun u => cup (edges (X ()) u) (Y j)) := rfl

theorem pointwise (R : Type) : Pointwise (applyCup Y R) := by
  intro X z h j I t
  rw [applied,Total.pack]
  split <;> simp [formula,Finset.sum_apply,edges,ends,h]

theorem chain [CharP K 2] (closed : ∀ j, Scalar.Cube.δ (Y j) = 0) (X : Strip D Z K R Unit) :
    applyCup Y R (delta X) = delta (applyCup Y R X) := by
  funext j
  simp only [delta,applied,triangular,ends_delta,edges_delta,leibniz,closed,
    map_zero,add_zero,map_add,LinearMap.add_apply]


section
variable {G J₀ : Type} [Group G] [Group J] [Group J₀]
    [Fintype G] {A : D → Type} [∀ i, Fintype (A i)] {b : Book K Z G A}
    (a : Motion b) {m n : D → ℕ} {k : ℕ}
    {s : Finset K} {h : ℕ} (σ : R ≃ ↥s)
    {r : R → J₀} (P : Suspension.Axis.Plan (Suspension.Axis.nodes σ) r h h)
    (g : R → G) (nz : ∀ u, (σ u).val ≠ 0)
    (π : G →* J)

open Suspension.Axis
open Motion

theorem accumulate {I : Type} (l : Finset I) (x : I → R → K) (c : I → K)
    (p : ∀ i, Extra.Test σ k (x i)) :
    Extra.Test σ k (fun u => ∑ i ∈ l, x i u * c i) := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i l n ih =>
    obtain ⟨f,w,v⟩ := p i
    obtain ⟨d,u,e⟩ := ih
    refine ⟨f * Polynomial.C (c i) + d,(Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_),?_⟩
    · exact (Polynomial.natDegree_mul_C_le ..).trans w
    · exact u
    intro r
    dsimp only at e ⊢
    rw [Finset.sum_insert n,v,e,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      mul_add,mul_assoc]

theorem many_law {x : Bool → R → J → space b m k} :
    Law σ P g nz (Scalar.Cube.Motion.copies π (a.act m k)) (panels (display b m k)) x ↔
      ∀ c j I t z, Recovery.Extra.Test σ (h-1) (fun u =>
        (Suspension.Axis.weight σ P nz c u : K) *
        (x c u (π (Suspension.Axis.step g c u) * j)).val I t (a.send (Suspension.Axis.step g c u) z)) := by
  have key (u : R) (c : Bool) (j) (I) (t) (z) :
      panels (display b m k) (Scalar.Cube.Motion.copies π (a.act m k) (Suspension.Axis.step g c u)⁻¹ (x c u)) (j,I,t,z) =
        (x c u (π (Suspension.Axis.step g c u) * j)).val I t (a.send (Suspension.Axis.step g c u) z) := by
    change (x c u (π ((Suspension.Axis.step g c u)⁻¹)⁻¹ * j)).val I t (a.send ((Suspension.Axis.step g c u)⁻¹)⁻¹ z) = _
    rw [inv_inv]
  simp only [Law,Sight,Prod.forall,key]

theorem propagate (Y : J → space b n 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    {x : Bool → R → space b m k}
    (hx : Law σ P g nz (a.act m k) (display b m k) x) :
    Law σ P g nz (Scalar.Cube.Motion.copies π (a.act (m+n) (k+2))) (panels (display b (m+n) (k+2)))
      (fun c u => place Y m k (x c u)) := by
  have p := (a.on_space σ P g nz).mp hx
  apply (many_law a σ P g nz π).mpr
  intro c j I t z
  let v u := Suspension.Axis.step g c u
  have q (u : R) (S : Finset D) (d) :
      (Y (π (v u) * j)).val S d (a.send (v u) z) = (Y j).val S d z := by
    rw [← hy]
    change (Y j).val S d (a.send (v u)⁻¹ (a.send (v u) z)) = _
    rw [← a.mul,inv_mul_cancel,a.one]
  let w := fun S u => (Suspension.Axis.weight σ P nz c u : K) *
    (x c u).val S (setOn I t false) (a.send (v u) z)
  let y := fun S => (Y j).val (I \ S) (setOn I t true) z
  have H := accumulate σ I.powerset w y (fun S => p c S _ z)
  change Extra.Test σ (h-1) (fun u => (Suspension.Axis.weight σ P nz c u : K) * cup (x c u).val (Y (π (v u)*j)).val I t (a.send (v u) z))
  simpa only [formula,Finset.sum_apply,Pi.mul_apply,Finset.mul_sum,q,w,y,mul_assoc] using H

/-- At grade zero the formal edge variable must vanish. -/
def Solo (m : D → ℕ) (k : ℕ) (X : Strip D Z K R Unit) :=
  ∃ (x : Bool → R → space b m k) (y : R → space b m (k-1)),
    Law σ P g nz (a.act m k) (display b m k) x ∧
    (k = 0 → y = 0) ∧
    X () = Total.pack (fun c u => (x c u).val) (fun u => (y u).val)

def Many (m : D → ℕ) (k : ℕ) (X : Strip D Z K R J) :=
  ∃ (x : Bool → R → J → space b m k) (y : R → J → space b m (k-1)),
    Law σ P g nz (Scalar.Cube.Motion.copies π (a.act m k)) (panels (display b m k)) x ∧
    (k = 0 → y = 0) ∧
    ∀ j, X j = Total.pack (fun c u => (x c u j).val) (fun u => (y u j).val)

theorem carries (Y : J → space b n 2) (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    {X : Strip D Z K R Unit} (p : Solo a σ P g nz m k X) :
    Many a σ P g nz π (m+n) (k+2) (applyCup (fun j => (Y j).val) R X) := by
  obtain ⟨x,y,hx,y0,e⟩ := p
  have valid (u : R) (j : J) : cup (y u).val (Y j).val ∈ space b (m+n) (k+2-1) := by
    cases k with
    | zero =>
      rw [y0 rfl,Pi.zero_apply,Submodule.coe_zero,map_zero,LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | succ k => exact enters_cup (y u).property (Y j).property
  refine ⟨fun c u => place Y m k (x c u),fun u j => ⟨_,valid u j⟩,
    propagate a σ P g nz π Y hy hx,by omega,?_⟩
  intro j
  rw [applied,e,at_ends,at_edges]
  rfl


def cob (b : Book K Z G A) (m : D → ℕ) (k : ℕ) :
    space b m k →ₗ[K] space b m (k+1) where
  toFun x := ⟨Scalar.Cube.δ x.val,rise x.property⟩
  map_add' _ _ := Subtype.ext (map_add Scalar.Cube.δ _ _)
  map_smul' _ _ := Subtype.ext (map_smul Scalar.Cube.δ _ _)

def listCob (J : Type) (b : Book K Z G A) (m : D → ℕ) (k : ℕ) :
    (J → space b m k) →ₗ[K] J → space b m (k+1) where
  toFun x j := cob b m k (x j)
  map_add' x y := by funext j; exact map_add (cob b m k) (x j) (y j)
  map_smul' c x := by funext j; exact map_smul (cob b m k) c (x j)

theorem cob_act (w : G) (x : space b m k) :
    cob b m k (a.act m k w x) = a.act m (k+1) w (cob b m k x) :=
  Subtype.ext (a.delta w x.val)

theorem list_act (w : G) (x : J → space b m k) :
    listCob J b m k (Scalar.Cube.Motion.copies π (a.act m k) w x) =
      Scalar.Cube.Motion.copies π (a.act m (k+1)) w (listCob J b m k x) := by
  funext j
  exact cob_act a w (x (π w⁻¹ * j))

/-- The physical insertion is a single edge in the common order.
No interpolation coefficients occur in this map. -/
def insertEdge (t : R) (z : J → space b m k) : Strip D Z K R J :=
  fun j => Total.pack 0 (fun u => (Suspension.single (K:=K) t z u j).val)

def oneEdge (t : R) (z : space b m k) : Strip D Z K R Unit :=
  fun _ => Total.pack 0 (fun u => (Suspension.single (K:=K) t z u).val)

theorem one_legal (z : space b m k) : Solo a σ P g nz m (k+1) (oneEdge P.t z) :=
  ⟨0,Suspension.single (K:=K) P.t z,Suspension.Axis.zero σ P g nz _ _,by omega,rfl⟩

theorem many_legal (z : J → space b m k) : Many a σ P g nz π m (k+1) (insertEdge P.t z) :=
  ⟨0,Suspension.single (K:=K) P.t z,Suspension.Axis.zero σ P g nz _ _,by omega,fun _ => rfl⟩

omit [Group G] [Group J] in
theorem edge_cob (t : R) (z : J → space b m k) :
    delta (insertEdge t z) = insertEdge t (listCob J b m k z) := by
  funext j
  simp only [insertEdge,delta,triangular,Pi.zero_apply,add_zero,zero_add,map_zero,
    Suspension.single_comp]
  rfl

omit [Group G] in
theorem one_cob (t : R) (z : space b m k) :
    delta (oneEdge t z) = oneEdge t (cob b m k z) := by
  funext j
  simp only [oneEdge,delta,triangular,Pi.zero_apply,add_zero,zero_add,map_zero,
    Suspension.single_comp]
  rfl

omit [Group G] [Group J] in
theorem edge_cup (t : R) (Y : J → space b n 2) (z : space b m k) :
    applyCup (fun j => (Y j).val) R (oneEdge t z) = insertEdge t (place Y m k z) := by
  funext j
  simp only [applied,oneEdge,at_ends,at_edges,Pi.zero_apply,map_zero,LinearMap.zero_apply,
    insertEdge,Suspension.single_comp]
  rfl


omit [Group G] in
theorem one_zero (t : R) : oneEdge t (0 : space b m k) = 0 := by
  funext _ I v z
  simp only [oneEdge,Total.pack,map_zero]
  split <;> rfl

omit [Group G] [Group J] in
theorem edge_zero (t : R) : insertEdge t (0 : J → space b m k) = 0 := by
  funext _ I v z
  simp only [insertEdge,Total.pack,map_zero]
  split <;> rfl

omit [Group G] [Group J] in
theorem edge_add (t : R) (z w : J → space b m k) :
    insertEdge t (z+w) = insertEdge t z + insertEdge t w := by
  funext _ I v p
  simp only [insertEdge,Total.pack,map_add,Pi.add_apply]
  split
  · rfl
  exact (zero_add _).symm

omit [Group G] [Group J] in
theorem edge_read (t : R) (z : J → space b m k) (u j) :
    edges (insertEdge t z j) u = (Suspension.single (K:=K) t z u j).val := by
  rw [insertEdge,at_edges]

omit [Group G] [Group J] in
theorem edge_inj (t : R) : Function.Injective (insertEdge (b:=b) (m:=m) (k:=k) (J:=J) t) := by
  intro x y e
  funext j
  apply Subtype.ext
  have h := congrArg (fun v : Strip D Z K R J => edges (v j) t) e
  simpa only [edge_read,Suspension.single_at] using h

open Suspension
variable [CharP K 2] [Finite K] [Finite Z] [Finite J]
    (piv : Universal (matrix (nodes σ) P.pick P.u) (labels g) P.pick) (pos : 0 < h)

omit [Group J] [Finite J] in
theorem extract_source (pos : 0 < h) (x : Bool → R → space b m 1)
    (y : R → space b m 0) (e : Law σ P g nz (a.act m 1) (display b m 1) x)
    (cl : Scalar.Cube.δ (Total.pack (fun c u => (x c u).val) (fun u => (y u).val)) = 0) :
    cob b m 0 (piv.erase (a.act m 0) y P.t) = 0 := by
  obtain ⟨d,l⟩ := two σ P g nz _ _ pos sees e
  have r : (fun u => cob b m 0 (y u)) = x false + x true := by
    funext u
    apply Subtype.ext
    have t := congrArg (fun v => edges v u) cl
    rw [triangular,at_edges] at t
    change (x false u).val + (x true u).val + Scalar.Cube.δ (y u).val = 0 at t
    change Scalar.Cube.δ (y u).val = (x false u).val + (x true u).val
    exact (eq_neg_of_add_eq_zero_right t).trans (by funext S t z; exact CharTwo.neg_eq _)
  have z := congrArg (piv.erase (a.act m 1)) (r.trans l)
  rw [piv.commute _ _ _ (cob_act a),allRows,piv.remove] at z
  exact congrFun z P.t


def Witness (Y : J → space b n 2) (z : J → space b (m+n) 2)
    (X : Strip D Z K R Unit) :=
  ∃ V, Many a σ P g nz π (m+n) 2 V ∧
    insertEdge P.t z = applyCup (fun j => (Y j).val) R X + delta V

def ClassOf (Y : J → space b n 2) (z : J → space b (m+n) 2)
    (x : space b m 0) :=
  ∃ w, z = place Y m 0 x + listCob J b (m+n) 1 w

omit [CharP K 2] [Finite K] [Finite Z] [Finite J] in
theorem insert_target (Y : J → space b n 2) (z : J → space b (m+n) 2)
    (x : space b m 0) (hx : ClassOf Y z x) :
    Witness a σ P g nz π Y z (oneEdge P.t x) := by
  obtain ⟨w,rfl⟩ := hx
  refine ⟨_,many_legal a σ P g nz π w,?_⟩
  rw [edge_add,edge_cup,edge_cob]

omit [CharP K 2] in
theorem extract_target (pos : 0 < h) (Y : J → space b n 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j)) (z : J → space b (m+n) 2)
    (X : Strip D Z K R Unit) (y : R → space b m 0)
    (e : edges (X ()) = fun u => (y u).val) (hit : Witness a σ P g nz π Y z X) :
    ClassOf Y z (piv.erase (a.act m 0) y P.t) := by
  obtain ⟨V,⟨v,w,hv,_,eq⟩,test⟩ := hit
  let ρ := Scalar.Cube.Motion.copies π (a.act (m+n) 2)
  obtain ⟨d,l⟩ := two σ P g nz ρ _ pos (separates sees) hv
  let f := place Y m 0
  let L := listCob J b (m+n) 1
  have r : single (K:=K) P.t z = (fun u => f (y u)) + (v false + v true) + fun u => L (w u) := by
    rw [add_assoc]
    funext u j
    apply Subtype.ext
    have q := congrArg (fun W : Strip D Z K R J => edges (W j) u) test
    change edges (insertEdge P.t z j) u = edges
      (applyCup (fun j => (Y j).val) R X j + Scalar.Cube.δ (V j)) u at q
    have ad (Q T : Data (Option D) (R × Z) K) : edges (Q + T) u = edges Q u + edges T u := rfl
    rw [edge_read,ad,applied,at_edges,e,eq,triangular,at_edges] at q
    exact q
  have rest : ∀ i, single (K:=K) P.t z (P.pick i) = 0 := fun i => ite_eq_right (P.free i)
  have t := congrArg (piv.erase ρ) r
  rw [piv.stays ρ _ rest,l,allRows,map_add,map_add,piv.remove,add_zero] at t
  rw [piv.commute (a.act m 0) ρ f (commutes a π Y hy),
    piv.commute (Scalar.Cube.Motion.copies π (a.act (m+n) 1)) ρ L (list_act a π)] at t
  exact ⟨_,(single_at (K:=K) P.t z).symm.trans (congrFun t P.t)⟩


include piv in
/-- The same projected edge gives the scalar in both equations.
The two families can use different profiles and independent corrections. -/
theorem joint_edges {n' : D → ℕ} (pos : 0 < h)
    (Y : J → space b n 2) (Y' : J → space b n' 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    (hy' : ∀ w j, a.act n' 2 w (Y' j) = Y' (π w * j))
    (z : J → space b (m+n) 2) (z' : J → space b (m+n') 2) :
    (∃ X, Solo a σ P g nz m 1 X ∧ delta X = 0 ∧
      Witness a σ P g nz π Y z X ∧ Witness a σ P g nz π Y' z' X) ↔
    ∃ x : space b m 0, cob b m 0 x = 0 ∧ ClassOf Y z x ∧ ClassOf Y' z' x := by
  constructor
  · rintro ⟨X,⟨x,y,l,_,e⟩,closed,u,v⟩
    have cl : Scalar.Cube.δ (X ()) = 0 := congrFun closed ()
    have t : edges (X ()) = fun u => (y u).val := by rw [e,at_edges]
    rw [e] at cl
    exact ⟨_,extract_source a σ P g nz piv pos x y l cl,
      extract_target a σ P g nz π piv pos Y hy z X y t u,
      extract_target a σ P g nz π piv pos Y' hy' z' X y t v⟩
  rintro ⟨x,e,u,v⟩
  exact ⟨_,one_legal a σ P g nz x,by rw [one_cob,e,one_zero],
    insert_target a σ P g nz π Y z x u,insert_target a σ P g nz π Y' z' x v⟩

end

end FTQC.Recovery.Branch
end
end

/-! ## Binary checks on one physical installation -/

@[expose] public section
noncomputable section
namespace FTQC.Recovery.Branch

open Cube Scalar Scalar.Cube Suspension Suspension.Axis Clock.Triangle
open scoped Classical BigOperators

variable {D Z K R J G J₀ : Type} [DecidableEq D] [Fintype D] [Field K]
    [Group G] [Group J] [Group J₀] [Fintype G] [Fintype J]
    {A : D → Type} [∀ i, Fintype (A i)] {b : Book K Z G A}
    (a : Motion b) {m n n' : D → ℕ}
    {s : Finset K} {h : ℕ} (σ : R ≃ ↥s)
    {r : R → J₀} (P : Plan (nodes σ) r h h)
    (g : R → G) (nz : ∀ u, (σ u).val ≠ 0)
    (π : G →* J) [CharP K 2] [Algebra Bit K]
    {O : Letters (Option D)} {T : Family O}
    [Fintype (Faces T)] [DecidableEq (Faces T)] [∀ i, Fintype (O.Letter i)]
    {d L H radius : ℕ} (B : K ≃ₗ[Bit] Word (Fin d)) (e : Tops T ≃ R × Z)
    (U : Code T Unit K) (V W : Code T J K)

def Source (m : D → ℕ) := ∀ t X, Holds e U t X ↔ Solo a σ P g nz m t X

def Target (m : D → ℕ) := ∀ t X, Holds e V t X ↔ Many a σ P g nz π m t X

abbrev Arrows (d : ℕ) :=
  ∀ t : ℕ, Check (U.system.Data t d) (V.system.Data (t+2) d)

def Good (Y : J → space b n 2) (f : Arrows U V d) :=
  ∀ t, Acts B e U V (applyCup (fun j => (Y j).val) R) t (t+2) (f t)

abbrev together (f : Arrows U V d) (f' : Arrows U W d) (t : ℕ) :=
  Clock.Triangle.step (U.system.upMap B t)
    (Clock.Triangle.step (V.system.upMap B (t+1)) (W.system.upMap B (t+1)) 0)
    (Cone.tuple (f t) (f' t))

theorem branch (source : Source a σ P g nz e U m) (target : Target a σ P g nz π e V (m+n))
    (Y : J → space b n 2) (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    (closed : ∀ j, Scalar.Cube.δ (Y j).val = 0) (u : U.system.Thin L) (v : V.system.Thin L) :
    ∃ f : Arrows U V d, Good B e U V Y f ∧
      Cone.Cross (U.system.upMap B 0) (U.system.upMap B 1)
        (U.system.upMap B 2) (U.system.upMap B 3)
        (V.system.upMap B 1) (V.system.upMap B 2)
        (V.system.upMap B 3) (V.system.upMap B 4)
        (f 0) (f 1) (f 2) (f 3) (L*d*fan O) := by
  refine squares B e U V (applyCup (fun j => (Y j).val) R) ?_ (pointwise _ _) (chain _ closed) u v
  intro t X p
  exact (target _ _).mpr (carries a σ P g nz π Y hy ((source _ _).mp p))


def fee (D H : ℕ) := H+H*(1+D*H)
def width (D : ℕ) := (D+D)+(D+D)
def loss (D H : ℕ) := (1+D*H)*(1+(D+D)*fee D H)
def price (D H : ℕ) := fee (D+D) (fee D H)

abbrev Around {I : Type} [Fintype I] (C : Code T I K) (k : ℕ) (D H radius : ℕ) :=
  Cone.Band (C.system.upMap B k) (C.system.upMap B (k+1))
    (C.system.upMap B (k+2)) (C.system.upMap B (k+3)) D H radius

theorem assemble (source : Source a σ P g nz e U m)
    (first : Target a σ P g nz π e V (m+n)) (second : Target a σ P g nz π e W (m+n'))
    (Y : J → space b n 2) (Y' : J → space b n' 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    (hy' : ∀ w j, a.act n' 2 w (Y' j) = Y' (π w * j))
    (cy : ∀ j, Scalar.Cube.δ (Y j).val = 0) (cy' : ∀ j, Scalar.Cube.δ (Y' j).val = 0)
    (u : U.system.Thin L) (v : V.system.Thin L) (w : W.system.Thin L)
    (src : Around B U 0 (L*d*fan O) H radius)
    (fst : Around B V 1 (L*d*fan O) H radius)
    (snd : Around B W 1 (L*d*fan O) H radius)
    {q : ℕ} (room : loss (L*d*fan O) H * q ≤ radius) :
    ∃ f f', Good B e U V Y f ∧ Good B e U W Y' f' ∧
      Cone.Band (together B U V W f f' 0) (together B U V W f f' 1)
        (together B U V W f f' 2) (together B U V W f f' 3)
        (width (L*d*fan O)) (price (L*d*fan O) H) q := by
  obtain ⟨f,p,c⟩ := branch a σ P g nz π B e U V source first Y hy cy u v
  obtain ⟨f',p',c'⟩ := branch a σ P g nz π B e U W source second Y' hy' cy' u w
  let D := L*d*fan O
  have room' : (1+D*H)*((1+(D+D)*fee D H)*q) ≤ radius := by
    rw [← mul_assoc]
    exact room
  have small : (1+(D+D)*fee D H)*q ≤ radius :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+D*H)).trans room'
  refine ⟨f,f',p,p',?_⟩
  have u₀ := Cone.join (s:=q)
    (src.mono (Nat.le_add_right _ D) (Nat.le_add_right _ (H*(1+D*H))) small)
    (Cone.direct fst snd room') (Cone.combine c c') le_rfl
  convert u₀ using 1 <;> rfl

variable [Finite K] [Finite Z]
  (piv : Universal (matrix (nodes σ) P.pick P.u) (labels g) P.pick)

include piv in
omit [(i : Option D) → Fintype (O.Letter i)] in
theorem simultaneous (pos : 0 < h) (source : Source a σ P g nz e U m)
    (first : Target a σ P g nz π e V (m+n)) (second : Target a σ P g nz π e W (m+n'))
    (Y : J → space b n 2) (Y' : J → space b n' 2)
    (hy : ∀ w j, a.act n 2 w (Y j) = Y (π w * j))
    (hy' : ∀ w j, a.act n' 2 w (Y' j) = Y' (π w * j))
    {f f'} (u : Good B e U V Y f) (v : Good B e U W Y' f')
    (z : J → space b (m+n) 2) (z' : J → space b (m+n') 2)
    {i i'} (one : view B e V 3 i = insertEdge P.t z) (two : view B e W 3 i' = insertEdge P.t z') :
    both 0 (both i i') ∈ LinearMap.range (together B U V W f f' 1) ↔
      ∃ x : space b m 0, cob b m 0 x = 0 ∧ ClassOf Y z x ∧ ClassOf Y' z' x := by
  refine (exact_image (u 1) (v 1) i i').trans ?_
  rw [one,two,← joint_edges a σ P g nz π piv pos Y Y' hy hy' z z']
  unfold Source at source
  unfold Target at first second
  simp only [ImageTest,source,first,second,Witness]

end FTQC.Recovery.Branch
end
end
