module
public import FTQCParallel.Capacity
@[expose] public section
noncomputable section
namespace Capacity
open scoped Classical BigOperators
open Finset

variable {m n h b s : ℕ}

/-! Reversible two-half address test on dirty bits. A negative-control Toffoli
is charged two layers (CX and CCX), X is charged four (H S S H). -/
structure Half (m : ℕ) where
  key : Bits m
  work : Bits (m+1)
  flag : Bit

def move (i : Fin m) (u : Bit) (x : Half m) : Half m :=
  {x with work := x.work + Pi.single i.castSucc (if x.key i = u then x.work i.succ else 0)}
def flip (x : Half m) : Half m :=
  {x with work := x.work + Pi.single (Fin.last m) 1}

inductive HalfCost (m : ℕ) : ℕ → (Half m → Half m) → Prop
  | step (i : Fin m) (u : Bit) : HalfCost m 2 (move i u)
  | copy : HalfCost m 1 (fun x => {x with flag := x.flag + x.work 0})
  | invert : HalfCost m 4 flip
  | seq {f g d e} : HalfCost m d f → HalfCost m e g → HalfCost m (d+e) (fun x => g (f x))

def walk (u : Bits m) : (k : ℕ) → k ≤ m → Half m → Bit
  | 0, _, x => x.work 0
  | k+1, le, x =>
    let i : Fin m := ⟨k,le⟩
    walk u k (by omega) (move i (u i) x)

theorem cancelBits (x : Bits n) : x+x = 0 := by funext i; exact CharTwo.add_self_eq_zero _
theorem walkCost (u : Bits m) (k : ℕ) (le : k ≤ m) :
    HalfCost m (4*k+1) (fun x => {x with flag := x.flag + walk u k le x}) := by
  induction k with
  | zero => exact HalfCost.copy
  | succ k ih =>
    let i : Fin m := ⟨k,le⟩
    have ne : i.succ ≠ i.castSucc := by simp [Fin.ext_iff]
    have z := HalfCost.step i (u i)
    convert (z.seq (ih (by omega))).seq z using 1
    · omega
    funext x
    simp only [walk,move,Pi.add_apply,Pi.single_eq_of_ne ne,add_zero]
    rw [add_assoc,cancelBits,add_zero]

theorem difference (u : Bits m) (k : ℕ) (le : k ≤ m) (x y : Half m)
    (key : x.key = y.key)
    (same : ∀ i : Fin (m+1), i.val < k → x.work i = y.work i) :
    walk u k le x + walk u k le y =
    if ∀ i : Fin m, i.val < k → x.key i = u i
    then x.work ⟨k,by omega⟩ + y.work ⟨k,by omega⟩ else 0 := by
  induction k generalizing x y with
  | zero => simp [walk]
  | succ k ih =>
    let i : Fin m := ⟨k,le⟩
    let T := move i (u i)
    have b : ∀ j : Fin (m+1), j.val < k → (T x).work j = (T y).work j := by
      intro j lt
      have ne : j ≠ i.castSucc := by simp [Fin.ext_iff,i,lt.ne]
      simp [T,move,ne,same j (by omega)]
    rw [walk,walk,ih _ (T x) (T y) key b]
    have eq : (∀ j : Fin m, j.val < k+1 → x.key j = u j) ↔
        (∀ j : Fin m, j.val < k → x.key j = u j) ∧ x.key i = u i := by
      constructor
      · exact fun h => ⟨fun j t => h j (by omega),h i (by simp [i])⟩
      rintro ⟨h,e⟩ j lt
      by_cases w : j.val < k
      · exact h j w
      have ji : j = i := Fin.ext (by dsimp [i]; omega)
      exact ji.symm ▸ e
    have e : x.work i.castSucc = y.work i.castSucc := same _ (by simp [i])
    change (if ∀ j : Fin m, j.val < k → x.key j = u j then
      (T x).work i.castSucc + (T y).work i.castSucc else 0) = _
    simp only [eq,ite_and]
    split
    · change (T x).work i.castSucc + (T y).work i.castSucc =
        if x.key i = u i then x.work i.succ + y.work i.succ else 0
      simp only [T,move,Pi.add_apply,Pi.single_eq_same,← key,e]
      rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
      split <;> simp
    · rfl

def delta {A : Type} (a u : A) : Bit := if a = u then 1 else 0

theorem halfCost (u : Bits m) :
    HalfCost m (8*m+10) (fun x => {x with flag := x.flag + delta x.key u}) := by
  have c := walkCost u m le_rfl
  convert ((HalfCost.invert.seq c).seq HalfCost.invert).seq c using 1
  · omega
  funext x
  have r := difference u m le_rfl (flip x)
    {x with flag := x.flag + walk u m le_rfl (flip x)} rfl (fun j t => by
      have n : j ≠ Fin.last m := by simp [Fin.ext_iff,t.ne]
      simp [flip,n])
  have eq : (∀ j : Fin m, j.val < m → x.key j = u j) ↔ x.key = u := by
    rw [funext_iff]; exact ⟨fun z j => z j j.isLt,fun z j _ => z j⟩
  have e : (⟨m,by omega⟩ : Fin (m+1)) = Fin.last m := rfl
  simp only [flip,eq,e,Pi.add_apply,Pi.single_eq_same,add_right_comm (x.work _) 1,
    CharTwo.add_self_eq_zero,zero_add] at r
  simp only [flip,add_assoc,cancelBits,add_zero]
  congr 1
  apply congrArg (x.flag + ·)
  rw [r]
  unfold delta
  by_cases hx : x.key = u <;> simp [hx]

/-! Two work tapes overlap only sequentially. Each half borrows the opposite
key and the common spare, exactly m+1 bits. -/
abbrev Addr (m : ℕ) := Bits m × Bits m
structure Head (m : ℕ) where
  addr : Addr m
  l : Bit
  r : Bit
  spare : Bit
  mark : Bit

inductive SelectCost (m : ℕ) : ℕ → (Head m → Head m) → Prop
  | left {d} (a : Bits m → Bit) :
      HalfCost m d (fun x => {x with flag := x.flag + a x.key}) →
      SelectCost m d (fun x => {x with l := x.l + a x.addr.1})
  | right {d} (a : Bits m → Bit) :
      HalfCost m d (fun x => {x with flag := x.flag + a x.key}) →
      SelectCost m d (fun x => {x with r := x.r + a x.addr.2})
  | mix : SelectCost m 1 (fun x => {x with mark := x.mark + x.l * x.r})
  | seq {f g d e} : SelectCost m d f → SelectCost m e g → SelectCost m (d+e) (fun x => g (f x))

def toggle (u : Addr m) (x : Head m) := {x with mark := x.mark + delta x.addr u}

theorem selectCost (u : Addr m) : SelectCost m (32*m+44) (toggle u) := by
  have a := SelectCost.left (fun v => delta v u.1) (halfCost u.1)
  have b := SelectCost.right (fun v => delta v u.2) (halfCost u.2)
  have e := (a.seq SelectCost.mix).seq (b.seq SelectCost.mix)
  convert e.seq e using 1
  · omega
  funext x
  simp only [toggle,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  congr 1
  have d : delta x.addr u = delta x.addr.1 u.1 * delta x.addr.2 u.2 := by
    by_cases a : x.addr.1 = u.1 <;> by_cases b : x.addr.2 = u.2 <;> simp [delta,Prod.ext_iff,a,b]
  rw [d]
  apply congrArg (x.mark + ·)
  generalize delta x.addr.1 u.1 = y
  generalize delta x.addr.2 u.2 = z
  generalize x.l = l
  generalize x.r = r
  fin_cases y <;> fin_cases z <;> fin_cases l <;> fin_cases r <;>
    decide

abbrev Inputs (s h : ℕ) := Fin s → Data h
abbrev Grid (s h : ℕ) := Fin s → Bits h
structure State (m s h : ℕ) where
  ctrl : Head m
  data : Inputs s h
  y : Grid s h
  tmp : Grid s h

def addGrid (out : Bool) (v : Inputs s h → Grid s h) (x : State m s h) :=
  if out then {x with y := x.y + v x.data} else {x with tmp := x.tmp + v x.data}

def productLayer (a b : Fin h ↪ Fin h) (x : Inputs s h) : Grid s h :=
  fun i j => (x i).1 (a j) * (x i).2 (b j)

def gateGrid (x : State m s h) : Grid s h := fun i j => x.ctrl.mark * x.tmp i j

/-! productLayer is literally one disjoint CCX layer. The control bank maps
are embeddings. The transfer constructor serializes CCXs sharing the mark. -/
inductive Cost (m s h : ℕ) : ℕ → (State m s h → State m s h) → Prop
  | empty : Cost m s h 0 id
  | layer (out : Bool) (a b : Fin h ↪ Fin h) :
      Cost m s h 1 (addGrid out (productLayer a b))
  | transfer : Cost m s h (s*h) (fun x => {x with y := x.y + gateGrid x})
  | control {d f} : SelectCost m d f → Cost m s h d (fun x => {x with ctrl := f x.ctrl})
  | seq {f g d e} : Cost m s h d f → Cost m s h e g → Cost m s h (d+e) (fun x => g (f x))
  | slack {f d e} : Cost m s h d f → d ≤ e → Cost m s h e f

theorem bankCost [NeZero h] (sh : Fin b ↪ Fin h) (W : Block h b) (out : Bool) :
    Cost m s h b (addGrid out (repeatBlock s (quad sh) W)) := by
  let shift (i : Fin b) : Fin h ↪ Fin h :=
    ⟨fun j => sh i+j,fun _ _ e => add_left_cancel e⟩
  let v (i : Fin b) := productLayer (s:=s) (shift i) (W i).toEmbedding
  have bnd (A : Finset (Fin b)) :
      Cost m s h A.card (addGrid out (fun x => ∑ i ∈ A, v i x)) := by
    induction A using Finset.induction_on with
    | empty =>
      convert (Cost.empty (m:=m) (s:=s) (h:=h)) using 1
      · rfl
      funext x; cases out <;> simp [addGrid]
    | @insert i A hi ih =>
      convert ih.seq (Cost.layer out (shift i) (W i).toEmbedding) using 1
      · exact card_insert_of_notMem hi
      funext x
      cases out <;> simp [addGrid,sum_insert hi,v,add_comm,add_left_comm]
  have z := bnd univ
  rw [card_univ,Fintype.card_fin] at z
  convert z using 2
  funext x i j
  simp [v,Finset.sum_apply,quad,productLayer,repeatBlock,shift]
  rfl

theorem gridSelf (v : Grid s h) : v+v=0 := by funext i; exact cancelBits _
theorem releaseCost [NeZero h] (sh : Fin b ↪ Fin h) (W : Block h b) :
    Cost m s h (2*b+2*(s*h))
      (fun x => {x with y := x.y + fun i j =>
        x.ctrl.mark * quad sh W (x.data i) j}) := by
  have z := (bankCost (m:=m) (s:=s) sh W false).seq Cost.transfer
  convert z.seq z using 1
  · omega
  funext x
  simp only [addGrid,Bool.false_eq_true,ite_false,add_assoc,gridSelf,add_zero]
  congr 2
  funext i j
  simp [gateGrid,mul_add,repeatBlock]
  rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]

def roundCost (m s h b : ℕ) := 64*m+88+4*b+4*(s*h)
def store (f : Addr m → Inputs s h → Grid s h) (x : State m s h) :=
  {x with y := x.y + f x.ctrl.addr x.data}

theorem oneWord [NeZero h] (sh : Fin b ↪ Fin h) (u : Addr m) (W : Block h b) :
    Cost m s h (roundCost m s h b)
      (store (fun a x => if a = u then repeatBlock s (quad sh) W x else 0)) := by
  have z := (Cost.control (selectCost u)).seq (releaseCost (s:=s) sh W)
  convert z.seq z using 1
  · unfold roundCost; omega
  funext x
  simp only [store,toggle,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  congr 2
  funext i j
  simp only [Pi.add_apply,add_mul]
  rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  by_cases t : x.ctrl.addr = u <;> simp [delta,t,repeatBlock]

def pages (m : ℕ) := 2^(2*m)
theorem pages_eq (m : ℕ) : Fintype.card (Addr m) = pages m := by
  simp only [Addr,Bits,Bit,pages,Fintype.card_prod,Fintype.card_fun,ZMod.card,
    Fintype.card_fin,two_mul,pow_add]

def time (m s h b : ℕ) := if m=0 then b else pages m * roundCost m s h b
def width (m s h : ℕ) := 2*m + 4 + 4*(s*h)

theorem evaluate [NeZero h] (sh : Fin b ↪ Fin h) (t : Addr m → Block h b) :
    Cost m s h (time m s h b) (store fun a x => repeatBlock s (quad sh) (t a) x) := by
  unfold time
  split
  next e =>
    subst m
    have z := bankCost (m:=0) (s:=s) sh (t 0) true
    convert z using 1
    funext x
    have a : x.ctrl.addr = 0 := Subsingleton.elim _ _
    simp [store,a,addGrid]
  next =>
    let p := fun u a x => if a = u then repeatBlock s (quad sh) (t u) x else 0
    have bnd (S : Finset (Addr m)) : Cost m s h (S.card * roundCost m s h b)
        (store (fun a x => ∑ u ∈ S, p u a x)) := by
      induction S using Finset.induction_on with
      | empty =>
        convert (Cost.empty (m:=m) (s:=s) (h:=h)) using 1
        · simp
        funext x; simp [store]
      | @insert u S hu ih =>
        convert ih.seq (oneWord sh u (t u)) using 1
        · simp [card_insert_of_notMem hu,add_mul]
        funext x
        simp only [store,sum_insert hu]
        rw [add_assoc,add_comm (∑ _ ∈ S, _)]
        rfl
    have z := bnd univ
    rw [card_univ,pages_eq] at z
    convert z using 2
    funext a x
    simp [p]

def reps (p : ℕ) := 3*(p+3)

theorem parallelG [NeZero h] (m p : ℕ) (sh : Fin b ↪ Fin h) :
    (∀ t : Addr m → Block h b, Cost m (reps p) h (time m (reps p) h b)
      (store fun a x => repeatBlock (reps p) (quad sh) (t a) x)) ∧
    distant (repeatBlock (reps p) (quad sh)) (tol p/8) ∧
    distant (extend (Grid (reps p) h × Bits 4) (repeatBlock (reps p) (quad sh))) (tol p/8) :=
  ⟨evaluate sh,repeated sh p,extend_sep (repeated sh p)⟩

def factor (p : ℕ) := 4 * 2^(p+3) * (p+2)
def gain (p q M : ℕ) := q*M / factor p

theorem credit {M p q : ℕ} (mature : factor p ≤ M) (hq : 1 ≤ q) :
    q + 2 + p + (p+1)*(2*gain p q M) ≤ M * cutoff q p ∧
    q*M < (gain p q M+1)*factor p := by
  generalize E : gain p q M = k
  have lo : k * factor p ≤ q*M := E ▸ Nat.div_mul_le_self (q*M) (factor p)
  have hi : q*M < (k+1)*factor p := by
    rw [← E, gain]
    have z := Nat.mod_add_div (q*M) (factor p)
    have r := Nat.mod_lt (q*M) (by unfold factor; positivity : 0 < factor p)
    rw [add_mul,one_mul,mul_comm _ (factor p)]
    omega
  refine ⟨?_,hi⟩
  let B := 2^(p+3)
  have b : B > 0 := by unfold B; positivity
  have m : q * (4*B*(p+2)) ≤ q*M := Nat.mul_le_mul_left _ mature
  have c : q ≤ B * cutoff q p := by
    unfold cutoff
    have w := Nat.mod_add_div q B
    have e := Nat.mod_lt q b
    change q ≤ B*(q/B+1)
    rw [mul_add,mul_one]
    omega
  have u := Nat.mul_le_mul_right M c
  change k * (4*B*(p+2)) ≤ _ at lo
  have r : p+2 ≤ q*(p+2) := Nat.le_mul_of_pos_left _ hq
  apply le_of_mul_le_mul_left _ b
  have r' := Nat.mul_le_mul_left B r
  nlinarith only [r',m,lo,u,show 0 ≤ B*q*p from Nat.zero_le _,show 0 ≤ B*q from Nat.zero_le _,
    show 0 ≤ B*k from Nat.zero_le _, show 0 ≤ B from Nat.zero_le _]

structure Scale (L d p n m b : ℕ) : Prop where
  fit : width m (reps p) (2*n) ≤ L
  cost : time m (reps p) (2*n) b ≤ d
  pos : 1 ≤ b
  bounded : b ≤ 2*n
  pay : d*n ≤ 512*L*(pages m*b)

theorem design {L d n p : ℕ} (budget : 4+8*(reps p*n) ≤ L) (big : 1 ≤ n)
    (pos : 1 ≤ d) (limit : d ≤ 2^(L-(4+8*(reps p*n)))) :
    ∃ m b, Scale L d p n m b := by
  have sn : 1 ≤ reps p := by unfold reps; omega
  have ns : n ≤ reps p*n := Nat.le_mul_of_pos_left _ sn
  have hl : 1 ≤ L := by omega
  by_cases short : d < 128*L
  · refine ⟨0,min d (2*n),?_,?_,?_,?_,?_⟩
    · unfold width; rw [show reps p*(2*n) = 2*(reps p*n) by ring]; omega
    · simp [time]
    · omega
    · omega
    · rw [show pages 0 = 1 from rfl,one_mul]
      rcases le_total d (2*n) with a|a
      · rw [min_eq_left a,mul_comm d]; exact Nat.mul_le_mul_right _ (by omega)
      · rw [min_eq_right a]; nlinarith
  let m := Nat.log 4 (d/(128*L))
  have z : 0 < d/(128*L) := Nat.div_pos (by omega) (by positivity)
  have e : pages m = 4^m := by rw [pages,pow_mul]; rfl
  have low : pages m * (128*L) ≤ d := by
    rw [e]; exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.pow_log_le_self _ z.ne')
  have high : d < (pages m*4)*(128*L) := by
    rw [e,← pow_succ]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have cap : 2*m ≤ L-(4+8*(reps p*n)) := by
    by_contra! bad
    have y := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
    exact y.not_ge ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 128*L)).trans (low.trans limit))
  refine ⟨m,2*n,?_,?_,by omega,le_rfl,?_⟩
  · unfold width; rw [show reps p*(2*n) = 2*(reps p*n) by ring]; omega
  · unfold time; split
    · omega
    apply le_trans _ low
    apply Nat.mul_le_mul_left
    unfold roundCost
    rw [show reps p*(2*n) = 2*(reps p*n) by ring]
    omega
  · nlinarith [Nat.mul_le_mul_right n high.le,show 0 ≤ pages m*L*n from Nat.zero_le _]

def Strong {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    (E : J → X → Y) (p k : ℕ) :=
  (∀ (R : Type) [Fintype R] (v : Vec (I × X) Y R),
    (univ.filter fun t : I → J => tol p/2 ≤ prob (read E t) v).card * 2^(2*k)
      ≤ Fintype.card (I → J)) ∧
  (∀ (A D U R : Type) [Fintype A] [Fintype D] [Fintype U] [Fintype R]
    (Ks : U → Network A D (I × X) Y R),
    Fintype.card U * (k+1) ^ (2 * Fintype.card A * Fintype.card D) ≤ 2^k →
    (attainable Ks (read E) (tol p)).card * 2^k ≤ 2 * Fintype.card (I → J))

theorem capacityBound {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [Nonempty I] [Nonempty J] [Nonempty X] {E : J → X → Y} {p M : ℕ}
    (sep : distant E (tol p/8)) (card : 2^M ≤ Fintype.card J) (mat : factor p ≤ M) :
    Strong (I:=I) E p (gain p (Fintype.card I) M) := by
  have a := (credit mat (Fintype.card_pos (α:=I))).1
  exact ⟨fun _ _ v => listRate sep card a v, fun _ _ _ _ _ _ _ _ Ks cap => postRate sep card a Ks cap⟩

theorem combined {L d p n : ℕ} [NeZero n] (budget : 4+8*(reps p*n) ≤ L)
    (big : factor p ≤ Nat.log 2 n * n)
    (pos : 1 ≤ d) (limit : d ≤ 2^(L-(4+8*(reps p*n)))) :
    ∃ (m b k : ℕ) (sh : Fin b ↪ Fin (2*n)),
      width m (reps p) (2*n) ≤ L ∧
      d*n*(Nat.log 2 n * n) ≤ 512*L*((k+1)*factor p) ∧
      (∀ t : Addr m → Block (2*n) b, Cost m (reps p) (2*n) d
        (store fun a x => repeatBlock (reps p) (quad sh) (t a) x)) ∧
      Strong (I:=Addr m) (repeatBlock (reps p) (quad sh)) p k ∧
      Strong (I:=Addr m)
        (extend (Grid (reps p) (2*n) × Bits 4) (repeatBlock (reps p) (quad sh))) p k := by
  obtain ⟨m,b,Hm⟩ := design budget (NeZero.pos n) pos limit
  let sh : Fin b ↪ Fin (2*n) := Fin.castLEEmb Hm.bounded
  obtain ⟨calcCost,sep1,sep2⟩ := parallelG m p sh
  have mat := big.trans (Nat.le_mul_of_pos_right _ Hm.pos)
  have card := blockBits n b
  refine ⟨m,b,_,sh,Hm.fit,?_, fun t => (calcCost t).slack Hm.cost,
    capacityBound sep1 card mat, capacityBound sep2 card mat⟩
  have e := credit mat (Fintype.card_pos (α:=Addr m))
  rw [pages_eq] at e ⊢
  calc
    _ ≤ 512*L*(pages m*b)*(Nat.log 2 n*n) := Nat.mul_le_mul_right _ Hm.pay
    _ = 512*L*(pages m*(Nat.log 2 n*n*b)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ e.2.le

/-- Full-domain graph targets. Arbitrary additional spectator labels are
permitted, including the original XOR output in a Choi test. -/
theorem allTables (q p w : ℕ) (large : factor p ≤ w) (V : Type) [Fintype V] [Nonempty V] :
    Strong (I:=Bits q) (symbol (J:=Bits w)) p (gain p (2^q) w) ∧
    Strong (I:=Bits q) (extend V (symbol (J:=Bits w))) p (gain p (2^q) w) := by
  have c (n) : Fintype.card (Bits n) = 2^n := by simp [Bits,Bit,ZMod.card]
  have h := distinct (J:=Bits w) p
  rw [← c q]
  exact ⟨capacityBound h (c w).ge large, capacityBound (extend_sep h) (c w).ge large⟩

end Capacity
end
