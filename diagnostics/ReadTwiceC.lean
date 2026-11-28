import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.RailLattice

inductive Shape where
  | free | plus | minus | cutAnd | cutOr
  deriving DecidableEq
instance : Fintype Shape where
  elems := {.free, .plus, .minus, .cutAnd, .cutOr}
  complete x := by cases x <;> decide
inductive Table where
  | zero | one | pos | neg | both | either
  deriving DecidableEq
instance : Fintype Table where
  elems := {.zero, .one, .pos, .neg, .both, .either}
  complete x := by cases x <;> decide
def eval : Table → Bool → Bool → Bool
  | .zero,_,_ => false
  | .one,_,_ => true
  | .pos,p,_ => p
  | .neg,_,n => n
  | .both,p,n => p && n
  | .either,p,n => p || n
def op (o a b : Bool) := if o then a || b else a && b
def allowed : Shape → Table → Bool
  | _,.zero | _,.one => true
  | .plus,.pos | .minus,.neg => true
  | .cutAnd,.pos | .cutAnd,.neg | .cutAnd,.both => true
  | .cutOr,.pos | .cutOr,.neg | .cutOr,.either => true
  | _,_ => false
def merge (o : Bool) : Shape → Shape → Option Shape
  | .free,s | s,.free => some s
  | .plus,.plus => some .plus
  | .minus,.minus => some .minus
  | .plus,.minus | .minus,.plus => some (if o then .cutOr else .cutAnd)
  | _,_ => none
def replacement : Shape → Bool
  | .cutOr => true
  | _ => false
set_option maxHeartbeats 2000000 in
theorem gateTable : ∀ o a b c u v, merge o a b=some c →
    allowed a u=true → allowed b v=true →
    ∃ w, allowed c w=true ∧ ∀ p n, eval w p n=op o (eval u p n) (eval v p n) := by
  decide +kernel
theorem eliminate : ∀ a u, allowed a u=true →
    (eval u false true=true → eval u true false=true) →
    ∀ p, eval u p (replacement a) = eval u p (!p) := by decide +kernel

inductive Formula (V : Type) where
  | bit (b : Bool)
  | lit (v : V) (negative : Bool)
  | gate (o : Bool) (left right : Formula V)

variable {V : Type} [DecidableEq V]
def plug (v : V) (x : V → Bool) (p n : Bool) : Formula V → Bool
  | .bit b => b
  | .lit w neg => if w=v then (if neg then n else p) else (if neg then !(x w) else x w)
  | .gate o a b => op o (plug v x p n a) (plug v x p n b)
def classified (v : V) : Formula V → Option Shape
  | .bit _ => some .free
  | .lit w n => some (if w=v then (if n then .minus else .plus) else .free)
  | .gate o a b => do
    let A ← classified v a
    let B ← classified v b
    merge o A B
theorem classifySound (v : V) (x : V → Bool) (f : Formula V) (s : Shape)
    (good : classified v f=some s) :
    ∃ w, allowed s w=true ∧ ∀ p n, plug v x p n f=eval w p n := by
  induction f generalizing s with
  | bit b =>
    simp only [classified,Option.some.injEq] at good
    subst s
    cases b
    · exact ⟨.zero,rfl,fun _ _ => rfl⟩
    · exact ⟨.one,rfl,fun _ _ => rfl⟩
  | lit w n =>
    by_cases eq : w=v
    · subst w
      cases n <;> simp [classified] at good <;> subst s
      · exact ⟨.pos,rfl,by simp [plug,eval]⟩
      · exact ⟨.neg,rfl,by simp [plug,eval]⟩
    · simp [classified,eq] at good
      subst s
      cases neg : n <;> cases b : x w
      · exact ⟨.zero,rfl,by simp [plug,eq,b,eval]⟩
      · exact ⟨.one,rfl,by simp [plug,eq,b,eval]⟩
      · exact ⟨.one,rfl,by simp [plug,eq,b,eval]⟩
      · exact ⟨.zero,rfl,by simp [plug,eq,b,eval]⟩
  | gate o a b left right =>
    cases h : classified v a with
    | none => simp [classified,h] at good
    | some A =>
      cases k : classified v b with
      | none => simp [classified,h,k] at good
      | some B =>
        have m : merge o A B=some s := by simpa [classified,h,k] using good
        obtain ⟨u,au,eu⟩ := left A h
        obtain ⟨t,atT,et⟩ := right B k
        obtain ⟨w,aw,ew⟩ := gateTable o A B s u t m au atT
        exact ⟨w,aw,fun p n => by simp only [plug,eu,et,ew]⟩
theorem replaceNegative {v : V} {f : Formula V} {s : Shape}
    (good : classified v f=some s)
    (monotone : ∀ x, plug v x false true f=true → plug v x true false f=true) :
    ∀ x p, plug v x p (replacement s) f = plug v x p (!p) f := by
  intro x p
  obtain ⟨u,au,conv⟩ := classifySound v x f s good
  rw [conv,conv]
  apply eliminate s u au _ p
  simpa only [←conv] using monotone x

def size : Formula V → Nat
  | .bit _ | .lit _ _ => 0
  | .gate _ a b => size a + size b + 1
def value (x : V → Bool) : Formula V → Bool
  | .bit b => b
  | .lit w n => if n then !(x w) else x w
  | .gate o a b => op o (value x a) (value x b)
def pin (v : V) (p : Bool) (x : V → Bool) : V → Bool := fun i => if i=v then p else x i
def erase (v : V) (p : Bool) : Formula V → Formula V
  | .bit b => .bit b
  | .lit w n => if w=v ∧ n=true then .bit p else .lit w n
  | .gate o a b => .gate o (erase v p a) (erase v p b)
def clean (v : V) : Formula V → Prop
  | .bit _ => True
  | .lit w n => w ≠ v ∨ n = false
  | .gate _ a b => clean v a ∧ clean v b
theorem pinned (v : V) (p : Bool) (x : V → Bool) (f : Formula V) :
    value (pin v p x) f = plug v x p (!p) f := by
  induction f with
  | bit => rfl
  | lit w n => by_cases h : w=v <;> cases n <;> simp [value,plug,pin,h]
  | gate o a b ha hb => simp only [value,plug,ha,hb]
theorem erasedValue (v : V) (b : Bool) (x : V → Bool) (f : Formula V) :
    value x (erase v b f) = plug v x (x v) b f := by
  induction f with
  | bit => rfl
  | lit w n => by_cases h : w=v <;> cases n <;> simp [erase,value,plug,h]
  | gate o a d ha hb => simp only [erase,value,plug,ha,hb]
theorem eraseSize (v : V) (b : Bool) (f : Formula V) : size (erase v b f)=size f := by
  induction f with
  | bit => rfl
  | lit w n => by_cases h : w=v ∧ n=true <;> simp [erase,size,h]
  | gate o a d ha hb => simp only [erase,size,ha,hb]
theorem cleanErase (v w : V) (b : Bool) (f : Formula V) (ok : w=v ∨ clean w f) :
    clean w (erase v b f) := by
  induction f with
  | bit => trivial
  | lit u n =>
    change clean w (if u=v ∧ n=true then .bit b else .lit u n)
    by_cases hit : u=v ∧ n=true
    · rw [if_pos hit]
      trivial
    · rw [if_neg hit]
      rcases ok with wv|already
      · change u ≠ w ∨ n=false
        by_cases equal : u=w
        · right
          have noTrue : n ≠ true := fun high => hit ⟨equal.trans wv,high⟩
          cases n <;> simp_all
        · exact Or.inl equal
      · exact already
  | gate o a d ha hb =>
    rcases ok with rfl|ok
    · exact ⟨ha (Or.inl rfl),hb (Or.inl rfl)⟩
    · exact ⟨ha (Or.inr ok.1),hb (Or.inr ok.2)⟩
theorem otherClass {v w : V} (ne : w ≠ v) (b : Bool) (f : Formula V) :
    classified w (erase v b f) = classified w f := by
  induction f with
  | bit => rfl
  | lit u n =>
    by_cases h : u=v
    · subst u
      cases n <;> simp [erase,classified,Ne.symm ne]
    · simp [erase,h]
  | gate o a d ha hb => simp [erase,classified,ha,hb]
def Increasing (f : Formula V) : Prop :=
  ∀ x y : V → Bool, (∀ i, x i=true → y i=true) → value x f=true → value y f=true
theorem oneErase {v : V} {f : Formula V} {s : Shape}
    (good : classified v f=some s) (inc : Increasing f) (x : V → Bool) :
    value x (erase v (replacement s) f) = value x f := by
  have uni (y : V → Bool) : plug v y false true f=true → plug v y true false f=true := by
    have h := inc (pin v false y) (pin v true y) (fun i => by
      by_cases e : i=v <;> simp [pin,e])
    simpa only [pinned,Bool.not_false,Bool.not_true] using h
  have base : pin v (x v) x=x := by funext i; by_cases h : i=v <;> simp [pin,h]
  rw [erasedValue,replaceNegative good uni]
  rw [←pinned,base]
theorem eraseList (xs : List V) (f : Formula V)
    (inc : Increasing f) (ok : ∀ v∈xs, ∃ s, classified v f=some s) :
    ∃ g, size g=size f ∧ (∀ x,value x g=value x f) ∧
      (∀ w, w∈xs ∨ clean w f → clean w g) := by
  classical
  induction xs generalizing f with
  | nil => exact ⟨f,rfl,fun _ => rfl,by simp⟩
  | cons v vs ih =>
    obtain ⟨s,hs⟩ := ok v List.mem_cons_self
    let h := erase v (replacement s) f
    have ev : ∀ x,value x h=value x f := oneErase hs inc
    have fresh : Increasing h := by
      intro x y le pos
      rw [ev] at pos ⊢
      exact inc x y le pos
    by_cases repeatV : v∈vs
    · obtain ⟨g,sz,gval,cl⟩ := ih f inc (fun u m => ok u (List.mem_cons_of_mem _ m))
      refine ⟨g,sz,gval,?_⟩
      intro w m
      rcases m with m|m
      · rcases List.mem_cons.mp m with rfl|t
        · exact cl _ (Or.inl repeatV)
        · exact cl _ (Or.inl t)
      · exact cl _ (Or.inr m)
    · have other : ∀ u∈vs, ∃ s, classified u h=some s := by
        intro u hu
        have ne : u ≠ v := fun e => repeatV (e ▸ hu)
        obtain ⟨t,ht⟩ := ok u (List.mem_cons_of_mem _ hu)
        exact ⟨t,(otherClass ne (replacement s) f).trans ht⟩
      obtain ⟨g,sz,gval,cl⟩ := ih h fresh other
      refine ⟨g,sz.trans (eraseSize v _ f),fun x => (gval x).trans (ev x),?_⟩
      intro w mw
      rcases mw with m|m
      · rcases List.mem_cons.mp m with e|e
        · exact cl w (Or.inr (cleanErase v w _ f (Or.inl e)))
        · exact cl w (Or.inl e)
      · exact cl w (Or.inr (cleanErase v w _ f (Or.inr m)))

inductive Count where
  | zero | single | many
  deriving DecidableEq
instance : Fintype Count where
  elems := {.zero, .single, .many}
  complete x := by cases x <;> decide

def capped : Nat → Count
  | 0 => .zero
  | 1 => .single
  | _+2 => .many
def addCap : Count → Count → Count
  | .zero,b => b
  | a,.zero => a
  | _,_ => .many
theorem cap_add (a b : Nat) : capped (a+b) = addCap (capped a) (capped b) := by
  cases a with
  | zero => simp [capped,addCap]
  | succ a =>
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b =>
        cases b <;> simp [Nat.succ_add,capped,addCap]
    | succ a =>
      cases b with
      | zero => rfl
      | succ b =>
        cases b <;> simp [Nat.succ_add,capped,addCap]

def occurrences (v : V) (neg : Bool) : Formula V → Nat
  | .bit _ => 0
  | .lit u n => if v=u ∧ neg=n then 1 else 0
  | .gate _ a b => occurrences v neg a + occurrences v neg b
def respects : Count → Count → Option Shape → Bool
  | .zero,.zero,s => s == some .free
  | .zero,_,s => s == some .minus
  | _,.zero,s => s == some .plus
  | .single,.single,s => s == some .cutAnd || s == some .cutOr
  | _,_,_ => true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem mergeRespects : ∀ (o : Bool) (p n q m : Count) (a b : Option Shape),
    respects p n a=true → respects q m b=true →
    respects (addCap p q) (addCap n m) (a.bind (fun A => b.bind (merge o A)))=true := by
  decide +kernel

theorem classifyCounts (v : V) (f : Formula V) :
    respects (capped (occurrences v false f)) (capped (occurrences v true f)) (classified v f)=true := by
  induction f with
  | bit b => rfl
  | lit w n =>
    by_cases h : v=w
    · subst w
      cases n <;> simp [occurrences,classified,capped,respects]
    · cases n <;> simp [occurrences,classified,h,Ne.symm h,capped,respects]
  | gate o a b ha hb =>
    simp only [occurrences,cap_add]
    exact mergeRespects o _ _ _ _ _ _ ha hb

theorem countsSome (p n : Nat) (s : Option Shape)
    (cost : p+n ≤ 2) (typed : respects (capped p) (capped n) s=true) : ∃ h,s=some h := by
  cases s with
  | some h => exact ⟨h,rfl⟩
  | none =>
    cases p with
    | zero =>
      cases n with
      | zero => contradiction
      | succ n => cases n <;> contradiction
    | succ p =>
      cases p with
      | zero =>
        cases n with
        | zero => contradiction
        | succ n => cases n with
          | zero => contradiction
          | succ n => omega
      | succ p =>
        cases n with
        | zero => contradiction
        | succ n => omega

theorem eraseTwice (xs : List V) (f : Formula V) (monoH : Increasing f)
    (count : ∀ v∈xs, occurrences v false f + occurrences v true f ≤ 2) :
    ∃ g, size g=size f ∧ (∀ x,value x g=value x f) ∧
      (∀ w, w∈xs ∨ clean w f → clean w g) := by
  apply eraseList xs f monoH
  intro v hv
  exact countsSome _ _ _ (count v hv) (classifyCounts v f)

end PEqualNP.Outside.L_meta_9753.RailLattice
