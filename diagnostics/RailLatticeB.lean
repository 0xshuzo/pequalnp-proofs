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

end PEqualNP.Outside.L_meta_9753.RailLattice
