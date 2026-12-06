import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_772_aux.Matching
open Finset

def contains {m : Nat} (x : Finset (Fin m × Bool)) : Prop :=
  ∃ a,(a,false)∈x ∧ (a,true)∈x

theorem everyMask {m g : Nat} (E : Finset (Fin m × Bool)) (i : Fin m × Bool)
    (cnt : E.card=g+2) (mem : i∈E)
    (simple : ∀ a∈E,∀ b∈E,a.1=b.1 → a=b) :
    ∃ x y : Finset (Fin m × Bool), x.card=2 ∧ y.card=2+g ∧ contains x ∧ ¬contains y ∧
      x\y={i} ∧ (x\y)∪(y\x)=E := by
  classical
  let j : Fin m × Bool := (i.1,!i.2)
  have ne : i≠j := by
    intro h
    have eq:=congrArg Prod.snd h
    change i.2 = !i.2 at eq
    cases i.2 <;> simp_all
  have outside : j∉E := fun hj => ne (simple i mem j hj rfl)
  let x : Finset (Fin m × Bool) := {i,j}
  let y := insert j (E.erase i)
  have nin : j∉ E.erase i := fun h=>outside (mem_erase.mp h).2
  have iy : i∉y := by simp [y,ne]
  have jj : j∈y := mem_insert_self _ _
  have xc : x.card=2 := by simp [x,ne]
  have yc : y.card=2+g := by dsimp [y];rw [card_insert_of_notMem nin,card_erase_of_mem mem,cnt];omega
  have pos : contains x := by
    refine ⟨i.1,?_⟩
    obtain ⟨p,b⟩:=i
    cases b <;> simp [x,j]
  have neg : ¬contains y := by
    rintro ⟨p,h0,h1⟩
    have fixed (b : Bool) (h : (p,b)∈E.erase i) : p≠i.1 := by
      intro eq
      exact (mem_erase.mp h).1 (simple _ (mem_erase.mp h).2 i mem eq)
    rcases mem_insert.mp h0 with a|a <;> rcases mem_insert.mp h1 with b|b
    · exact Bool.false_ne_true (congrArg Prod.snd (a.trans b.symm))
    · exact fixed true b (congrArg Prod.fst a)
    · exact fixed false a (congrArg Prod.fst b)
    · have eq:=simple _ (mem_erase.mp a).2 _ (mem_erase.mp b).2 rfl
      exact Bool.false_ne_true (congrArg Prod.snd eq)
  have diff : x\y={i} := by
    ext z
    by_cases a:z=i <;> by_cases b:z=j <;> simp_all [x]
  refine ⟨x,y,xc,yc,pos,neg,diff,?_⟩
  rw [diff]
  ext z
  by_cases a:z=i <;> by_cases b:z=j <;> simp_all [y,x]

end PEqualNP.Outside.L_clb_772_aux.Matching
namespace PEqualNP.Outside.L_clb_772_aux.Walk

abbrev L := Fin 5 × Bool
def eval (p : L) (z : Nat) : Bool := z.testBit p.1.val == p.2
def f (z : Nat) : Bool := z.testBit 0 || z.testBit 3 || z.testBit 4
def gate (andGate a b : Bool) := if andGate then a && b else a || b
def fits (rows : List Nat) (op : Bool) (p q : L) :=
  rows.all (fun z=>gate op (eval p z) (eval q z)==f z)
def lowerRows : List Nat := [1,2,4,8,16]
def upperRows : List Nat := [3,5,9,17,6,10,18,12,20,24]
def atX (bottom : Bool) (p : L) :=
  if p.2 then Nat.testBit 1 p.1.val else bottom && !(Nat.testBit 1 p.1.val)
def atY (bottom : Bool) (p : L) :=
  if p.2 then Nat.testBit 6 p.1.val else bottom || !(Nat.testBit 6 p.1.val)
theorem attained :
    fits lowerRows true (1,false) (2,false) = true ∧
    fits upperRows false (1,false) (2,false) = true := by decide
theorem noOptimalWalk : ∀ (bottom op : Bool) (p q : L),
    fits (if bottom then lowerRows else upperRows) op p q=true →
    gate op (atX bottom p) (atX bottom q)=true →
    gate op (atY bottom p) (atY bottom q)=true := by decide
end PEqualNP.Outside.L_clb_772_aux.Walk
