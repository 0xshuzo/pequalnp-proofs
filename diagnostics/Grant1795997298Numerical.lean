import PEqualNP.Defs
import Mathlib

namespace P19004.CoreCode
abbrev V := BitVec 11
def allRows : V := 2047
def part (x a : V) : V := if x &&& a = x then a else allRows
def rawList : List V := [579,332,240,1157,1298,1576]

def meet (x : V) (bank : List V) : V := bank.foldr (fun w z => part x w &&& z) allRows
def good (bank : List V) (v : V) : Prop := meet v bank = v

def four (a b c d e f g h : V) : Prop :=
  let l0 := rawList
  let l1 := (a ||| b) :: l0
  let l2 := (c ||| d) :: l1
  let l3 := (e ||| f) :: l2
  let l4 := (g ||| h) :: l3
  good l0 a ∧ good l0 b ∧ good l1 c ∧ good l1 d ∧ good l2 e ∧ good l2 f ∧
  good l3 g ∧ good l3 h ∧ good l4 63

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noFour (a b c d e f g h : V) : ¬four a b c d e f g h := by
  simp only [four,good,meet,rawList,List.foldr_cons,List.foldr_nil,part,allRows]
  bv_decide
end P19004.CoreCode
