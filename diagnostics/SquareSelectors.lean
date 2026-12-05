import Std.Tactic.BVDecide

namespace SquareSelectors
abbrev Mask := BitVec 16
def one0 : Mask := 43690
def one1 : Mask := 52428
def one2 : Mask := 61680
def one3 : Mask := 65280
def pin (on off : Bool) (m : Mask) : Mask :=
  (if on then m else 65535) &&& (if off then ~~~m else 65535)
def face (p n : BitVec 4) : Mask :=
  pin (p.getLsbD 0) (n.getLsbD 0) one0 &&&
  pin (p.getLsbD 1) (n.getLsbD 1) one1 &&&
  pin (p.getLsbD 2) (n.getLsbD 2) one2 &&&
  pin (p.getLsbD 3) (n.getLsbD 3) one3

def signed (v : Bool) (m : Mask) : Mask := if v then m else ~~~m

def selectable (T m : Mask) (a b : Bool) (u v : Mask) : Prop :=
    (T &&& signed a one0 &&& signed b u = 0) ∨
    (T &&& signed a one0 &&& signed (!b) v = 0) ∨
    (T &&& signed (!a) m &&& signed b u = 0) ∨
    (T &&& signed (!a) m &&& signed (!b) v = 0)

theorem overlapping (p n i j : BitVec 4) (a b : Bool)
    (weak : (face p n &&& ~~~face i j) &&& (one0 ^^^ one1) &&& (one0 ^^^ one2) = 0) :
    selectable (face p n &&& ~~~face i j) one1 a b one0 one2 := by
  simp only [selectable, signed, face, pin, one0, one1, one2, one3] at *
  bv_decide

theorem separated (p n i j : BitVec 4) (a b : Bool)
    (weak : (face p n &&& ~~~face i j) &&& (one0 ^^^ one1) &&& (one2 ^^^ one3) = 0) :
    selectable (face p n &&& ~~~face i j) one1 a b one2 one3 := by
  simp only [selectable, signed, face, pin, one0, one1, one2, one3] at *
  bv_decide

end SquareSelectors
