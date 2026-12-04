import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_9755_aux.MajoritySigns
abbrev X := BitVec 10
def maj (a b c : Bool) : Bool := (a && b) || (c && (a || b))
def graph (x : X) : Bool := ((x &&& 17) == 17) || ((x &&& 33) == 33) || ((x &&& 6) == 6) || ((x &&& 66) == 66) || ((x &&& 12) == 12) || ((x &&& 132) == 132) || ((x &&& 24) == 24) || ((x &&& 264) == 264) || ((x &&& 528) == 528) || ((x &&& 160) == 160) || ((x &&& 288) == 288) || ((x &&& 320) == 320) || ((x &&& 576) == 576) || ((x &&& 640) == 640)
def twoRaw (x : X) : Bool :=
  maj (((((x &&& 64) != 0)) && (((x &&& 770) != 0))) || ((((x &&& 308) != 0) || (!(((x &&& 8) == 8)))) && (((x &&& 138) != 0) || (!(((x &&& 4) == 4))))))
    (((((x &&& 16) != 0)) && (((x &&& 521) != 0))) || ((((x &&& 40) != 0)) && (((x &&& 385) != 0))))
    (((((x &&& 132) != 0)) && (((x &&& 548) != 0))) || ((((x &&& 68) != 0)) && (((x &&& 774) != 0))))
theorem twoRaw_exact (x : X) : twoRaw x = graph x := by
  simp only [twoRaw,graph,maj]
  bv_decide
def oneNor (x : X) : Bool :=
  maj (((((x &&& 64) != 0)) && (((x &&& 770) != 0))) || ((((x &&& 308) != 0) || (!(((x &&& 4) == 4) || ((x &&& 8) == 8)))) && (((x &&& 138) != 0) || (!(((x &&& 4) == 4) || ((x &&& 8) == 8))))))
    (((((x &&& 16) != 0)) && (((x &&& 521) != 0))) || ((((x &&& 40) != 0)) && (((x &&& 385) != 0))))
    (((((x &&& 132) != 0)) && (((x &&& 548) != 0))) || ((((x &&& 68) != 0)) && (((x &&& 770) != 0))))
theorem oneNor_exact (x : X) : oneNor x = graph x := by
  simp only [oneNor,graph,maj]
  bv_decide
end PEqualNP.Outside.L_meta_9755_aux.MajoritySigns
