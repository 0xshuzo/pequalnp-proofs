import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_9755_aux.CubeMeeting
abbrev X := BitVec 10
structure Six where
  a : X
  b : X
  c : X
  d : X
  e : X
  f : X
def contains (s : Six) (x : X) : Bool :=
  ((s.a &&& s.c &&& s.e) == x) ||
  ((s.a &&& s.c &&& s.f) == x) ||
  ((s.a &&& s.d &&& s.e) == x) ||
  ((s.a &&& s.d &&& s.f) == x) ||
  ((s.b &&& s.c &&& s.e) == x) ||
  ((s.b &&& s.c &&& s.f) == x) ||
  ((s.b &&& s.d &&& s.e) == x) ||
  ((s.b &&& s.d &&& s.f) == x)
def covers (s t : Six) : Bool :=
  (contains s 50 || contains t 50) &&
  (contains s 69 || contains t 69) &&
  (contains s 104 || contains t 104) &&
  (contains s 116 || contains t 116) &&
  (contains s 139 || contains t 139) &&
  (contains s 201 || contains t 201) &&
  (contains s 208 || contains t 208) &&
  (contains s 276 || contains t 276) &&
  (contains s 387 || contains t 387) &&
  (contains s 402 || contains t 402) &&
  (contains s 523 || contains t 523) &&
  (contains s 548 || contains t 548) &&
  (contains s 554 || contains t 554) &&
  (contains s 771 || contains t 771) &&
  (contains s 773 || contains t 773)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem obstruction (s t : Six) : covers s t = false := by
  rcases s with ⟨a,b,c,d,e,f⟩
  rcases t with ⟨g,h,i,j,k,l⟩
  simp only [covers,contains]
  bv_decide (config := {timeout := 240})
end PEqualNP.Outside.L_meta_9755_aux.CubeMeeting
