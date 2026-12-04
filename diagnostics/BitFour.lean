import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.AigFour139240
abbrev W := BitVec 16
abbrev Ix := BitVec 5
def mux : List W → BitVec 4 → W
  | [],_ => 0
  | a::rest,i => if i=0 then a else mux rest (i-1)
def sel (w : List W) (i : Ix) : W :=
  let a := mux w (i.truncate 4)
  if i.getLsbD 4 then ~~~a else a
def push (w : List W) (a b : Ix) : List W := (sel w a &&& sel w b) :: w
def raw : List W := [0xaaaa,0xcccc,0xf0f0,0xff00,0]
def hit (t : W) (w : List W) : Bool := w.any fun v => v == t || ~~~v == t
def seven (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Ix) := (push (push (push (push (push (push (push raw a0 b0) a1 b1) a2 b2) a3 b3) a4 b4) a5 b5) a6 b6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem noSeven (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Ix) : hit 0x1c20 (seven a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = false ∧ hit 0x1e20 (seven a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = false := by
  simp only [hit, seven, push, raw, List.any_cons, List.any_nil, Bool.or_false, sel, mux]
  bv_decide (config := { timeout := 100 })
end PEqualNP.Outside.AigFour139240
