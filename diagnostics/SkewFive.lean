import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_9755_aux.SkewFive
abbrev X := BitVec 10
def rectangle (u v x : X) : Bool := ((u &&& x) != 0) && ((v &&& x) != 0)
def maj (a b c : Bool) : Bool := (a && b) || (c && (a || b))
def program (a0 a1 b0 b1 c0 c1 c2 c3 c4 c5 x : X) : Bool :=
  maj (rectangle a0 a1 x) (rectangle b0 b1 x) (rectangle c0 c1 x || rectangle c2 c3 x || rectangle c4 c5 x)
def graph (x : X) : Bool := ((x &&& 17) == 17) || ((x &&& 33) == 33) || ((x &&& 6) == 6) || ((x &&& 66) == 66) || ((x &&& 12) == 12) || ((x &&& 132) == 132) || ((x &&& 24) == 24) || ((x &&& 264) == 264) || ((x &&& 528) == 528) || ((x &&& 160) == 160) || ((x &&& 288) == 288) || ((x &&& 320) == 320) || ((x &&& 576) == 576) || ((x &&& 640) == 640)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem obstruction (a0 a1 b0 b1 c0 c1 c2 c3 c4 c5 : X) (h : ∀ x, program a0 a1 b0 b1 c0 c1 c2 c3 c4 c5 x = graph x) : False := by
  have h17 := h 17
  have h33 := h 33
  have h6 := h 6
  have h66 := h 66
  have h12 := h 12
  have h132 := h 132
  have h24 := h 24
  have h264 := h 264
  have h528 := h 528
  have h160 := h 160
  have h288 := h 288
  have h320 := h 320
  have h576 := h 576
  have h640 := h 640
  have h50 := h 50
  have h69 := h 69
  have h104 := h 104
  have h116 := h 116
  have h139 := h 139
  have h201 := h 201
  have h208 := h 208
  have h276 := h 276
  have h387 := h 387
  have h402 := h 402
  have h523 := h 523
  have h548 := h 548
  have h554 := h 554
  have h771 := h 771
  have h773 := h 773
  clear h
  simp only [program,maj,rectangle,graph] at *
  bv_decide (config := {timeout := 240})

def four (x : X) : Bool := maj
    (rectangle 48 1 x)
    (rectangle 973 621 x)
    (rectangle 256 104 x || rectangle 128 548 x || rectangle 80 514 x || rectangle 20 10 x)
theorem four_exact (x : X) : four x = graph x := by
  simp only [four,rectangle,maj,graph]
  bv_decide
def three (x : X) : Bool := maj
    (rectangle 453 387 x)
    (rectangle 512 208 x || rectangle 8 276 x)
    (rectangle 96 770 x || rectangle 48 521 x || rectangle 36 138 x)
theorem three_exact (x : X) : three x = graph x := by
  simp only [three,rectangle,maj,graph]
  bv_decide

end PEqualNP.Outside.L_meta_9755_aux.SkewFive
