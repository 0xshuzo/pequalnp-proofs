import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_8577_aux.Tiny
abbrev Word := BitVec 64
def apply4 (o : BitVec 4) (a b : Word) : Word :=
  (if o.getLsbD 0 then ~~~a &&& ~~~b else 0) |||
  (if o.getLsbD 1 then ~~~a &&& b else 0) |||
  (if o.getLsbD 2 then a &&& ~~~b else 0) |||
  (if o.getLsbD 3 then a &&& b else 0)
def pick6 (v : BitVec 4)  : Word := (if v.getLsbD 3 then 0 else (if v.getLsbD 2 then (if v.getLsbD 1 then 0 else (if v.getLsbD 0 then 18446744069414584320 else 18446462603027742720)) else (if v.getLsbD 1 then (if v.getLsbD 0 then 18374966859414961920 else 17361641481138401520) else (if v.getLsbD 0 then 14757395258967641292 else 12297829382473034410))))
def pick7 (v : BitVec 4) (g6 : Word) : Word := (if v.getLsbD 3 then 0 else (if v.getLsbD 2 then (if v.getLsbD 1 then (if v.getLsbD 0 then 0 else g6) else (if v.getLsbD 0 then 18446744069414584320 else 18446462603027742720)) else (if v.getLsbD 1 then (if v.getLsbD 0 then 18374966859414961920 else 17361641481138401520) else (if v.getLsbD 0 then 14757395258967641292 else 12297829382473034410))))
def pick8 (v : BitVec 4) (g6 g7 : Word) : Word := (if v.getLsbD 3 then 0 else (if v.getLsbD 2 then (if v.getLsbD 1 then (if v.getLsbD 0 then g7 else g6) else (if v.getLsbD 0 then 18446744069414584320 else 18446462603027742720)) else (if v.getLsbD 1 then (if v.getLsbD 0 then 18374966859414961920 else 17361641481138401520) else (if v.getLsbD 0 then 14757395258967641292 else 12297829382473034410))))
def pick9 (v : BitVec 4) (g6 g7 g8 : Word) : Word := (if v.getLsbD 3 then (if v.getLsbD 2 then 0 else (if v.getLsbD 1 then 0 else (if v.getLsbD 0 then 0 else g8))) else (if v.getLsbD 2 then (if v.getLsbD 1 then (if v.getLsbD 0 then g7 else g6) else (if v.getLsbD 0 then 18446744069414584320 else 18446462603027742720)) else (if v.getLsbD 1 then (if v.getLsbD 0 then 18374966859414961920 else 17361641481138401520) else (if v.getLsbD 0 then 14757395258967641292 else 12297829382473034410))))
def pick10 (v : BitVec 4) (g6 g7 g8 g9 : Word) : Word := (if v.getLsbD 3 then (if v.getLsbD 2 then 0 else (if v.getLsbD 1 then 0 else (if v.getLsbD 0 then g9 else g8))) else (if v.getLsbD 2 then (if v.getLsbD 1 then (if v.getLsbD 0 then g7 else g6) else (if v.getLsbD 0 then 18446744069414584320 else 18446462603027742720)) else (if v.getLsbD 1 then (if v.getLsbD 0 then 18374966859414961920 else 17361641481138401520) else (if v.getLsbD 0 then 14757395258967641292 else 12297829382473034410))))
def pick11 (v : BitVec 4) (g6 g7 g8 g9 g10 : Word) : Word := (if v.getLsbD 3 then (if v.getLsbD 2 then 0 else (if v.getLsbD 1 then (if v.getLsbD 0 then 0 else g10) else (if v.getLsbD 0 then g9 else g8))) else (if v.getLsbD 2 then (if v.getLsbD 1 then (if v.getLsbD 0 then g7 else g6) else (if v.getLsbD 0 then 18446744069414584320 else 18446462603027742720)) else (if v.getLsbD 1 then (if v.getLsbD 0 then 18374966859414961920 else 17361641481138401520) else (if v.getLsbD 0 then 14757395258967641292 else 12297829382473034410))))
def pick12 (v : BitVec 4) (g6 g7 g8 g9 g10 g11 : Word) : Word := (if v.getLsbD 3 then (if v.getLsbD 2 then 0 else (if v.getLsbD 1 then (if v.getLsbD 0 then g11 else g10) else (if v.getLsbD 0 then g9 else g8))) else (if v.getLsbD 2 then (if v.getLsbD 1 then (if v.getLsbD 0 then g7 else g6) else (if v.getLsbD 0 then 18446744069414584320 else 18446462603027742720)) else (if v.getLsbD 1 then (if v.getLsbD 0 then 18374966859414961920 else 17361641481138401520) else (if v.getLsbD 0 then 14757395258967641292 else 12297829382473034410))))
def tape6 (a6 b6 o6 a7 b7 o7 a8 b8 o8 a9 b9 o9 a10 b10 o10 a11 b11 o11 : BitVec 4) : Word :=
  let g6:=apply4 o6 (pick6 a6 ) (pick6 b6 )
  let g7:=apply4 o7 (pick7 a7 g6) (pick7 b7 g6)
  let g8:=apply4 o8 (pick8 a8 g6 g7) (pick8 b8 g6 g7)
  let g9:=apply4 o9 (pick9 a9 g6 g7 g8) (pick9 b9 g6 g7 g8)
  let g10:=apply4 o10 (pick10 a10 g6 g7 g8 g9) (pick10 b10 g6 g7 g8 g9)
  let g11:=apply4 o11 (pick11 a11 g6 g7 g8 g9 g10) (pick11 b11 g6 g7 g8 g9 g10)
  g11
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no6 (a6 b6 o6 a7 b7 o7 a8 b8 o8 a9 b9 o9 a10 b10 o10 a11 b11 o11 : BitVec 4) : tape6 a6 b6 o6 a7 b7 o7 a8 b8 o8 a9 b9 o9 a10 b10 o10 a11 b11 o11 ≠ 18446738485953493192 := by
  unfold tape6 pick6 pick7 pick8 pick9 pick10 pick11 apply4
  bv_decide (config := { timeout := 120 })
end PEqualNP.Outside.L_meta_8577_aux.Tiny
