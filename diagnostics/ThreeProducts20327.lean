import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_20327.ThreeProducts

abbrev W := BitVec 64

def source (p : BitVec 16) : W :=
  (if p.getLsbD 0 then 255 else 0) |||
  (if p.getLsbD 1 then 65280 else 0) |||
  (if p.getLsbD 2 then 16711680 else 0) |||
  (if p.getLsbD 3 then 4278190080 else 0) |||
  (if p.getLsbD 4 then 1095216660480 else 0) |||
  (if p.getLsbD 5 then 280375465082880 else 0) |||
  (if p.getLsbD 6 then 71776119061217280 else 0) |||
  (if p.getLsbD 7 then 18374686479671623680 else 0) |||
  (if p.getLsbD 8 then 72340172838076673 else 0) |||
  (if p.getLsbD 9 then 144680345676153346 else 0) |||
  (if p.getLsbD 10 then 289360691352306692 else 0) |||
  (if p.getLsbD 11 then 578721382704613384 else 0) |||
  (if p.getLsbD 12 then 1157442765409226768 else 0) |||
  (if p.getLsbD 13 then 2314885530818453536 else 0) |||
  (if p.getLsbD 14 then 4629771061636907072 else 0) |||
  (if p.getLsbD 15 then 9259542123273814144 else 0)

def takeWord (b : Bool) (w : W) : W := if b then w else 0

def output (a b c d e f g : BitVec 16) (s : BitVec 9) : W :=
  let x := source a &&& source b
  let y := (source c ||| takeWord (s.getLsbD 0) x) &&&
    (source d ||| takeWord (s.getLsbD 1) x)
  let z := (source e ||| takeWord (s.getLsbD 2) x ||| takeWord (s.getLsbD 3) y) &&&
    (source f ||| takeWord (s.getLsbD 4) x ||| takeWord (s.getLsbD 5) y)
  source g ||| takeWord (s.getLsbD 6) x ||| takeWord (s.getLsbD 7) y ||| takeWord (s.getLsbD 8) z

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem three_impossible (a b c d e f g : BitVec 16) (s : BitVec 9) :
    output a b c d e f g s ≠ 11871860300395540620 := by
  unfold output source takeWord
  bv_decide

end PEqualNP.Outside.L_meta_20327.ThreeProducts
