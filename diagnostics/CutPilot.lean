import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_9755_aux.SplitBounds
abbrev X := BitVec 10
structure Trio where
  a : X
  b : X
  c : X
  d : X
  e : X
  f : X
def term (a b x : X) : Bool := ((a &&& x) != 0) && ((b &&& x) != 0)
def side (s : Trio) (x : X) : Bool := term s.a s.b x || term s.c s.d x || term s.e s.f x
def positives (s : Trio) : Bool := side s 17 && side s 33 && side s 6 && side s 66 && side s 12 && side s 132 && side s 24 && side s 264 && side s 528 && side s 160 && side s 288 && side s 320 && side s 576 && side s 640
def cut0 (f : X → Bool) : Bool := f 50 || f 69 || f 116 || f 201 || f 276
private theorem cut0_sound (s : Trio) (h : positives s = true) : cut0 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut0,side,term] at h ⊢
  bv_decide
def cut10 (f : X → Bool) : Bool := f 50 || f 69 || f 276 || f 523 || f 548
private theorem cut10_sound (s : Trio) (h : positives s = true) : cut10 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut10,side,term] at h ⊢
  bv_decide
end PEqualNP.Outside.L_meta_9755_aux.SplitBounds
