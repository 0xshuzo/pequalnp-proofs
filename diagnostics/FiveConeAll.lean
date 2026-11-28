import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.FiveCones
set_option maxRecDepth 16384
abbrev Sig := BitVec 1024
def pin (i : Nat) : Sig := let k := 2 ^ i; BitVec.ofNat 1024 (((2^1024-1)/(2^k+1))*2^k)
inductive Form
  | f | t | p (n : Nat) | a (x y : Form) | o (x y : Form)
def cost : Form → Nat | .f | .t | .p _ => 0 | .a x y | .o x y => cost x + cost y + 1
def val : Form → Sig | .f => 0 | .t => ~~~(0 : Sig) | .p i => pin i | .a x y => val x &&& val y | .o x y => val x ||| val y
def goodPins : Form → Bool | .f | .t => true | .p i => decide (i<10) | .a x y | .o x y => goodPins x && goodPins y
def target : Sig := (pin 0 &&& pin 4) ||| (pin 0 &&& pin 5) ||| (pin 1 &&& pin 2) ||| (pin 1 &&& pin 6) ||| (pin 2 &&& pin 3) ||| (pin 2 &&& pin 7) ||| (pin 3 &&& pin 4) ||| (pin 3 &&& pin 8) ||| (pin 4 &&& pin 9) ||| (pin 5 &&& pin 7) ||| (pin 5 &&& pin 8) ||| (pin 6 &&& pin 8) ||| (pin 6 &&& pin 9) ||| (pin 7 &&& pin 9)
def high (s : Nat) : Sig := (List.range 10).foldl (fun z i => if s.testBit i then z ||| pin i else z) 0
def count (s : Nat) : Nat := ((List.range 10).filter fun i => s.testBit i).length
def exceptional (s : Nat) := [31,167,313,334,355,595,689,710].contains s
def book : Array Form := #[
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 6) (.p 8)) (.a (.p 9) (.o (.p 4) (.o (.p 6) (.p 7))))),
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 8) (.o (.p 3) (.p 6))) (.a (.p 9) (.o (.p 6) (.p 7)))),.f,.f,.f,(.o (.a (.p 6) (.o (.p 8) (.p 9))) (.a (.p 7) (.o (.p 2) (.p 9)))),.f,(.a (.o (.p 6) (.p 7)) (.o (.p 9) (.a (.p 6) (.o (.p 1) (.p 8))))),(.a (.o (.p 6) (.p 7)) (.o (.p 9) (.a (.p 6) (.p 8)))),.f,
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 5) (.o (.p 7) (.p 8))) (.a (.p 9) (.o (.p 4) (.p 7)))),
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 7) (.o (.p 5) (.p 9))) (.a (.p 8) (.o (.p 3) (.p 5)))),.f,.f,.f,(.o (.a (.p 5) (.p 8)) (.a (.p 7) (.o (.p 2) (.o (.p 5) (.p 9))))),.f,(.o (.a (.p 5) (.p 8)) (.a (.p 7) (.o (.p 5) (.p 9)))),(.a (.o (.p 5) (.p 9)) (.o (.p 7) (.a (.p 5) (.o (.p 0) (.p 8))))),.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 3) (.o (.p 4) (.p 8))) (.a (.p 9) (.o (.p 4) (.p 7)))),.f,.f,.f,(.o (.a (.p 2) (.p 7)) (.a (.p 9) (.o (.p 4) (.p 7)))),.f,(.a (.p 9) (.o (.p 4) (.p 7))),(.o (.a (.p 0) (.p 4)) (.a (.p 9) (.o (.p 4) (.p 7)))),.f,
  .f,.f,.f,(.o (.a (.p 3) (.o (.p 2) (.p 8))) (.a (.p 7) (.o (.p 2) (.p 9)))),.f,(.o (.a (.p 3) (.p 8)) (.a (.p 7) (.p 9))),(.o (.a (.p 3) (.p 8)) (.a (.p 7) (.p 9))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 7) (.o (.p 2) (.p 9)))),(.a (.p 7) (.o (.p 2) (.p 9))),.f,(.a (.p 7) (.p 9)),.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 8) (.o (.p 5) (.p 6))) (.a (.p 9) (.o (.p 4) (.p 6)))),
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 6) (.p 9)) (.a (.p 8) (.o (.p 3) (.o (.p 5) (.p 6))))),.f,.f,.f,(.a (.o (.p 5) (.p 6)) (.o (.p 8) (.a (.p 6) (.p 9)))),.f,(.a (.o (.p 5) (.p 6)) (.o (.p 8) (.a (.p 6) (.o (.p 1) (.p 9))))),(.o (.a (.p 5) (.o (.p 0) (.p 8))) (.a (.p 6) (.o (.p 8) (.p 9)))),.f,
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,(.a (.o (.p 4) (.p 6)) (.o (.p 9) (.a (.p 6) (.p 8)))),.f,(.a (.o (.p 4) (.p 6)) (.o (.p 9) (.a (.p 6) (.o (.p 1) (.p 8))))),(.o (.a (.p 4) (.o (.p 0) (.p 9))) (.a (.p 6) (.o (.p 8) (.p 9)))),.f,
  .f,.f,.f,(.o (.a (.p 3) (.o (.p 2) (.p 8))) (.a (.p 6) (.o (.p 8) (.p 9)))),.f,(.a (.o (.p 3) (.p 6)) (.o (.p 8) (.a (.p 6) (.o (.p 1) (.p 9))))),(.a (.o (.p 3) (.p 6)) (.o (.p 8) (.a (.p 6) (.p 9)))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 6) (.o (.p 1) (.o (.p 8) (.p 9))))),(.a (.p 6) (.o (.p 8) (.p 9))),.f,(.a (.p 6) (.o (.p 1) (.o (.p 8) (.p 9)))),.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 4) (.o (.p 3) (.p 9))) (.a (.p 8) (.o (.p 3) (.p 5)))),.f,.f,.f,(.o (.a (.p 4) (.p 9)) (.a (.p 5) (.p 8))),.f,(.o (.a (.p 4) (.p 9)) (.a (.p 5) (.p 8))),(.o (.a (.p 4) (.o (.p 0) (.p 9))) (.a (.p 5) (.o (.p 0) (.p 8)))),.f,
  .f,.f,.f,(.o (.a (.p 2) (.p 3)) (.a (.p 8) (.o (.p 3) (.p 5)))),.f,(.a (.p 8) (.o (.p 3) (.p 5))),(.o (.a (.p 0) (.p 5)) (.a (.p 8) (.o (.p 3) (.p 5)))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 5) (.p 8))),(.a (.p 5) (.o (.p 0) (.p 8))),.f,(.a (.p 5) (.o (.p 0) (.p 8))),.f,.f,.f,
  .f,.f,.f,(.a (.o (.p 3) (.p 9)) (.o (.p 4) (.a (.p 3) (.o (.p 2) (.p 8))))),.f,(.o (.a (.p 3) (.p 8)) (.a (.p 4) (.o (.p 3) (.p 9)))),(.o (.a (.p 3) (.p 8)) (.a (.p 4) (.o (.p 0) (.o (.p 3) (.p 9))))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 4) (.p 9))),(.a (.p 4) (.o (.p 0) (.p 9))),.f,(.a (.p 4) (.o (.p 0) (.p 9))),.f,.f,.f,
  .f,(.o (.a (.p 1) (.p 2)) (.a (.p 3) (.o (.p 2) (.p 8)))),(.a (.p 3) (.o (.p 2) (.p 8))),.f,(.a (.p 3) (.p 8)),.f,.f,.f,(.a (.p 1) (.p 2)),.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 5) (.p 7)) (.a (.p 9) (.o (.p 4) (.o (.p 6) (.p 7))))),
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 5) (.p 7)) (.a (.p 9) (.o (.p 6) (.p 7)))),.f,.f,.f,(.a (.o (.p 6) (.p 7)) (.o (.p 9) (.a (.p 7) (.o (.p 2) (.p 5))))),.f,(.o (.a (.p 6) (.o (.p 1) (.p 9))) (.a (.p 7) (.o (.p 5) (.p 9)))),(.o (.a (.p 5) (.o (.p 0) (.p 7))) (.a (.p 9) (.o (.p 6) (.p 7)))),.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 3) (.p 4)) (.a (.p 9) (.o (.p 4) (.o (.p 6) (.p 7))))),.f,.f,.f,(.o (.a (.p 2) (.p 7)) (.a (.p 9) (.o (.p 4) (.o (.p 6) (.p 7))))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 9) (.o (.p 4) (.o (.p 6) (.p 7))))),(.o (.a (.p 0) (.p 4)) (.a (.p 9) (.o (.p 4) (.o (.p 6) (.p 7))))),.f,
  .f,.f,.f,(.o (.a (.p 2) (.o (.p 3) (.p 7))) (.a (.p 9) (.o (.p 6) (.p 7)))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 9) (.o (.p 6) (.p 7)))),(.a (.p 9) (.o (.p 6) (.p 7))),.f,.f,.f,(.o (.a (.p 2) (.p 7)) (.a (.p 9) (.o (.p 6) (.p 7)))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 9) (.o (.p 6) (.p 7)))),.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 4) (.o (.p 3) (.p 9))) (.a (.p 7) (.o (.p 5) (.p 9)))),.f,.f,.f,(.a (.o (.p 4) (.p 7)) (.o (.p 9) (.a (.p 7) (.o (.p 2) (.p 5))))),.f,(.a (.o (.p 4) (.p 7)) (.o (.p 9) (.a (.p 5) (.p 7)))),.f,.f,
  .f,.f,.f,(.o (.a (.p 2) (.p 3)) (.a (.p 7) (.o (.p 2) (.o (.p 5) (.p 9))))),.f,(.a (.p 7) (.o (.p 5) (.p 9))),(.o (.a (.p 0) (.p 5)) (.a (.p 7) (.o (.p 5) (.p 9)))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 7) (.o (.p 2) (.o (.p 5) (.p 9))))),(.o (.a (.p 0) (.p 5)) (.a (.p 7) (.o (.p 2) (.o (.p 5) (.p 9))))),.f,(.o (.a (.p 0) (.p 5)) (.a (.p 7) (.o (.p 5) (.p 9)))),.f,.f,.f,
  .f,.f,.f,.f,.f,(.o (.a (.p 3) (.p 4)) (.a (.p 9) (.o (.p 4) (.p 7)))),(.a (.o (.p 4) (.p 7)) (.o (.p 9) (.a (.p 4) (.o (.p 0) (.p 3))))),.f,.f,(.o (.a (.p 2) (.o (.p 1) (.p 7))) (.a (.p 9) (.o (.p 4) (.p 7)))),(.o (.a (.p 4) (.o (.p 0) (.p 9))) (.a (.p 7) (.o (.p 2) (.p 9)))),.f,(.o (.a (.p 0) (.p 4)) (.a (.p 9) (.o (.p 4) (.p 7)))),.f,.f,.f,
  .f,(.a (.o (.p 2) (.p 9)) (.o (.p 7) (.a (.p 2) (.o (.p 1) (.p 3))))),(.o (.a (.p 2) (.p 3)) (.a (.p 7) (.o (.p 2) (.p 9)))),.f,(.a (.p 7) (.p 9)),.f,.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 7) (.o (.p 2) (.p 9)))),.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 3) (.p 4)) (.a (.p 9) (.o (.p 4) (.p 6)))),.f,.f,.f,(.a (.p 9) (.o (.p 4) (.p 6))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 9) (.o (.p 4) (.p 6)))),(.o (.a (.p 0) (.o (.p 4) (.p 5))) (.a (.p 9) (.o (.p 4) (.p 6)))),.f,
  .f,.f,.f,(.o (.a (.p 2) (.p 3)) (.a (.p 6) (.p 9))),.f,(.a (.p 6) (.o (.p 1) (.p 9))),(.o (.a (.p 0) (.p 5)) (.a (.p 6) (.p 9))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 6) (.o (.p 1) (.p 9)))),(.o (.a (.p 0) (.p 5)) (.a (.p 6) (.p 9))),.f,(.o (.a (.p 0) (.p 5)) (.a (.p 6) (.o (.p 1) (.p 9)))),.f,.f,.f,
  .f,.f,.f,(.o (.a (.p 3) (.o (.p 2) (.p 4))) (.a (.p 9) (.o (.p 4) (.p 6)))),.f,(.o (.a (.p 4) (.o (.p 3) (.p 9))) (.a (.p 6) (.o (.p 1) (.p 9)))),(.a (.o (.p 4) (.p 6)) (.o (.p 9) (.a (.p 4) (.o (.p 0) (.p 3))))),.f,.f,(.o (.a (.p 1) (.o (.p 2) (.p 6))) (.a (.p 9) (.o (.p 4) (.p 6)))),(.o (.a (.p 0) (.p 4)) (.a (.p 9) (.o (.p 4) (.p 6)))),.f,(.o (.a (.p 4) (.o (.p 0) (.p 9))) (.a (.p 6) (.o (.p 1) (.p 9)))),.f,.f,.f,
  .f,(.o (.a (.p 2) (.o (.p 1) (.p 3))) (.a (.p 6) (.o (.p 1) (.p 9)))),(.o (.a (.p 2) (.p 3)) (.a (.p 6) (.p 9))),.f,(.a (.p 6) (.o (.p 1) (.p 9))),.f,.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 6) (.o (.p 1) (.p 9)))),.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,(.o (.a (.p 2) (.p 3)) (.a (.p 4) (.o (.p 3) (.p 9)))),.f,(.a (.p 4) (.o (.p 3) (.p 9))),(.o (.a (.p 0) (.p 5)) (.a (.p 4) (.o (.p 0) (.o (.p 3) (.p 9))))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 4) (.p 9))),(.o (.a (.p 0) (.p 5)) (.a (.p 4) (.o (.p 0) (.p 9)))),.f,(.o (.a (.p 0) (.p 5)) (.a (.p 4) (.o (.p 0) (.p 9)))),.f,.f,.f,
  .f,(.a (.p 2) (.o (.p 1) (.p 3))),(.o (.a (.p 0) (.p 5)) (.a (.p 2) (.p 3))),.f,(.a (.p 0) (.p 5)),.f,.f,.f,(.o (.a (.p 0) (.p 5)) (.a (.p 1) (.p 2))),.f,.f,.f,.f,.f,.f,.f,
  .f,(.o (.a (.p 2) (.o (.p 1) (.p 3))) (.a (.p 4) (.o (.p 3) (.p 9)))),(.o (.a (.p 2) (.p 3)) (.a (.p 4) (.o (.p 0) (.o (.p 3) (.p 9))))),.f,(.a (.p 4) (.o (.p 0) (.o (.p 3) (.p 9)))),.f,.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 4) (.o (.p 0) (.p 9)))),.f,.f,.f,.f,.f,.f,.f,
  (.a (.p 2) (.o (.p 1) (.p 3))),.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,(.a (.o (.p 5) (.p 6)) (.o (.p 8) (.a (.p 5) (.p 7)))),
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 5) (.p 7)) (.a (.p 8) (.o (.p 3) (.o (.p 5) (.p 6))))),.f,.f,.f,(.o (.a (.p 7) (.o (.p 2) (.p 5))) (.a (.p 8) (.o (.p 5) (.p 6)))),.f,(.o (.a (.p 5) (.o (.p 7) (.p 8))) (.a (.p 6) (.o (.p 1) (.p 8)))),(.a (.o (.p 5) (.p 6)) (.o (.p 8) (.a (.p 5) (.o (.p 0) (.p 7))))),.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 3) (.p 4)) (.a (.p 8) (.o (.p 3) (.p 6)))),.f,.f,.f,(.o (.a (.p 2) (.p 7)) (.a (.p 6) (.p 8))),.f,(.a (.p 6) (.o (.p 1) (.p 8))),(.o (.a (.p 0) (.p 4)) (.a (.p 6) (.p 8))),.f,
  .f,.f,.f,(.o (.a (.p 2) (.o (.p 3) (.p 7))) (.a (.p 8) (.o (.p 3) (.p 6)))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 8) (.o (.p 3) (.p 6)))),(.a (.p 8) (.o (.p 3) (.p 6))),.f,.f,(.o (.a (.p 2) (.o (.p 1) (.p 7))) (.a (.p 6) (.o (.p 1) (.p 8)))),(.o (.a (.p 2) (.p 7)) (.a (.p 6) (.p 8))),.f,(.a (.p 6) (.o (.p 1) (.p 8))),.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 3) (.o (.p 4) (.p 8))) (.a (.p 5) (.o (.p 7) (.p 8)))),.f,.f,.f,(.a (.o (.p 2) (.p 5)) (.o (.p 7) (.a (.p 5) (.p 8)))),.f,(.a (.p 5) (.o (.p 7) (.p 8))),(.o (.a (.p 0) (.p 4)) (.a (.p 5) (.o (.p 0) (.o (.p 7) (.p 8))))),.f,
  .f,.f,.f,.f,.f,(.a (.o (.p 3) (.p 5)) (.o (.p 8) (.a (.p 5) (.p 7)))),(.a (.o (.p 3) (.p 5)) (.o (.p 8) (.a (.p 5) (.o (.p 0) (.p 7))))),.f,.f,(.o (.a (.p 2) (.o (.p 1) (.p 7))) (.a (.p 5) (.o (.p 7) (.p 8)))),(.a (.o (.p 2) (.p 5)) (.o (.p 7) (.a (.p 5) (.o (.p 0) (.p 8))))),.f,(.a (.p 5) (.o (.p 0) (.o (.p 7) (.p 8)))),.f,.f,.f,
  .f,.f,.f,(.o (.a (.p 2) (.p 7)) (.a (.p 3) (.o (.p 2) (.o (.p 4) (.p 8))))),.f,(.a (.p 3) (.o (.p 4) (.p 8))),(.a (.o (.p 0) (.p 3)) (.o (.p 4) (.a (.p 3) (.p 8)))),.f,.f,(.a (.p 2) (.o (.p 1) (.p 7))),(.o (.a (.p 0) (.p 4)) (.a (.p 2) (.p 7))),.f,(.a (.p 0) (.p 4)),.f,.f,.f,
  .f,(.a (.o (.p 2) (.p 8)) (.o (.p 3) (.a (.p 2) (.o (.p 1) (.p 7))))),(.o (.a (.p 2) (.p 7)) (.a (.p 3) (.o (.p 2) (.p 8)))),.f,(.a (.p 3) (.p 8)),.f,.f,.f,(.a (.p 2) (.o (.p 1) (.p 7))),.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 3) (.p 4)) (.a (.p 8) (.o (.p 3) (.o (.p 5) (.p 6))))),.f,.f,.f,(.a (.p 8) (.o (.p 5) (.p 6))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 8) (.o (.p 5) (.p 6)))),(.o (.a (.p 0) (.o (.p 4) (.p 5))) (.a (.p 8) (.o (.p 5) (.p 6)))),.f,
  .f,.f,.f,(.o (.a (.p 2) (.p 3)) (.a (.p 8) (.o (.p 3) (.o (.p 5) (.p 6))))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 8) (.o (.p 3) (.o (.p 5) (.p 6))))),(.o (.a (.p 0) (.p 5)) (.a (.p 8) (.o (.p 3) (.o (.p 5) (.p 6))))),.f,.f,(.o (.a (.p 1) (.o (.p 2) (.p 6))) (.a (.p 8) (.o (.p 5) (.p 6)))),(.o (.a (.p 0) (.p 5)) (.a (.p 8) (.o (.p 5) (.p 6)))),.f,(.o (.a (.p 5) (.o (.p 0) (.p 8))) (.a (.p 6) (.o (.p 1) (.p 8)))),.f,.f,.f,
  .f,.f,.f,(.a (.o (.p 3) (.p 6)) (.o (.p 8) (.a (.p 3) (.o (.p 2) (.p 4))))),.f,(.o (.a (.p 3) (.o (.p 4) (.p 8))) (.a (.p 6) (.o (.p 1) (.p 8)))),(.o (.a (.p 4) (.o (.p 0) (.p 3))) (.a (.p 8) (.o (.p 3) (.p 6)))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 6) (.o (.p 1) (.p 8)))),(.o (.a (.p 0) (.p 4)) (.a (.p 6) (.p 8))),.f,(.o (.a (.p 0) (.p 4)) (.a (.p 6) (.o (.p 1) (.p 8)))),.f,.f,.f,
  .f,.f,(.o (.a (.p 2) (.p 3)) (.a (.p 8) (.o (.p 3) (.p 6)))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 8) (.o (.p 3) (.p 6)))),.f,.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 6) (.o (.p 1) (.p 8)))),.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,(.a (.o (.p 3) (.p 5)) (.o (.p 8) (.a (.p 3) (.o (.p 2) (.p 4))))),.f,(.o (.a (.p 3) (.p 4)) (.a (.p 8) (.o (.p 3) (.p 5)))),.f,.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 5) (.p 8))),(.o (.a (.p 0) (.p 4)) (.a (.p 5) (.o (.p 0) (.p 8)))),.f,(.o (.a (.p 0) (.p 4)) (.a (.p 5) (.o (.p 0) (.p 8)))),.f,.f,.f,
  .f,(.o (.a (.p 2) (.o (.p 1) (.p 3))) (.a (.p 8) (.o (.p 3) (.p 5)))),(.o (.a (.p 3) (.o (.p 2) (.p 8))) (.a (.p 5) (.o (.p 0) (.p 8)))),.f,(.o (.a (.p 0) (.p 5)) (.a (.p 8) (.o (.p 3) (.p 5)))),.f,.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 5) (.o (.p 0) (.p 8)))),.f,.f,.f,.f,.f,.f,.f,
  .f,(.o (.a (.p 1) (.p 2)) (.a (.p 3) (.o (.p 2) (.o (.p 4) (.p 8))))),(.a (.o (.p 0) (.p 3)) (.o (.p 4) (.a (.p 3) (.o (.p 2) (.p 8))))),.f,(.a (.o (.p 0) (.p 3)) (.o (.p 4) (.a (.p 3) (.p 8)))),.f,.f,.f,(.o (.a (.p 0) (.p 4)) (.a (.p 1) (.p 2))),.f,.f,.f,.f,.f,.f,.f,
  (.o (.a (.p 1) (.p 2)) (.a (.p 3) (.o (.p 2) (.p 8)))),.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,(.o (.a (.p 3) (.p 4)) (.a (.p 5) (.p 7))),.f,.f,.f,(.a (.p 7) (.o (.p 2) (.p 5))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 5) (.p 7))),(.o (.a (.p 0) (.p 4)) (.a (.p 5) (.o (.p 0) (.p 7)))),.f,
  .f,.f,.f,(.o (.a (.p 2) (.p 3)) (.a (.p 7) (.o (.p 2) (.p 5)))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 5) (.p 7))),(.a (.p 5) (.o (.p 0) (.p 7))),.f,.f,(.o (.a (.p 1) (.o (.p 2) (.p 6))) (.a (.p 7) (.o (.p 2) (.p 5)))),(.o (.a (.p 0) (.p 5)) (.a (.p 7) (.o (.p 2) (.p 5)))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 5) (.o (.p 0) (.p 7)))),.f,.f,.f,
  .f,.f,.f,(.a (.o (.p 2) (.p 4)) (.o (.p 3) (.a (.p 2) (.p 7)))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 3) (.p 4))),(.a (.p 4) (.o (.p 0) (.p 3))),.f,.f,(.o (.a (.p 1) (.p 6)) (.a (.p 2) (.o (.p 1) (.p 7)))),(.o (.a (.p 0) (.p 4)) (.a (.p 2) (.p 7))),.f,(.o (.a (.p 0) (.p 4)) (.a (.p 1) (.p 6))),.f,.f,.f,
  .f,(.o (.a (.p 1) (.p 6)) (.a (.p 2) (.o (.p 1) (.o (.p 3) (.p 7))))),(.a (.p 2) (.o (.p 3) (.p 7))),.f,(.a (.p 1) (.p 6)),.f,.f,.f,(.o (.a (.p 1) (.p 6)) (.a (.p 2) (.o (.p 1) (.p 7)))),.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,(.o (.a (.p 3) (.o (.p 2) (.p 4))) (.a (.p 7) (.o (.p 2) (.p 5)))),.f,(.o (.a (.p 3) (.p 4)) (.a (.p 5) (.p 7))),(.o (.a (.p 4) (.o (.p 0) (.p 3))) (.a (.p 5) (.o (.p 0) (.p 7)))),.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 7) (.o (.p 2) (.p 5)))),(.o (.a (.p 0) (.o (.p 4) (.p 5))) (.a (.p 7) (.o (.p 2) (.p 5)))),.f,(.o (.a (.p 0) (.p 4)) (.a (.p 5) (.o (.p 0) (.p 7)))),.f,.f,.f,
  .f,(.a (.o (.p 2) (.p 5)) (.o (.p 7) (.a (.p 2) (.o (.p 1) (.p 3))))),(.o (.a (.p 2) (.o (.p 3) (.p 7))) (.a (.p 5) (.o (.p 0) (.p 7)))),.f,(.a (.p 5) (.o (.p 0) (.p 7))),.f,.f,.f,(.o (.a (.p 2) (.o (.p 1) (.p 7))) (.a (.p 5) (.o (.p 0) (.p 7)))),.f,.f,.f,.f,.f,.f,.f,
  .f,(.a (.o (.p 2) (.p 4)) (.o (.p 3) (.a (.p 2) (.o (.p 1) (.p 7))))),(.o (.a (.p 2) (.o (.p 3) (.p 7))) (.a (.p 4) (.o (.p 0) (.p 3)))),.f,(.a (.p 4) (.o (.p 0) (.p 3))),.f,.f,.f,(.o (.a (.p 0) (.p 4)) (.a (.p 2) (.o (.p 1) (.p 7)))),.f,.f,.f,.f,.f,.f,.f,
  (.a (.p 2) (.o (.p 1) (.o (.p 3) (.p 7)))),.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,(.a (.p 3) (.o (.p 2) (.p 4))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 3) (.p 4))),(.a (.o (.p 0) (.p 3)) (.o (.p 4) (.a (.p 0) (.p 5)))),.f,.f,(.a (.p 1) (.o (.p 2) (.p 6))),(.a (.p 0) (.o (.p 4) (.p 5))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 0) (.o (.p 4) (.p 5)))),.f,.f,.f,
  .f,(.a (.o (.p 1) (.p 3)) (.o (.p 2) (.a (.p 1) (.p 6)))),(.o (.a (.p 0) (.p 5)) (.a (.p 2) (.p 3))),.f,(.o (.a (.p 0) (.p 5)) (.a (.p 1) (.p 6))),.f,.f,.f,(.o (.a (.p 0) (.p 5)) (.a (.p 1) (.o (.p 2) (.p 6)))),.f,.f,.f,.f,.f,.f,.f,
  .f,(.o (.a (.p 1) (.o (.p 2) (.p 6))) (.a (.p 3) (.o (.p 2) (.p 4)))),(.a (.o (.p 0) (.p 3)) (.o (.p 4) (.a (.p 2) (.p 3)))),.f,(.o (.a (.p 1) (.p 6)) (.a (.p 4) (.o (.p 0) (.p 3)))),.f,.f,.f,(.o (.a (.p 0) (.p 4)) (.a (.p 1) (.o (.p 2) (.p 6)))),.f,.f,.f,.f,.f,.f,.f,
  (.a (.o (.p 1) (.p 3)) (.o (.p 2) (.a (.p 1) (.p 6)))),.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,
  .f,(.o (.a (.p 1) (.p 2)) (.a (.p 3) (.o (.p 2) (.p 4)))),(.o (.a (.p 0) (.o (.p 4) (.p 5))) (.a (.p 3) (.o (.p 2) (.p 4)))),.f,(.a (.o (.p 0) (.p 3)) (.o (.p 4) (.a (.p 0) (.p 5)))),.f,.f,.f,(.o (.a (.p 1) (.p 2)) (.a (.p 0) (.o (.p 4) (.p 5)))),.f,.f,.f,.f,.f,.f,.f,
  (.o (.a (.p 0) (.p 5)) (.a (.p 2) (.o (.p 1) (.p 3)))),.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,
  (.o (.a (.p 2) (.o (.p 1) (.p 3))) (.a (.p 4) (.o (.p 0) (.p 3)))),.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,
  .f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f,.f]
def check (s : Nat) := if count s != 5 || exceptional s then true else
  let t := book.getD s .f
  goodPins t && decide (cost t ≤ 5) && decide (((target ^^^ high s) &&& (target ^^^ val t)) = 0)

theorem group0 : ∀ j : Fin 32, check (0+j.val)=true := by decide +kernel
theorem group1 : ∀ j : Fin 32, check (32+j.val)=true := by decide +kernel
theorem group2 : ∀ j : Fin 32, check (64+j.val)=true := by decide +kernel
theorem group3 : ∀ j : Fin 32, check (96+j.val)=true := by decide +kernel
theorem group4 : ∀ j : Fin 32, check (128+j.val)=true := by decide +kernel
theorem group5 : ∀ j : Fin 32, check (160+j.val)=true := by decide +kernel
theorem group6 : ∀ j : Fin 32, check (192+j.val)=true := by decide +kernel
theorem group7 : ∀ j : Fin 32, check (224+j.val)=true := by decide +kernel
theorem group8 : ∀ j : Fin 32, check (256+j.val)=true := by decide +kernel
theorem group9 : ∀ j : Fin 32, check (288+j.val)=true := by decide +kernel
theorem group10 : ∀ j : Fin 32, check (320+j.val)=true := by decide +kernel
theorem group11 : ∀ j : Fin 32, check (352+j.val)=true := by decide +kernel
theorem group12 : ∀ j : Fin 32, check (384+j.val)=true := by decide +kernel
theorem group13 : ∀ j : Fin 32, check (416+j.val)=true := by decide +kernel
theorem group14 : ∀ j : Fin 32, check (448+j.val)=true := by decide +kernel
theorem group15 : ∀ j : Fin 32, check (480+j.val)=true := by decide +kernel
theorem group16 : ∀ j : Fin 32, check (512+j.val)=true := by decide +kernel
theorem group17 : ∀ j : Fin 32, check (544+j.val)=true := by decide +kernel
theorem group18 : ∀ j : Fin 32, check (576+j.val)=true := by decide +kernel
theorem group19 : ∀ j : Fin 32, check (608+j.val)=true := by decide +kernel
theorem group20 : ∀ j : Fin 32, check (640+j.val)=true := by decide +kernel
theorem group21 : ∀ j : Fin 32, check (672+j.val)=true := by decide +kernel
theorem group22 : ∀ j : Fin 32, check (704+j.val)=true := by decide +kernel
theorem group23 : ∀ j : Fin 32, check (736+j.val)=true := by decide +kernel
theorem group24 : ∀ j : Fin 32, check (768+j.val)=true := by decide +kernel
theorem group25 : ∀ j : Fin 32, check (800+j.val)=true := by decide +kernel
theorem group26 : ∀ j : Fin 32, check (832+j.val)=true := by decide +kernel
theorem group27 : ∀ j : Fin 32, check (864+j.val)=true := by decide +kernel
theorem group28 : ∀ j : Fin 32, check (896+j.val)=true := by decide +kernel
theorem group29 : ∀ j : Fin 32, check (928+j.val)=true := by decide +kernel
theorem group30 : ∀ j : Fin 32, check (960+j.val)=true := by decide +kernel
theorem group31 : ∀ j : Fin 32, check (992+j.val)=true := by decide +kernel
theorem allMasks (s : Fin 1024) : check s.val=true := by
  let q : Fin 32 := ⟨s.val/32,by omega⟩
  let r : Fin 32 := ⟨s.val%32,by omega⟩
  have h : 32*q.val+r.val=s.val := by dsimp [q,r]; omega
  rw [←h]
  generalize q=q0
  fin_cases q0
  · exact group0 r
  · exact group1 r
  · exact group2 r
  · exact group3 r
  · exact group4 r
  · exact group5 r
  · exact group6 r
  · exact group7 r
  · exact group8 r
  · exact group9 r
  · exact group10 r
  · exact group11 r
  · exact group12 r
  · exact group13 r
  · exact group14 r
  · exact group15 r
  · exact group16 r
  · exact group17 r
  · exact group18 r
  · exact group19 r
  · exact group20 r
  · exact group21 r
  · exact group22 r
  · exact group23 r
  · exact group24 r
  · exact group25 r
  · exact group26 r
  · exact group27 r
  · exact group28 r
  · exact group29 r
  · exact group30 r
  · exact group31 r
end PEqualNP.Outside.L_meta_9755.FiveCones
