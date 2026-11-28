import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.FiberSign
-- Coordinates in w are x (low bit), y, and the single core port q.
abbrev W := BitVec 8
def atBit (w : W) (x y q : Bool) := w.getLsbD (x.toNat+2*y.toNat+4*q.toNat)
def changes (w : W) (x : Bool) := atBit w x false false != atBit w x false true
def inc (w : W) (x q : Bool) := !atBit w x false q || atBit w x true q
def unateY (w : W) :=
  [false,true].any fun rev => [false,true].all fun x => [false,true].all fun q =>
    if rev then !atBit w x true q || atBit w x false q else inc w x q
-- Separate arbitrary decoders may be applied on the two independent core rows.
-- Both rows have nonconstant leaf profiles, so each decoder is identity or NOT.
def profile (w : W) (q sign tap : Bool) :=
  [false,true].all fun x => [false,true].all fun y =>
    (atBit w x y q ^^ sign) == (y && (x || tap))
def twoRows (w : W) := [false,true].all fun tap =>
  [false,true].any fun q => [false,true].any fun sign => profile w q sign tap
set_option maxRecDepth 8192
theorem price (w : W) (x : Bool) (h1 : changes w x=true) (h2 : unateY w=true) :
    twoRows w=false := by
  have all : ∀ w : W, ∀ x : Bool, changes w x=true → unateY w=true → twoRows w=false := by decide +kernel
  exact all w x h1 h2

-- Both phases of all physical sources and a free constant are available.
-- The first AND produces another wire whose two phases can enter the second.
-- Duplicating an operand realizes any earlier signal as the final output.
def source (i : Fin 8) : W :=
  #[0,255,170,85,204,51,240,15].getD i.val 0
def port (w : W) (i : Fin 10) :=
  if i.val=8 then w else if i.val=9 then ~~~w else source ⟨i.val%8,by omega⟩
def works (w : W) :=
  let a := (w.toNat%16)
  let b := (w.toNat/16)
  let both := ((a==7 || a==8) && (b==3 || b==12)) || ((b==7 || b==8) && (a==3 || a==12))
  both && (changes w false || changes w true)
theorem formulas (a b : Fin 8) (c d : Fin 10) (flip : Bool) :
    (let v := source a &&& source b
     let w := port v c &&& port v d
     works (if flip then ~~~w else w)) = false := by
  have all : ∀ (a b : Fin 8) (c d : Fin 10) (flip : Bool),
      (let v := source a &&& source b
       let w := port v c &&& port v d
       works (if flip then ~~~w else w))=false := by decide +kernel
  exact all a b c d flip

theorem profile_iff (w : W) :
    works w = ((changes w false || changes w true) && twoRows w) := by
  have all : ∀ w : W, works w = ((changes w false || changes w true) && twoRows w) := by decide +kernel
  exact all w

end PEqualNP.Outside.L_meta_9806.FiberSign
