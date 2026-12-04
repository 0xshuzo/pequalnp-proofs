import Std.Tactic.BVDecide
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.Grant135919.Stock
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Word := BitVec 64
def raw : List Word := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def base : List Word := [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615]
def target : Word := 262706171014380
inductive Build (S : Finset Word) : Nat → Word → Prop
  | start {w} : w ∈ base → Build S 0 w
  | weaken {d w} : Build S d w → Build S (d+1) w
  | flip {d w} : Build S d w → ~~~w ∈ S → Build S (d+1) (~~~w)
  | both {d u v} : Build S d u → Build S d v → u &&& v ∈ S → Build S (d+1) (u &&& v)
  | either {d u v} : Build S d u → Build S d v → u ||| v ∈ S → Build S (d+1) (u ||| v)

theorem enlarge {S T : Finset Word} (st : S ⊆ T) {d w} (h : Build S d w) : Build T d w := by
  induction h with
  | start hw => exact .start hw
  | weaken _ ih => exact .weaken ih
  | flip _ mem ih => exact .flip ih (st mem)
  | both _ _ mem ia ib => exact .both ia ib (st mem)
  | either _ _ mem ia ib => exact .either ia ib (st mem)

theorem ins {S : Finset Word} {d w} (z : Word) (h : Build S d w) : Build (insert z S) d w :=
  enlarge (Finset.subset_insert z S) h

abbrev Trace := List Word
abbrev Requests := List Trace
def fingerprint (w : Word) : Nat := ((w ^^^ (w >>> 13) ^^^ (w >>> 29) ^^^ (w >>> 48)).toNat % 211)
def req1 (w : Word) : Requests :=
  match fingerprint w with
  | 5 => if w == 0xffffaaaaffffaaaa then [[0xffffaaaaffffaaaa]] else [[]]
  | 12 => if w == 0xfffff0f0fffff0f0 then [[0xfffff0f0fffff0f0]] else [[]]
  | 15 => if w == 0xf0f0f0f0f0f0f0f then [[0xf0f0f0f0f0f0f0f]] else [[]]
  | 24 => if w == 0xcc00cc00cc00cc00 then [[0xcc00cc00cc00cc00]] else [[]]
  | 26 => if w == 0xff00ff00ff00ff then [[0xff00ff00ff00ff]] else [[]]
  | 28 => if w == 0xffffccccffffcccc then [[0xffffccccffffcccc]] else [[]]
  | 35 => if w == 0xffff0000ffff then [[0xffff0000ffff]] else [[]]
  | 37 => if w == 0xc0c0c0c0c0c0c0c0 then [[0xc0c0c0c0c0c0c0c0]] else [[]]
  | 49 => if w == 0x3333333333333333 then [[0x3333333333333333]] else [[]]
  | 58 => if w == 0xffffffffff00ff00 then [[0xffffffffff00ff00]] else [[]]
  | 65 => if w == 0xfcfcfcfcfcfcfcfc then [[0xfcfcfcfcfcfcfcfc]] else [[]]
  | 66 => if w == 0xa0a0a0a0a0a0a0a0 then [[0xa0a0a0a0a0a0a0a0]] else [[]]
  | 88 => if w == 0xf000f000f000f000 then [[0xf000f000f000f000]] else [[]]
  | 105 => if w == 0xcccc0000cccc0000 then [[0xcccc0000cccc0000]] else if w == 0xffffffff then [[0xffffffff]] else [[]]
  | 123 => if w == 0xffffffffffff0000 then [[0xffffffffffff0000]] else [[]]
  | 127 => if w == 0xffffff00ffffff00 then [[0xffffff00ffffff00]] else [[]]
  | 131 => if w == 0xf0f0f0f000000000 then [[0xf0f0f0f000000000]] else [[]]
  | 133 => if w == 0xffaaffaaffaaffaa then [[0xffaaffaaffaaffaa]] else [[]]
  | 158 => if w == 0xaaaaaaaa00000000 then [[0xaaaaaaaa00000000]] else [[]]
  | 160 => if w == 0xffffffffcccccccc then [[0xffffffffcccccccc]] else [[]]
  | 171 => if w == 0xeeeeeeeeeeeeeeee then [[0xeeeeeeeeeeeeeeee]] else [[]]
  | 179 => if w == 0xff00ff0000000000 then [[0xff00ff0000000000]] else [[]]
  | 180 => if w == 0xffccffccffccffcc then [[0xffccffccffccffcc]] else [[]]
  | 183 => if w == 0xcccccccc00000000 then [[0xcccccccc00000000]] else [[]]
  | 189 => if w == 0xf0f00000f0f00000 then [[0xf0f00000f0f00000]] else [[]]
  | 196 => if w == 0xfffffffff0f0f0f0 then [[0xfffffffff0f0f0f0]] else [[]]
  | 202 => if w == 0xffff000000000000 then [[0xffff000000000000]] else [[]]
  | 207 => if w == 0xff000000ff000000 then [[0xff000000ff000000]] else [[]]
  | 209 => if w == 0xfff0fff0fff0fff0 then [[0xfff0fff0fff0fff0]] else [[]]
  | _ => [[]]
def req2 (w : Word) : Requests :=
  match fingerprint w with
  | 8 => if w == 0xff000000cc000000 then [[0xff000000cc000000,0xff000000ff000000,0xffffffffcccccccc]] else [[]]
  | 9 => if w == 0xff00ff00 then [[0xff00ff00,0xffffffff]] else [[]]
  | 12 => if w == 0xffff0000 then [[0xffff0000,0xffffffff]] else [[]]
  | 13 => if w == 0xeeeeeeee then [[0xeeeeeeee,0xffffffff,0xeeeeeeeeeeeeeeee]] else [[]]
  | 15 => if w == 0xf0f0f0f0f0f0f0f then [[0xf0f0f0f0f0f0f0f]] else [[]]
  | 16 => if w == 0xfff0fffffff0ffff then [[0xffff0000ffff,0xfff0fff0fff0fff0,0xfff0fffffff0ffff]] else [[]]
  | 22 => if w == 0xfefefefefcfcfcfc then [[0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc]] else [[]]
  | 24 => if w == 0xcc00cc00cc00cc00 then [[0xcc00cc00cc00cc00]] else [[]]
  | 25 => if w == 0xf0f0f0f0ffffffff then [[0xffffffff,0xf0f0f0f0ffffffff]] else [[]]
  | 29 => if w == 0xff00ff00cc00cc00 then [[0xff00ff00cc00cc00,0xffffffffcccccccc],[0xcc00cc00cc00cc00,0xff00ff0000000000,0xff00ff00cc00cc00]] else if w == 0xff0fff0f0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xff00ff0000000000,0xff0fff0f0f0f0f0f]] else [[]]
  | 31 => if w == 0xffffcc00cc00cc00 then [[0xcc00cc00cc00cc00,0xffff000000000000,0xffffcc00cc00cc00]] else if w == 0xffffffff0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xffffffff0f0f0f0f]] else [[]]
  | 34 => if w == 0xcc00cc00 then [[0xcc00cc00,0xffffffff,0xcc00cc00cc00cc00]] else [[]]
  | 38 => if w == 0xeeee0000eeee then [[0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee]] else [[]]
  | 43 => if w == 0xcccccccccc00cc00 then [[0xcccccccccc00cc00,0xffffffffff00ff00],[0xcc00cc00cc00cc00,0xcccccccc00000000,0xcccccccccc00cc00]] else [[]]
  | 51 => if w == 0xeeaaeeaacc00cc00 then [[0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xeeaaeeaacc00cc00]] else [[]]
  | 54 => if w == 0xf0c0f0c0f0c0f0c then [[0xf0c0f0c0f0c0f0c,0xf0f0f0f0f0f0f0f,0xffccffccffccffcc]] else [[]]
  | 59 => if w == 0xffff0000cccc then [[0xffff0000cccc,0xffff0000ffff,0xffffffffcccccccc]] else [[]]
  | 61 => if w == 0xffaaffaa then [[0xffaaffaa,0xffffffff,0xffaaffaaffaaffaa]] else [[]]
  | 62 => if w == 0xffffffffffff then [[0xffffffffffff,0xffff000000000000],[0xffffffff,0xffff0000ffff,0xffffffffffff]] else [[]]
  | 65 => if w == 0xc0c0c0c0ffffffff then [[0xffffffff,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0ffffffff]] else if w == 0xfc000000fc000000 then [[0xfc000000fc000000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000]] else [[]]
  | 67 => if w == 0xcc000000cc000000 then [[0xcc000000cc000000,0xff000000ff000000],[0xcc000000cc000000,0xcc00cc00cc00cc00],[0xcc000000cc000000,0xcccc0000cccc0000]] else [[]]
  | 69 => if w == 0xccc00000ccc00000 then [[0xccc00000ccc00000,0xcccc0000cccc0000,0xfff0fff0fff0fff0]] else if w == 0x3f3f3f3f3f3f3f3f then [[0x3f3f3f3f3f3f3f3f,0xc0c0c0c0c0c0c0c0],[0xf0f0f0f0f0f0f0f,0x3333333333333333,0x3f3f3f3f3f3f3f3f]] else [[]]
  | 72 => if w == 0xf0f0f0f0f0f0000 then [[0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xffffffffffff0000]] else [[]]
  | 75 => if w == 0xf0f0c0c0f0f0c0c then [[0xf0f0c0c0f0f0c0c,0xf0f0f0f0f0f0f0f,0xffffccccffffcccc]] else [[]]
  | 79 => if w == 0xfff0fff0fff0fff then [[0xfff0fff0fff0fff,0xf000f000f000f000],[0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xfff0fff0fff0fff]] else if w == 0xafafafaf0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xaaaaaaaa00000000,0xafafafaf0f0f0f0f]] else [[]]
  | 84 => if w == 0xfff0fff0 then [[0xfff0fff0,0xffffffff,0xfff0fff0fff0fff0]] else [[]]
  | 87 => if w == 0xf0f00000f0f0 then [[0xf0f00000f0f0,0xffff0000ffff]] else if w == 0xffffffffecececec then [[0xa0a0a0a0a0a0a0a0,0xffffffffcccccccc,0xffffffffecececec]] else [[]]
  | 88 => if w == 0xffffffffff00ffff then [[0xffff0000ffff,0xffffffffff00ff00,0xffffffffff00ffff]] else [[]]
  | 92 => if w == 0x33333333ffffffff then [[0x33333333ffffffff,0xcccccccc00000000],[0xffffffff,0x3333333333333333,0x33333333ffffffff]] else if w == 0xffff0000f0f0 then [[0xffff0000f0f0,0xffff0000ffff,0xfffffffff0f0f0f0]] else if w == 0xffff0f0f0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xffff000000000000,0xffff0f0f0f0f0f0f]] else [[]]
  | 95 => if w == 0xfcfcfcfcfc00fc00 then [[0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfcfcfc,0xffffffffff00ff00]] else [[]]
  | 99 => if w == 0xcccc0000cc000000 then [[0xcccc0000cc000000,0xcccc0000cccc0000,0xffffffffff00ff00]] else [[]]
  | 100 => if w == 0xff000000 then [[0xff000000,0xffffffff,0xff000000ff000000]] else if w == 0xf0000000f000000 then [[0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xff000000ff000000]] else [[]]
  | 105 => if w == 0xffffffff then [[0xffffffff]] else [[]]
  | 106 => if w == 0xe0e0e0e0e0e0e0e then [[0xe0e0e0e0e0e0e0e,0xf0f0f0f0f0f0f0f,0xeeeeeeeeeeeeeeee]] else if w == 0xfffffffffcfcfcfc then [[0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xfffffffff0f0f0f0,0xfffffffffcfcfcfc]] else [[]]
  | 111 => if w == 0xf000f000f000f00 then [[0xf000f000f000f00,0xf0f0f0f0f0f0f0f]] else [[]]
  | 112 => if w == 0xfcfcfcfc then [[0xfcfcfcfc,0xffffffff,0xfcfcfcfcfcfcfcfc]] else [[]]
  | 114 => if w == 0xfff0fff0ccc0ccc0 then [[0xfff0fff0ccc0ccc0,0xfff0fff0fff0fff0,0xffffffffcccccccc]] else [[]]
  | 116 => if w == 0xf0f0f0f0c0c0c0c then [[0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xffffffffcccccccc]] else if w == 0xf0f0a0a0f0f0a0a then [[0xf0f0a0a0f0f0a0a,0xf0f0f0f0f0f0f0f,0xffffaaaaffffaaaa]] else [[]]
  | 120 => if w == 0xcfcfcfcf0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xcccccccc00000000,0xcfcfcfcf0f0f0f0f]] else [[]]
  | 121 => if w == 0xc0c0c0c0c0c0c0c then [[0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f]] else [[]]
  | 124 => if w == 0xffffffffcc00cc00 then [[0xcc00cc00cc00cc00,0xffffffffcc00cc00],[0xffffffffcc00cc00,0xffffffffcccccccc,0xffffffffff00ff00]] else [[]]
  | 125 => if w == 0xcccccccc then [[0xcccccccc,0xffffffff]] else if w == 0xffffcccc then [[0xffffcccc,0xffffffff,0xffffccccffffcccc]] else [[]]
  | 128 => if w == 0xfcf0fcf0cc00cc00 then [[0xcc00cc00cc00cc00,0xf0f0f0f000000000,0xfcf0fcf0cc00cc00]] else if w == 0xcccc0000cccc then [[0xcccc0000cccc,0xffff0000ffff]] else [[]]
  | 131 => if w == 0xffccffcc then [[0xffccffcc,0xffffffff,0xffccffccffccffcc]] else [[]]
  | 132 => if w == 0xfcf0fcf0fcf0fcf0 then [[0xcc00cc00cc00cc00,0xfcf0fcf0fcf0fcf0],[0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0]] else [[]]
  | 135 => if w == 0xcc008800cc008800 then [[0xcc008800cc008800,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa]] else if w == 0xffffff00 then [[0xffffff00,0xffffffff,0xffffff00ffffff00]] else [[]]
  | 137 => if w == 0xcc00cc00cc000000 then [[0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xffffffffffff0000]] else [[]]
  | 142 => if w == 0xa0a0a0a0ffffffff then [[0xffffffff,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0ffffffff]] else [[]]
  | 143 => if w == 0xfffffffffffffcfc then [[0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc],[0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc]] else if w == 0xf0f0f0f0f000f00 then [[0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xffffffffff00ff00]] else [[]]
  | 146 => if w == 0xf000f000ffffffff then [[0xffffffff,0xf000f000f000f000,0xf000f000ffffffff]] else [[]]
  | 147 => if w == 0xff00ffffff00ffff then [[0xffff0000ffff,0xff00ffffff00ffff]] else [[]]
  | 148 => if w == 0xfffff0f0 then [[0xfffff0f0,0xffffffff,0xfffff0f0fffff0f0]] else [[]]
  | 152 => if w == 0xcc00c000cc00c000 then [[0xcc00c000cc00c000,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0]] else [[]]
  | 153 => if w == 0xffff00000000 then [[0xffff00000000,0xffff0000ffff]] else [[]]
  | 156 => if w == 0xc0c00000c0c0000 then [[0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000]] else [[]]
  | 160 => if w == 0xcccc0000 then [[0xcccc0000,0xffffffff,0xcccc0000cccc0000]] else [[]]
  | 163 => if w == 0xfffffffffcf0fcf0 then [[0xcc00cc00cc00cc00,0xfffffffff0f0f0f0,0xfffffffffcf0fcf0]] else [[]]
  | 164 => if w == 0xf0f00000ffffffff then [[0xffffffff,0xf0f00000f0f00000,0xf0f00000ffffffff]] else if w == 0xccc0ccc0ccc0ccc0 then [[0xccc0ccc0ccc0ccc0,0xfff0fff0fff0fff0],[0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xccc0ccc0ccc0ccc0]] else [[]]
  | 169 => if w == 0xf0a0f0a0f0a0f0a then [[0xf0a0f0a0f0a0f0a,0xf0f0f0f0f0f0f0f,0xffaaffaaffaaffaa]] else [[]]
  | 170 => if w == 0xff00ffffffffff then [[0xff00ffffffffff,0xff00ff0000000000],[0xffffffff,0xff00ff00ff00ff,0xff00ffffffffff]] else [[]]
  | 178 => if w == 0xc000c000c000c00 then [[0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00]] else [[]]
  | 187 => if w == 0xfcfc0000fcfc then [[0xfcfc0000fcfc,0xffff0000ffff,0xfcfcfcfcfcfcfcfc]] else [[]]
  | 194 => if w == 0xfc00fc00fc00fc00 then [[0xfc00fc00fc00fc00,0xfcfcfcfcfcfcfcfc],[0xcc00cc00cc00cc00,0xf000f000f000f000,0xfc00fc00fc00fc00]] else [[]]
  | 196 => if w == 0xf0f00000f0f0000 then [[0xf0f00000f0f0000,0xf0f0f0f0f0f0f0f]] else [[]]
  | 204 => if w == 0xeca0eca0eca0eca0 then [[0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0xeca0eca0eca0eca0]] else [[]]
  | 205 => if w == 0xffffaaaa then [[0xffffaaaa,0xffffffff,0xffffaaaaffffaaaa]] else [[]]
  | 207 => if w == 0xf0f0f000f0f0f00 then [[0xf0f0f000f0f0f00,0xf0f0f0f0f0f0f0f,0xffffff00ffffff00]] else if w == 0xf0f0f0f then [[0xf0f0f0f,0xfffffffff0f0f0f0],[0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f]] else [[]]
  | 209 => if w == 0xf0fffff0f0fffff then [[0xf0fffff0f0fffff,0xf0f00000f0f00000],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff]] else [[]]
  | 210 => if w == 0xcc00ffffcc00ffff then [[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00ffff]] else if w == 0xfcf0cc00fcf0cc00 then [[0xcc00cc00cc00cc00,0xf0f00000f0f00000,0xfcf0cc00fcf0cc00]] else [[]]
  | _ => [[]]
def req3 (w : Word) : Requests :=
  match fingerprint w with
  | 0 => if w == 0xf0fffff0c0cfcfc then [[0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xf0f00000f0f0,0xffff0000ffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xffffffffcccccccc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xfcfc0000fcfc,0xffff0000ffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xfcfcfcfcfcfcfcfc,0xffffffffcccccccc],[0xffff0000f0f0,0xffff0000ffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xffffffffcccccccc,0xfffffffff0f0f0f0]] else [[]]
  | 19 => if w == 0xc00eeee0c00eeee then [[0xeeee0000eeee,0xffff0000ffff,0xc000c000c000c00,0xc00eeee0c00eeee,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xeeeeeeeeeeeeeeee]] else [[]]
  | 20 => if w == 0xfefefcfcfcfc then [[0xfefefcfcfcfc,0xffffffffffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc,0xffff000000000000],[0xffffffff,0xfefefcfcfcfc,0xffff0000ffff,0xffffffffffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc]] else [[]]
  | 22 => if w == 0xeeeeff00ffee then [[0xff00ff00,0xffffffff,0xeeee0000eeee,0xeeeeff00ffee,0xffff0000ffff,0xeeeeeeeeeeeeeeee]] else [[]]
  | 25 => if w == 0xcc00ffffcc00ecec then [[0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0xcc00ffffcc00ecec,0xcc00ffffcc00ffff,0xffffffffcccccccc,0xffffffffecececec]] else [[]]
  | 27 => if w == 0xeeee0f0fefef then [[0xf0f0f0f,0xeeee0000eeee,0xeeee0f0fefef,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfffffffff0f0f0f0],[0xf0f0f0f,0xffffffff,0xeeee0000eeee,0xeeee0f0fefef,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xeeeeeeeeeeeeeeee]] else [[]]
  | 32 => if w == 0xffffffffec00ecec then [[0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xffffffffcccccccc,0xffffffffec00ecec,0xffffffffecececec,0xffffffffff00ff00,0xffffffffff00ffff]] else [[]]
  | 37 => if w == 0xc00cc00 then [[0xc00cc00,0xcc00cc00,0xffffffff,0xf0fffff0f0fffff,0xcc00cc00cc00cc00,0xf0f00000f0f00000],[0xc00cc00,0xcc00cc00,0xffffffff,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0xcc00cc00cc00cc00]] else [[]]
  | 43 => if w == 0xfff0fffffcf0fcfc then [[0xffff0000ffff,0xfff0fff0fff0fff0,0xfff0fffffcf0fcfc,0xfff0fffffff0ffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xffff0000ffff,0xfff0fff0fff0fff0,0xfff0fffffcf0fcfc,0xfff0fffffff0ffff,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xfff0fffffcf0fcfc,0xfff0fffffff0ffff,0xfffffffffcfcfcfc]] else [[]]
  | 47 => if w == 0xfff0ffffece0ecec then [[0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xfff0fff0fff0fff0,0xfff0ffffece0ecec,0xfff0fffffff0ffff,0xffffffffcccccccc,0xffffffffecececec]] else [[]]
  | 49 => if w == 0xfffffcfcfcfc then [[0xfffffcfcfcfc,0xffffffffffff,0xfcfcfcfcfcfcfcfc,0xffff000000000000,0xfffffffffcfcfcfc],[0xfffffcfcfcfc,0xffffffffffff,0xffff000000000000,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xfffffcfcfcfc,0xffffffffffff,0xffff000000000000,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffffffff,0xffff0000ffff,0xfffffcfcfcfc,0xffffffffffff,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xffffffff,0xffff0000ffff,0xfffffcfcfcfc,0xffffffffffff,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffffffff,0xffff0000ffff,0xfffffcfcfcfc,0xffffffffffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xfcfcfcfc,0xffffffff,0xffff00000000,0xffff0000ffff,0xfffffcfcfcfc,0xfcfcfcfcfcfcfcfc],[0xfcfcfcfc,0xffffffff,0xffff0000f0f0,0xffff0000ffff,0xfffffcfcfcfc,0xfcfcfcfcfcfcfcfc,0xfffffffff0f0f0f0],[0xfcfcfcfc,0xffffffff,0xffff0000cccc,0xffff0000ffff,0xfffffcfcfcfc,0xfcfcfcfcfcfcfcfc,0xffffffffcccccccc]] else [[]]
  | 54 => if w == 0xfcf0fffffcf0fcfc then [[0xffff0000cccc,0xffff0000ffff,0xcc00cc00cc00cc00,0xfcf0fcf0fcf0fcf0,0xfcf0fffffcf0fcfc,0xffffffffcccccccc],[0xffff0000cccc,0xffff0000ffff,0xfcf0fcf0fcf0fcf0,0xfcf0fffffcf0fcfc,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xffffffffcccccccc]] else [[]]
  | 55 => if w == 0xc000c000c00 then [[0xc000c000c00,0xffffffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xffff000000000000],[0xffffffff,0xc000c000c00,0xffff0000ffff,0xffffffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00]] else [[]]
  | 62 => if w == 0xfffffffffc00fcfc then [[0xffff0000ffff,0xffffffffcccccccc,0xfffffffffc00fcfc,0xfffffffffcfcfcfc,0xffffffffff00ff00,0xffffffffff00ffff],[0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0xfffffffffc00fcfc,0xfffffffffcfcfcfc,0xffffffffff00ff00,0xffffffffff00ffff],[0xffff0000ffff,0xfffffffff0f0f0f0,0xfffffffffc00fcfc,0xfffffffffcfcfcfc,0xffffffffff00ff00,0xffffffffff00ffff]] else [[]]
  | 64 => if w == 0xf0fefef0f00efee then [[0xeeee0000eeee,0xffff0000ffff,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xf0fefef0f00efee,0xeeeeeeeeeeeeeeee,0xffffffffff00ff00]] else [[]]
  | 68 => if w == 0xffffecececec then [[0xffffecececec,0xffffffffffff,0xa0a0a0a0a0a0a0a0,0xffff000000000000,0xffffffffcccccccc,0xffffffffecececec],[0xffffffff,0xffff0000ffff,0xffffecececec,0xffffffffffff,0xa0a0a0a0a0a0a0a0,0xffffffffcccccccc,0xffffffffecececec]] else if w == 0xfefefefefc00fcfc then [[0xffff0000ffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefc00fcfc,0xfefefefefcfcfcfc,0xffffffffff00ff00,0xffffffffff00ffff]] else [[]]
  | 69 => if w == 0xffffffffcc00fcfc then [[0xfcfc0000fcfc,0xffff0000ffff,0xcc00cc00cc00cc00,0xfcfcfcfcfcfcfcfc,0xffffffffcc00cc00,0xffffffffcc00fcfc],[0xfcfc0000fcfc,0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0xffffffffcc00cc00,0xffffffffcc00fcfc,0xffffffffcccccccc,0xffffffffff00ff00]] else [[]]
  | 71 => if w == 0xf0fffff0f0ffcfc then [[0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc],[0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc],[0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffff0000f0f0,0xffff0000ffff,0xf0f0c0c0f0f0c0c,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xffffccccffffcccc,0xfffffffff0f0f0f0],[0xfcfc0000fcfc,0xffff0000ffff,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc]] else [[]]
  | 84 => if w == 0xeeeecc00eeee then [[0xcc00cc00,0xffffffff,0xeeee0000eeee,0xeeeecc00eeee,0xffff0000ffff,0xcc00cc00cc00cc00,0xeeeeeeeeeeeeeeee]] else [[]]
  | 98 => if w == 0xc0cffff0c0cfcfc then [[0xffff0000f0f0,0xffff0000ffff,0xc0c0c0c0c0c0c0c,0xc0cffff0c0cfcfc,0xf0f0f0f0f0f0f0f,0xfffffffff0f0f0f0]] else [[]]
  | 99 => if w == 0xeeeefff0fffe then [[0xfff0fff0,0xffffffff,0xeeee0000eeee,0xeeeefff0fffe,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfff0fff0fff0fff0]] else [[]]
  | 103 => if w == 0xf0fffff0c0cecec then [[0xf0fffff0c0cecec,0xf0fffff0f0fffff,0xa0a0a0a0a0a0a0a0,0xf0f00000f0f00000,0xffffffffcccccccc,0xffffffffecececec],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cecec,0xf0fffff0f0fffff,0xa0a0a0a0a0a0a0a0,0xffffffffcccccccc,0xffffffffecececec]] else if w == 0xf00eeee0f00eeee then [[0xeeee0000eeee,0xffff0000ffff,0xf0000000f000000,0xf00eeee0f00eeee,0xf0f0f0f0f0f0f0f,0xeeeeeeeeeeeeeeee,0xff000000ff000000]] else [[]]
  | 105 => if w == 0xc000c00 then [[0xc000c00,0xf0f0f0f,0xcc00cc00cc00cc00,0xfffffffff0f0f0f0],[0xc000c00,0xcc00cc00,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000c00,0xff00ff00,0xffffffff,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f],[0xc000c00,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000c00,0xf0f0f0f,0xcccccccccc00cc00,0xfffffffff0f0f0f0,0xffffffffff00ff00],[0xc000c00,0xcccccccc,0xffffffff,0xf000f000f000f00,0xf0f0f0f0f0f0f0f],[0xc000c00,0xf0f0f0f,0xff00ff00cc00cc00,0xffffffffcccccccc,0xfffffffff0f0f0f0],[0xc000c00,0xf0f0f0f,0xccc0ccc0ccc0ccc0,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0],[0xc000c00,0xf0f0f0f,0xfc00fc00fc00fc00,0xfcfcfcfcfcfcfcfc,0xfffffffff0f0f0f0],[0xc000c00,0xf0f0f0f,0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0],[0xc000c00,0xcccccccc,0xffffffff,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xffffffffff00ff00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcccccccccc00cc00,0xffffffffff00ff00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xccc0ccc0ccc0ccc0,0xfff0fff0fff0fff0],[0xc000c00,0xf0f0f0f,0xffffffffcc00cc00,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00],[0xc000c00,0xfcfcfcfc,0xffffffff,0xf000f000f000f00,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfcfcfcfc],[0xc000c00,0xf0f0f0f,0xfff0fff0ccc0ccc0,0xfff0fff0fff0fff0,0xffffffffcccccccc,0xfffffffff0f0f0f0],[0xc000c00,0xcc00cc00,0xffffffff,0xfff0fff0fff0fff,0xcc00cc00cc00cc00,0xf000f000f000f000],[0xc000c00,0xfff0fff0,0xffffffff,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f,0xfff0fff0fff0fff0],[0xc000c00,0xcc00cc00,0xffffffff,0x3f3f3f3f3f3f3f3f,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00],[0xc000c00,0xff00ffffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xff00ff0000000000],[0xc000c00,0xf0f0f0f,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfcfcfc,0xfffffffff0f0f0f0,0xffffffffff00ff00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfc00fc00fc00fc00,0xfcfcfcfcfcfcfcfc],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xff00ff00cc00cc00,0xffffffffcccccccc],[0xc000c00,0xff00ff00,0xffffffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xffffffffcccccccc],[0xc000c00,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0x33333333ffffffff,0xcc00cc00cc00cc00,0xcccccccc00000000],[0xc000c00,0xfff0fff0,0xffffffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xfff0fff0fff0fff0,0xffffffffcccccccc],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xffffffffcc00cc00,0xffffffffcccccccc,0xffffffffff00ff00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfff0fff0ccc0ccc0,0xfff0fff0fff0fff0,0xffffffffcccccccc],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfcfcfc,0xffffffffff00ff00],[0xc000c00,0xfcfcfcfc,0xffffffff,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfcfcfcfc,0xffffffffff00ff00]] else [[]]
  | 111 => if w == 0xcc00fefecc00fcfc then [[0xffff0000ffff,0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xcc00fefecc00fcfc,0xcc00ffffcc00ffff,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc]] else [[]]
  | 130 => if w == 0xeeee0000ecec then [[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xeeeeeeeeeeeeeeee,0xffffffffcccccccc,0xffffffffecececec],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xaaaaaaaa00000000,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc]] else [[]]
  | 133 => if w == 0xcc00ffffcc00fcfc then [[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc]] else [[]]
  | 134 => if w == 0xeca0ffffeca0ecec then [[0xffff0000cccc,0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0xeca0eca0eca0eca0,0xeca0ffffeca0ecec,0xffffffffcccccccc]] else [[]]
  | 135 => if w == 0xfffffffffcfc then [[0xfffffffffcfc,0xffffffffffff,0xfcfcfcfcfcfcfcfc,0xffff000000000000,0xffffffffffff0000,0xfffffffffffffcfc],[0xfffffffffcfc,0xffffffffffff,0xffff000000000000,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc],[0xfffffffffcfc,0xffffffffffff,0xffff000000000000,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xfffff0f0,0xffffffff,0xffff0000cccc,0xffff0000ffff,0xfffffffffcfc,0xfffff0f0fffff0f0,0xffffffffcccccccc],[0xffffffff,0xffff0000ffff,0xfffffffffcfc,0xffffffffffff,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc],[0xffffffff,0xffff0000ffff,0xfffffffffcfc,0xffffffffffff,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffffcccc,0xffffffff,0xffff0000f0f0,0xffff0000ffff,0xfffffffffcfc,0xffffccccffffcccc,0xfffffffff0f0f0f0],[0xffffffff,0xffff0000ffff,0xfffffffffcfc,0xffffffffffff,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc]] else [[]]
  | 136 => if w == 0xc000800 then [[0xc000800,0xf0f0f0f,0xcc008800cc008800,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa,0xfffffffff0f0f0f0],[0xc000800,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc008800cc008800,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa],[0xc000800,0xcc00cc00,0xffffffff,0xf0f0a0a0f0f0a0a,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa],[0xc000800,0xffffaaaa,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa]] else [[]]
  | 140 => if w == 0xffffccccfcfc then [[0xcccccccc,0xffffffff,0xffff0000f0f0,0xffff0000ffff,0xffffccccfcfc,0xfffffffff0f0f0f0]] else [[]]
  | 152 => if w == 0xfef0fefefcf0fcfc then [[0xffff0000ffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfef0fefefcf0fcfc,0xfefefefefcfcfcfc,0xfff0fff0fff0fff0,0xfff0fffffff0ffff]] else [[]]
  | 159 => if w == 0xeeaafefecc00fcfc then [[0xfcfc0000fcfc,0xffff0000ffff,0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xeeaaeeaacc00cc00,0xeeaafefecc00fcfc,0xfcfcfcfcfcfcfcfc]] else [[]]
  | 164 => if w == 0xff00fffffc00fcfc then [[0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0xff00fffffc00fcfc,0xff00ffffff00ffff,0xfffffffffcfcfcfc],[0xffff0000ffff,0xff00fffffc00fcfc,0xff00ffffff00ffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xffff0000ffff,0xff00fffffc00fcfc,0xff00ffffff00ffff,0xffffffffcccccccc,0xfffffffffcfcfcfc]] else [[]]
  | 166 => if w == 0xff00ffffec00ecec then [[0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xff00ffffec00ecec,0xff00ffffff00ffff,0xffffffffcccccccc,0xffffffffecececec]] else [[]]
  | 167 => if w == 0xfffffffffcf0fcfc then [[0xcccc0000cccc,0xffff0000ffff,0xcc00cc00cc00cc00,0xfffffffff0f0f0f0,0xfffffffffcf0fcf0,0xfffffffffcf0fcfc],[0xfcfc0000fcfc,0xffff0000ffff,0xcc00cc00cc00cc00,0xfcfcfcfcfcfcfcfc,0xfffffffff0f0f0f0,0xfffffffffcf0fcf0,0xfffffffffcf0fcfc],[0xffff0000cccc,0xffff0000ffff,0xcc00cc00cc00cc00,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xfffffffffcf0fcf0,0xfffffffffcf0fcfc]] else [[]]
  | 179 => if w == 0xf00efee0f00efee then [[0xeeee0000eeee,0xffff0000ffff,0xf000f000f000f00,0xf00efee0f00efee,0xf0f0f0f0f0f0f0f,0xeeeeeeeeeeeeeeee]] else [[]]
  | 181 => if w == 0xe0efefe0c0cfcfc then [[0xe0efefe0c0cfcfc,0xf0fffff0f0fffff,0xaaaaaaaa00000000,0xf0f00000f0f00000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc],[0xffff0000ffff,0xe0efefe0c0cfcfc,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc]] else [[]]
  | 191 => if w == 0xeeeeff00eeee then [[0xff000000,0xffffffff,0xeeee0000eeee,0xeeeeff00eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xff000000ff000000]] else [[]]
  | 198 => if w == 0xc000000 then [[0xc000000,0xf0f0f0f,0xcc000000cc000000,0xff000000ff000000,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xcc000000cc000000,0xcc00cc00cc00cc00,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xcc000000cc000000,0xcccc0000cccc0000,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xcc00c000cc00c000,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc000000cc000000,0xcccc0000cccc0000],[0xc000000,0xf0f0f0f,0xccc00000ccc00000,0xcccc0000cccc0000,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0],[0xc000000,0xff00ff00,0xffffffff,0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000],[0xc000000,0xf0f0f0f,0xcccc0000cc000000,0xcccc0000cccc0000,0xfffffffff0f0f0f0,0xffffffffff00ff00],[0xc000000,0xffff0000,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc000000cc000000,0xff000000ff000000],[0xc000000,0xf0f0f0f,0xff000000cc000000,0xff000000ff000000,0xffffffffcccccccc,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xfffffffff0f0f0f0,0xffffffffffff0000],[0xc000000,0xcccccccc,0xffffffff,0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xff000000ff000000],[0xc000000,0xf0f0f0f,0xfc000000fc000000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc000000cc000000,0xcc00cc00cc00cc00],[0xc000000,0xcc00cc00,0xffffffff,0xf0f00000f0f0000,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000000,0xff000000,0xffffffff,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f,0xff000000ff000000],[0xc000000,0xcccc0000,0xffffffff,0xf000f000f000f00,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xccc00000ccc00000,0xcccc0000cccc0000,0xfff0fff0fff0fff0],[0xc000000,0xfff0fff0,0xffffffff,0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000,0xfff0fff0fff0fff0],[0xc000000,0xcc00cc00,0xffffffff,0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xcccc0000cccc0000],[0xc000000,0xfffff0f0,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xff000000cc000000,0xff000000ff000000,0xffffffffcccccccc],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcccc0000cc000000,0xcccc0000cccc0000,0xffffffffff00ff00],[0xc000000,0xcc00cc00,0xffffffff,0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xff000000ff000000],[0xc000000,0xff000000,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xff000000ff000000],[0xc000000,0xff000000,0xffffffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xff000000ff000000,0xffffffffcccccccc],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xffffffffffff0000],[0xc000000,0xcccc0000,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xcccc0000cccc0000],[0xc000000,0xcccc0000,0xffffffff,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000,0xffffffffff00ff00],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc00c000cc00c000,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0],[0xc000000,0xfcfcfcfc,0xffffffff,0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfcfcfcfc,0xff000000ff000000],[0xc000000,0xcc00cc00,0xffffffff,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xffffffffffff0000],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfc000000fc000000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000],[0xc000000,0xcccc0000,0xffffffff,0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000,0xff000000ff000000],[0xc000000,0xff000000,0xffffffff,0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000,0xff000000ff000000]] else [[]]
  | 204 => if w == 0xfe00fefefc00fcfc then [[0xffff0000ffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfe00fefefc00fcfc,0xfefefefefcfcfcfc,0xff00ffffff00ffff]] else [[]]
  | _ => [[]]
def one : List Word := [0x0,0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000,0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff0000000000,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000ffff0000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffffffff00000000,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000,0xffffffffffffffff]
def two : List Word := [0x0,0xffff,0xff00ff,0xf0f0f0f,0x33333333,0x55555555,0x88888888,0xa0a0a0a0,0xaa00aa00,0xaaaa0000,0xaaaaaaaa,0xc0c0c0c0,0xcc00cc00,0xcccc0000,0xcccccccc,0xeeeeeeee,0xf000f000,0xf0f00000,0xf0f0f0f0,0xfafafafa,0xfcfcfcfc,0xff000000,0xff00ff00,0xffaaffaa,0xffccffcc,0xfff0fff0,0xffff0000,0xffffaaaa,0xffffcccc,0xfffff0f0,0xffffff00,0xffffffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0x888800008888,0xa0a00000a0a0,0xaa000000aa00,0xaaaa00000000,0xaaaa0000aaaa,0xc0c00000c0c0,0xcc000000cc00,0xcccc00000000,0xcccc0000cccc,0xeeee0000eeee,0xf0000000f000,0xf0f000000000,0xf0f00000f0f0,0xfafa0000fafa,0xfcfc0000fcfc,0xff0000000000,0xff000000ff00,0xffaa0000ffaa,0xffcc0000ffcc,0xfff00000fff0,0xffff00000000,0xffff0000aaaa,0xffff0000cccc,0xffff0000f0f0,0xffff0000ff00,0xffff0000ffff,0xffffffffffff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x88008800880088,0xa000a000a000a0,0xaa000000aa0000,0xaa00aa00000000,0xaa00aa00aa00aa,0xc000c000c000c0,0xcc000000cc0000,0xcc00cc00000000,0xcc00cc00cc00cc,0xee00ee00ee00ee,0xf0000000f00000,0xf000f000000000,0xf000f000f000f0,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000000000,0xff000000ff0000,0xff00aa00ff00aa,0xff00cc00ff00cc,0xff00f000ff00f0,0xff00ff00000000,0xff00ff00aa00aa,0xff00ff00cc00cc,0xff00ff00f000f0,0xff00ff00ff0000,0xff00ff00ff00ff,0xff00ffffffffff,0xffffff00ffffff,0x303030303030303,0x505050505050505,0x808080808080808,0xa000a000a000a00,0xa0a00000a0a0000,0xa0a0a0a00000000,0xa0a0a0a0a0a0a0a,0xc000c000c000c00,0xc0c00000c0c0000,0xc0c0c0c00000000,0xc0c0c0c0c0c0c0c,0xe0e0e0e0e0e0e0e,0xf0000000f000000,0xf000f0000000000,0xf000f000f000f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0f000000000000,0xf0f00000f0f0000,0xf0f0a0a0f0f0a0a,0xf0f0c0c0f0f0c0c,0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0f0f0f0a0a0a0a,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff,0xf0fffff0f0fffff,0xfff0fff0fff0fff,0x1111111111111111,0x2020202020202020,0x2200220022002200,0x2222000022220000,0x2222222200000000,0x2222222222222222,0x3000300030003000,0x3030000030300000,0x3030303000000000,0x3030303030303030,0x3232323232323232,0x3300000033000000,0x3300330000000000,0x3300330033003300,0x3322332233223322,0x3330333033303330,0x3333000000000000,0x3333000033330000,0x3333222233332222,0x3333303033333030,0x3333330033333300,0x3333333300000000,0x3333333322222222,0x3333333330303030,0x3333333333003300,0x3333333333330000,0x3333333333333333,0x33333333ffffffff,0x3333ffff3333ffff,0x33ff33ff33ff33ff,0x3f3f3f3f3f3f3f3f,0x4040404040404040,0x4400440044004400,0x4444000044440000,0x4444444400000000,0x4444444444444444,0x5000500050005000,0x5050000050500000,0x5050505000000000,0x5050505050505050,0x5454545454545454,0x5500000055000000,0x5500550000000000,0x5500550055005500,0x5544554455445544,0x5550555055505550,0x5555000000000000,0x5555000055550000,0x5555444455554444,0x5555505055555050,0x5555550055555500,0x5555555500000000,0x5555555544444444,0x5555555550505050,0x5555555555005500,0x5555555555550000,0x5555555555555555,0x55555555ffffffff,0x5555ffff5555ffff,0x55ff55ff55ff55ff,0x5f5f5f5f5f5f5f5f,0x7777777777777777,0x8000800080008000,0x8080000080800000,0x8080808000000000,0x8080808080808080,0x8800000088000000,0x8800880000000000,0x8800880088008800,0x8880888088808880,0x8888000000000000,0x8888000088880000,0x8888808088888080,0x8888880088888800,0x8888888800000000,0x8888888880808080,0x8888888888008800,0x8888888888880000,0x8888888888888888,0x88888888ffffffff,0x8888ffff8888ffff,0x88ff88ff88ff88ff,0x8f8f8f8f8f8f8f8f,0xa0000000a0000000,0xa000a00000000000,0xa000a000a000a000,0xa080a080a080a080,0xa0a0000000000000,0xa0a00000a0a00000,0xa0a08080a0a08080,0xa0a0a000a0a0a000,0xa0a0a0a000000000,0xa0a0a0a080808080,0xa0a0a0a0a000a000,0xa0a0a0a0a0a00000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0ffffffff,0xa0a0ffffa0a0ffff,0xa0ffa0ffa0ffa0ff,0xa800a800a800a800,0xa8a80000a8a80000,0xa8a8a8a800000000,0xa8a8a8a8a8a8a8a8,0xaa00000000000000,0xaa000000aa000000,0xaa008800aa008800,0xaa00a000aa00a000,0xaa00aa0000000000,0xaa00aa0088008800,0xaa00aa00a000a000,0xaa00aa00aa000000,0xaa00aa00aa00aa00,0xaa00aa00ffffffff,0xaa00ffffaa00ffff,0xaa880000aa880000,0xaa88aa8800000000,0xaa88aa88aa88aa88,0xaaa00000aaa00000,0xaaa0aaa000000000,0xaaa0aaa0aaa0aaa0,0xaaaa000000000000,0xaaaa000088880000,0xaaaa0000a0a00000,0xaaaa0000aa000000,0xaaaa0000aaaa0000,0xaaaa0000ffffffff,0xaaaa888800000000,0xaaaa8888aaaa8888,0xaaaaa0a000000000,0xaaaaa0a0aaaaa0a0,0xaaaaaa0000000000,0xaaaaaa00aaaaaa00,0xaaaaaaaa00000000,0xaaaaaaaa88888888,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaffffffff,0xaaaaffff0000ffff,0xaaaaffffaaaaffff,0xaaff00ffaaff00ff,0xaaffaaff00ff00ff,0xaaffaaffaaffaaff,0xaf0faf0faf0faf0f,0xafaf0f0fafaf0f0f,0xafafafaf0f0f0f0f,0xafafafafafafafaf,0xb3b3b3b3b3b3b3b3,0xbb33bb33bb33bb33,0xbbbb3333bbbb3333,0xbbbbbbbb33333333,0xbbbbbbbbbbbbbbbb,0xc0000000c0000000,0xc000c00000000000,0xc000c000c000c000,0xc080c080c080c080,0xc0c0000000000000,0xc0c00000c0c00000,0xc0c08080c0c08080,0xc0c0c000c0c0c000,0xc0c0c0c000000000,0xc0c0c0c080808080,0xc0c0c0c0c000c000,0xc0c0c0c0c0c00000,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0ffffffff,0xc0c0ffffc0c0ffff,0xc0ffc0ffc0ffc0ff,0xc800c800c800c800,0xc8c80000c8c80000,0xc8c8c8c800000000,0xc8c8c8c8c8c8c8c8,0xcc00000000000000,0xcc000000cc000000,0xcc008800cc008800,0xcc00c000cc00c000,0xcc00cc0000000000,0xcc00cc0088008800,0xcc00cc00c000c000,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xcc00cc00ffffffff,0xcc00ffffcc00ffff,0xcc880000cc880000,0xcc88cc8800000000,0xcc88cc88cc88cc88,0xccc00000ccc00000,0xccc0ccc000000000,0xccc0ccc0ccc0ccc0,0xcccc000000000000,0xcccc000088880000,0xcccc0000c0c00000,0xcccc0000cc000000,0xcccc0000cccc0000,0xcccc0000ffffffff,0xcccc888800000000,0xcccc8888cccc8888,0xccccc0c000000000,0xccccc0c0ccccc0c0,0xcccccc0000000000,0xcccccc00cccccc00,0xcccccccc00000000,0xcccccccc88888888,0xccccccccc0c0c0c0,0xcccccccccc00cc00,0xcccccccccccc0000,0xcccccccccccccccc,0xccccccccffffffff,0xccccffff0000ffff,0xccccffffccccffff,0xccff00ffccff00ff,0xccffccff00ff00ff,0xccffccffccffccff,0xcf0fcf0fcf0fcf0f,0xcfcf0f0fcfcf0f0f,0xcfcfcfcf0f0f0f0f,0xcfcfcfcfcfcfcfcf,0xd5d5d5d5d5d5d5d5,0xdd55dd55dd55dd55,0xdddd5555dddd5555,0xdddddddd55555555,0xdddddddddddddddd,0xe000e000e000e000,0xe0e00000e0e00000,0xe0e0e0e000000000,0xe0e0e0e0e0e0e0e0,0xeac0eac0eac0eac0,0xeaeac0c0eaeac0c0,0xeaeaeaeac0c0c0c0,0xeaeaeaeaeaeaeaea,0xeca0eca0eca0eca0,0xececa0a0ececa0a0,0xececececa0a0a0a0,0xecececececececec,0xee000000ee000000,0xee00ee0000000000,0xee00ee00ee00ee00,0xeeaacc00eeaacc00,0xeeaaeeaacc00cc00,0xeeaaeeaaeeaaeeaa,0xeeccaa00eeccaa00,0xeecceeccaa00aa00,0xeecceecceecceecc,0xeee0eee0eee0eee0,0xeeee000000000000,0xeeee0000eeee0000,0xeeeeaaaacccc0000,0xeeeeaaaaeeeeaaaa,0xeeeeccccaaaa0000,0xeeeecccceeeecccc,0xeeeee0e0eeeee0e0,0xeeeeee00eeeeee00,0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccccccc,0xeeeeeeeee0e0e0e0,0xeeeeeeeeee00ee00,0xeeeeeeeeeeee0000,0xeeeeeeeeeeeeeeee,0xeeeeeeeeffffffff,0xeeeeffffeeeeffff,0xeeffeeffeeffeeff,0xefefefefefefefef,0xf000000000000000,0xf0000000f0000000,0xf000a000f000a000,0xf000c000f000c000,0xf000f00000000000,0xf000f000a000a000,0xf000f000c000c000,0xf000f000f0000000,0xf000f000f000f000,0xf000f000ffffffff,0xf000fffff000ffff,0xf0a00000f0a00000,0xf0a0f0a000000000,0xf0a0f0a0f0a0f0a0,0xf0c00000f0c00000,0xf0c0f0c000000000,0xf0c0f0c0f0c0f0c0,0xf0f0000000000000,0xf0f00000a0a00000,0xf0f00000c0c00000,0xf0f00000f0000000,0xf0f00000f0f00000,0xf0f00000ffffffff,0xf0f0a0a000000000,0xf0f0a0a0f0f0a0a0,0xf0f0c0c000000000,0xf0f0c0c0f0f0c0c0,0xf0f0f00000000000,0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f000f000,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0ffffffff,0xf0f0ffff0000ffff,0xf0f0fffff0f0ffff,0xf0ff00fff0ff00ff,0xf0fff0ff00ff00ff,0xf0fff0fff0fff0ff,0xf333f333f333f333,0xf3f33333f3f33333,0xf3f3f3f333333333,0xf3f3f3f3f3f3f3f3,0xf555f555f555f555,0xf5f55555f5f55555,0xf5f5f5f555555555,0xf5f5f5f5f5f5f5f5,0xf888f888f888f888,0xf8f88888f8f88888,0xf8f8f8f888888888,0xf8f8f8f8f8f8f8f8,0xfa000000fa000000,0xfa00fa0000000000,0xfa00fa00fa00fa00,0xfaaaf000faaaf000,0xfaaafaaaf000f000,0xfaaafaaafaaafaaa,0xfac8fac8fac8fac8,0xfaf0aa00faf0aa00,0xfaf0faf0aa00aa00,0xfaf0faf0faf0faf0,0xfafa000000000000,0xfafa0000fafa0000,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa,0xfafac8c8fafac8c8,0xfafaf0f0aaaa0000,0xfafaf0f0fafaf0f0,0xfafafa00fafafa00,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfafafafac8c8c8c8,0xfafafafaf0f0f0f0,0xfafafafafa00fa00,0xfafafafafafa0000,0xfafafafafafafafa,0xfafafafaffffffff,0xfafafffffafaffff,0xfafffafffafffaff,0xfbfbfbfbfbfbfbfb,0xfc000000fc000000,0xfc00fc0000000000,0xfc00fc00fc00fc00,0xfca8fca8fca8fca8,0xfcccf000fcccf000,0xfcccfcccf000f000,0xfcccfcccfcccfccc,0xfcf0cc00fcf0cc00,0xfcf0fcf0cc00cc00,0xfcf0fcf0fcf0fcf0,0xfcfc000000000000,0xfcfc0000fcfc0000,0xfcfca8a8fcfca8a8,0xfcfcccccf0f00000,0xfcfcccccfcfccccc,0xfcfcf0f0cccc0000,0xfcfcf0f0fcfcf0f0,0xfcfcfc00fcfcfc00,0xfcfcfcfc00000000,0xfcfcfcfca8a8a8a8,0xfcfcfcfccccccccc,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfc0000,0xfcfcfcfcfcfcfcfc,0xfcfcfcfcffffffff,0xfcfcfffffcfcffff,0xfcfffcfffcfffcff,0xfdfdfdfdfdfdfdfd,0xfeeefeeefeeefeee,0xfefafefafefafefa,0xfefcfefcfefcfefc,0xfefeeeeefefeeeee,0xfefefafafefefafa,0xfefefcfcfefefcfc,0xfefefefeeeeeeeee,0xfefefefefafafafa,0xfefefefefcfcfcfc,0xfefefefefefefefe,0xff00000000000000,0xff000000aa000000,0xff000000cc000000,0xff000000f0000000,0xff000000ff000000,0xff000000ffffffff,0xff00aa0000000000,0xff00aa00ff00aa00,0xff00cc0000000000,0xff00cc00ff00cc00,0xff00f00000000000,0xff00f000ff00f000,0xff00ff0000000000,0xff00ff00aa00aa00,0xff00ff00cc00cc00,0xff00ff00f000f000,0xff00ff00ff000000,0xff00ff00ff00ff00,0xff00ff00ffffffff,0xff00ffff0000ffff,0xff00ffffff00ffff,0xff0f0f0fff0f0f0f,0xff0fff0f0f0f0f0f,0xff0fff0fff0fff0f,0xff333333ff333333,0xff33ff3333333333,0xff33ff33ff33ff33,0xff555555ff555555,0xff55ff5555555555,0xff55ff55ff55ff55,0xff888888ff888888,0xff88ff8888888888,0xff88ff88ff88ff88,0xffa0a0a0ffa0a0a0,0xffa0ffa0a0a0a0a0,0xffa0ffa0ffa0ffa0,0xffaa000000000000,0xffaa0000ffaa0000,0xffaaaaaaff000000,0xffaaaaaaffaaaaaa,0xffaacc88ffaacc88,0xffaaf0a0ffaaf0a0,0xffaaff00aaaa0000,0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaacc88cc88,0xffaaffaaf0a0f0a0,0xffaaffaaff00ff00,0xffaaffaaffaa0000,0xffaaffaaffaaffaa,0xffaaffaaffffffff,0xffaaffffffaaffff,0xffafffafffafffaf,0xffbbffbbffbbffbb,0xffc0c0c0ffc0c0c0,0xffc0ffc0c0c0c0c0,0xffc0ffc0ffc0ffc0,0xffcc000000000000,0xffcc0000ffcc0000,0xffccaa88ffccaa88,0xffccccccff000000,0xffccccccffcccccc,0xffccf0c0ffccf0c0,0xffccff00cccc0000,0xffccff00ffccff00,0xffccffcc00000000,0xffccffccaa88aa88,0xffccffcccccccccc,0xffccffccf0c0f0c0,0xffccffccff00ff00,0xffccffccffcc0000,0xffccffccffccffcc,0xffccffccffffffff,0xffccffffffccffff,0xffcfffcfffcfffcf,0xffddffddffddffdd,0xffeaffeaffeaffea,0xffecffecffecffec,0xffeeeeeeffeeeeee,0xffeeffaaffeeffaa,0xffeeffccffeeffcc,0xffeeffeeeeeeeeee,0xffeeffeeffaaffaa,0xffeeffeeffccffcc,0xffeeffeeffeeffee,0xfff0000000000000,0xfff00000fff00000,0xfff0aaa0fff0aaa0,0xfff0ccc0fff0ccc0,0xfff0f0f0ff000000,0xfff0f0f0fff0f0f0,0xfff0ff00f0f00000,0xfff0ff00fff0ff00,0xfff0fff000000000,0xfff0fff0aaa0aaa0,0xfff0fff0ccc0ccc0,0xfff0fff0f0f0f0f0,0xfff0fff0ff00ff00,0xfff0fff0fff00000,0xfff0fff0fff0fff0,0xfff0fff0ffffffff,0xfff0fffffff0ffff,0xfff3fff3fff3fff3,0xfff5fff5fff5fff5,0xfff8fff8fff8fff8,0xfffafafafffafafa,0xfffaffaafffaffaa,0xfffafff0fffafff0,0xfffafffafafafafa,0xfffafffaffaaffaa,0xfffafffafff0fff0,0xfffafffafffafffa,0xfffcfcfcfffcfcfc,0xfffcffccfffcffcc,0xfffcfff0fffcfff0,0xfffcfffcfcfcfcfc,0xfffcfffcffccffcc,0xfffcfffcfff0fff0,0xfffcfffcfffcfffc,0xfffefffefffefffe,0xffff000000000000,0xffff0000aaaa0000,0xffff0000cccc0000,0xffff0000f0f00000,0xffff0000ff000000,0xffff0000ffff0000,0xffff0000ffffffff,0xffff00ff00ff00ff,0xffff00ffffff00ff,0xffff0f0f0f0f0f0f,0xffff0f0fffff0f0f,0xffff333333333333,0xffff3333ffff3333,0xffff555555555555,0xffff5555ffff5555,0xffff888888888888,0xffff8888ffff8888,0xffffa0a0a0a0a0a0,0xffffa0a0ffffa0a0,0xffffaa00aa00aa00,0xffffaa00ffffaa00,0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaacccc8888,0xffffaaaaf0f0a0a0,0xffffaaaaff00aa00,0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffaaaaffffffff,0xffffaaffffffaaff,0xffffafafffffafaf,0xffffbbbbffffbbbb,0xffffc0c0c0c0c0c0,0xffffc0c0ffffc0c0,0xffffcc00cc00cc00,0xffffcc00ffffcc00,0xffffcccc00000000,0xffffccccaaaa8888,0xffffcccccccccccc,0xffffccccf0f0c0c0,0xffffccccff00cc00,0xffffccccffff0000,0xffffccccffffcccc,0xffffccccffffffff,0xffffccffffffccff,0xffffcfcfffffcfcf,0xffffddddffffdddd,0xffffeaeaffffeaea,0xffffececffffecec,0xffffeeaaffffeeaa,0xffffeeccffffeecc,0xffffeeeeeeeeeeee,0xffffeeeeffffaaaa,0xffffeeeeffffcccc,0xffffeeeeffffeeee,0xfffff000f000f000,0xfffff000fffff000,0xfffff0f000000000,0xfffff0f0aaaaa0a0,0xfffff0f0ccccc0c0,0xfffff0f0f0f0f0f0,0xfffff0f0ff00f000,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xfffff0f0ffffffff,0xfffff0fffffff0ff,0xfffff3f3fffff3f3,0xfffff5f5fffff5f5,0xfffff8f8fffff8f8,0xfffffaaafffffaaa,0xfffffaf0fffffaf0,0xfffffafafafafafa,0xfffffafaffffaaaa,0xfffffafafffff0f0,0xfffffafafffffafa,0xfffffcccfffffccc,0xfffffcf0fffffcf0,0xfffffcfcfcfcfcfc,0xfffffcfcffffcccc,0xfffffcfcfffff0f0,0xfffffcfcfffffcfc,0xfffffefefffffefe,0xffffff0000000000,0xffffff00aaaaaa00,0xffffff00cccccc00,0xffffff00f0f0f000,0xffffff00ff00ff00,0xffffff00ffff0000,0xffffff00ffffff00,0xffffff00ffffffff,0xffffff0fffffff0f,0xffffff33ffffff33,0xffffff55ffffff55,0xffffff88ffffff88,0xffffffa0ffffffa0,0xffffffaaffaaffaa,0xffffffaaffffaaaa,0xffffffaaffffff00,0xffffffaaffffffaa,0xffffffc0ffffffc0,0xffffffccffccffcc,0xffffffccffffcccc,0xffffffccffffff00,0xffffffccffffffcc,0xffffffeeffffffee,0xfffffff0fff0fff0,0xfffffff0fffff0f0,0xfffffff0ffffff00,0xfffffff0fffffff0,0xfffffffafffffffa,0xfffffffcfffffffc,0xffffffff00000000,0xffffffff0000ffff,0xffffffff00ff00ff,0xffffffff0f0f0f0f,0xffffffff33333333,0xffffffff55555555,0xffffffff88888888,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffaaaaaaaa,0xffffffffaaaaffff,0xffffffffaaffaaff,0xffffffffafafafaf,0xffffffffbbbbbbbb,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffcccccccc,0xffffffffccccffff,0xffffffffccffccff,0xffffffffcfcfcfcf,0xffffffffdddddddd,0xffffffffeaeaeaea,0xffffffffecececec,0xffffffffeeaaeeaa,0xffffffffeecceecc,0xffffffffeeeeaaaa,0xffffffffeeeecccc,0xffffffffeeeeeeee,0xfffffffff000f000,0xfffffffff0f00000,0xfffffffff0f0f0f0,0xfffffffff0f0ffff,0xfffffffff0fff0ff,0xfffffffff3f3f3f3,0xfffffffff5f5f5f5,0xfffffffff8f8f8f8,0xfffffffffaaafaaa,0xfffffffffaf0faf0,0xfffffffffafaaaaa,0xfffffffffafaf0f0,0xfffffffffafafafa,0xfffffffffcccfccc,0xfffffffffcf0fcf0,0xfffffffffcfccccc,0xfffffffffcfcf0f0,0xfffffffffcfcfcfc,0xfffffffffefefefe,0xffffffffff000000,0xffffffffff00ff00,0xffffffffff00ffff,0xffffffffff0fff0f,0xffffffffff33ff33,0xffffffffff55ff55,0xffffffffff88ff88,0xffffffffffa0ffa0,0xffffffffffaaaaaa,0xffffffffffaaff00,0xffffffffffaaffaa,0xffffffffffc0ffc0,0xffffffffffcccccc,0xffffffffffccff00,0xffffffffffccffcc,0xffffffffffeeffee,0xfffffffffff0f0f0,0xfffffffffff0ff00,0xfffffffffff0fff0,0xfffffffffffafffa,0xfffffffffffcfffc,0xffffffffffff0000,0xffffffffffff00ff,0xffffffffffff0f0f,0xffffffffffff3333,0xffffffffffff5555,0xffffffffffff8888,0xffffffffffffa0a0,0xffffffffffffaa00,0xffffffffffffaaaa,0xffffffffffffc0c0,0xffffffffffffcc00,0xffffffffffffcccc,0xffffffffffffeeee,0xfffffffffffff000,0xfffffffffffff0f0,0xfffffffffffffafa,0xfffffffffffffcfc,0xffffffffffffff00,0xffffffffffffffaa,0xffffffffffffffcc,0xfffffffffffffff0,0xffffffffffffffff]
def minHi : List Word := [0xeeee0f0fefef,0xeeeecc00eeee,0xfefefcfcfcfc,0xffffccccfcfc,0xffffecececec,0xfffffff0fffc,0xc00eeee0c00eeee,0xc0cffff0c0cfcfc,0xe0efefe0c0cfcfc,0xf0fffff0c0cecec,0xf0fffff0f00fffc,0xcc00fefecc00fcfc,0xcc00ffffcc00ecec,0xececeeeeecececec,0xeeeeeeeeccccecec]
def maxLo : List Word := [0xc00cc00,0xc000c000c00,0xeeee0000ecec]
def hiFactors : List Word := [0xeeee0f0fefef,0xeeeecc00eeee,0xeeeeff00eeee,0xeeeeff00ffee,0xeeeefff0fffe,0xfefefcfcfcfc,0xffffccccfcfc,0xffffecececec,0xfffffcfcfcfc,0xfffffffffcfc,0xc00eeee0c00eeee,0xc0cffff0c0cfcfc,0xe0efefe0c0cfcfc,0xf00eeee0f00eeee,0xf00efee0f00efee,0xf0fefef0f00efee,0xf0fffff0c0cecec,0xf0fffff0c0cfcfc,0xf0fffff0f0ffcfc,0xcc00fefecc00fcfc,0xcc00ffffcc00ecec,0xcc00ffffcc00fcfc,0xeca0ffffeca0ecec,0xeeaafefecc00fcfc,0xfcf0fffffcf0fcfc,0xfe00fefefc00fcfc,0xfef0fefefcf0fcfc,0xfefefefefc00fcfc,0xff00ffffec00ecec,0xff00fffffc00fcfc,0xfff0ffffece0ecec,0xfff0fffffcf0fcfc,0xffffffffcc00fcfc,0xffffffffec00ecec,0xfffffffffc00fcfc,0xfffffffffcf0fcfc]
def loFactors : List Word := [0xc000000,0xc000800,0xc000c00,0xc00cc00,0xc000c000c00,0xeeee0000ecec]

def needed : Nat → Word → Requests
  | 0,_ => [[]]
  | 1,w => req1 w
  | 2,w => req2 w
  | 3,w => req3 w
  | 4,w => if w == target then [] else [[]]
  | _+5,_ => [[]]
def bank : Nat → List Word
  | 0 => base
  | 1 => one
  | _ => two
def ok3 (w : Word) : Bool :=
  w != target && w != ~~~target &&
  (if w &&& target == target then
    minHi.any (fun m => m &&& w == m) &&
    (!(minHi.any (fun m => w &&& m == target)) || hiFactors.contains w)
   else true) &&
  (if w ||| target == target then
    maxLo.any (fun m => m ||| w == m) &&
    (!(maxLo.any (fun m => w ||| m == target)) || loFactors.contains w)
   else true)
def shape : Nat → Word → Bool
  | 0,w => base.contains w
  | 1,w => one.contains w
  | 2,w => two.contains w
  | 3,w => ok3 w
  | _+4,_ => true

def charge (S : Finset Word) (q : Requests) : Prop :=
  ∃ t ∈ q, ∀ w ∈ t, w ∈ S

def fits (q : Requests) (t : Trace) : Bool :=
  (decide (9 < t.toFinset.card)) || q.any (fun r => r.all (fun w => t.contains w))
def unaryOK (d : Nat) (a z : Word) (added : Trace) : Bool :=
  let q := needed (d+1) z
  if q == [[]] then true else (needed d a).all (fun t => fits q (added++t))
def binaryOK (d : Nat) (a b z : Word) : Bool :=
  let q := needed (d+1) z
  if q == [[]] then true else
    (needed d a).all (fun t => (needed d b).all (fun u => fits q (z::(t++u))))
def U (d : Nat) (a : Word) : Bool :=
  shape (d+1) a && unaryOK d a a [] &&
  shape (d+1) (~~~a) && unaryOK d a (~~~a) [~~~a]
def B (d : Nat) (a b : Word) : Bool :=
  shape (d+1) (a &&& b) && binaryOK d a b (a &&& b) &&
  shape (d+1) (a ||| b) && binaryOK d a b (a ||| b)
def rowCheck (d : Nat) (a : Word) : Bool :=
  U d a && (bank d).all (fun b => B d a b)

theorem fits_sound {S : Finset Word} (cap : S.card ≤ 9) {q t}
    (ok : fits q t = true) (cover : ∀ w ∈ t, w ∈ S) : charge S q := by
  have sub : t.toFinset ⊆ S := by intro w hw; exact cover w (by simpa using hw)
  have size := (Finset.card_le_card sub).trans cap
  have h : q.any (fun r => r.all (fun w => t.contains w)) = true := by
    simpa [fits,show ¬9 < t.toFinset.card by omega] using ok
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp h
  exact ⟨r,hr,fun w hw => cover w (List.contains_iff_mem.mp (List.all_eq_true.mp hr' w hw))⟩

theorem charge_unit (S : Finset Word) : charge S [[]] := ⟨[],by simp,by simp⟩

theorem unary_sound {S : Finset Word} (cap : S.card ≤ 9) {d a z extra}
    (ok : unaryOK d a z extra = true) (pa : charge S (needed d a))
    (fresh : ∀ w ∈ extra, w ∈ S) : charge S (needed (d+1) z) := by
  by_cases eq : needed (d+1) z = [[]]
  · rw [eq]; exact charge_unit S
  have allgood : (needed d a).all (fun t => fits (needed (d+1) z) (extra++t)) = true := by
    simpa [unaryOK,eq] using ok
  obtain ⟨t,ht,st⟩ := pa
  exact fits_sound cap (List.all_eq_true.mp allgood t ht) (by
    intro w hw
    rcases List.mem_append.mp hw with hh | hh
    · exact fresh w hh
    · exact st w hh)

theorem binary_sound {S : Finset Word} (cap : S.card ≤ 9) {d a b z}
    (ok : binaryOK d a b z = true) (pa : charge S (needed d a)) (pb : charge S (needed d b))
    (fresh : z ∈ S) : charge S (needed (d+1) z) := by
  by_cases eq : needed (d+1) z = [[]]
  · rw [eq]; exact charge_unit S
  have allgood : (needed d a).all (fun t => (needed d b).all (fun u =>
      fits (needed (d+1) z) (z::(t++u)))) = true := by simpa [binaryOK,eq] using ok
  obtain ⟨t,ht,st⟩ := pa
  obtain ⟨u,hu,su⟩ := pb
  exact fits_sound cap (List.all_eq_true.mp (List.all_eq_true.mp allgood t ht) u hu) (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact fresh
    rcases List.mem_append.mp hw with hh|hh
    · exact st w hh
    · exact su w hh)

theorem hitHi {a b : Word} (ha : ok3 a = true) (hb : ok3 b = true)
    (eq : a &&& b = target) : a ∈ hiFactors := by
  have hx : a &&& target = target := by rw [←eq]; simp [←BitVec.and_assoc]
  have hy : b &&& target = target := by rw [←eq,BitVec.and_comm b (a &&& b)]; simp [BitVec.and_assoc]
  simp only [ok3,Bool.and_eq_true,hx,hy,beq_self_eq_true,if_true] at ha hb
  obtain ⟨m,hm,hm'⟩ := List.any_eq_true.mp hb.1.2.1
  have hh : minHi.all (fun w => w &&& target == target) = true := by decide +kernel
  have mm : m &&& target = target := beq_iff_eq.mp (List.all_eq_true.mp hh m hm)
  have mb : m &&& b = m := beq_iff_eq.mp hm'
  have matchEq : a &&& m = target := by bv_decide
  have hex : minHi.any (fun w => a &&& w == target)=true := List.any_eq_true.mpr ⟨m,hm,beq_iff_eq.mpr matchEq⟩
  apply List.contains_iff_mem.mp
  simpa only [hex,Bool.not_true,Bool.false_or] using ha.1.2.2

theorem hitLo {a b : Word} (ha : ok3 a = true) (hb : ok3 b = true)
    (eq : a ||| b = target) : a ∈ loFactors := by
  have hx : a ||| target = target := by rw [←eq]; simp [←BitVec.or_assoc]
  have hy : b ||| target = target := by rw [←eq,BitVec.or_comm b (a ||| b)]; simp [BitVec.or_assoc]
  simp only [ok3,Bool.and_eq_true,hx,hy,beq_self_eq_true,if_true] at ha hb
  obtain ⟨m,hm,hm'⟩ := List.any_eq_true.mp hb.2.1
  have hh : maxLo.all (fun w => w ||| target == target) = true := by decide +kernel
  have mm : m ||| target = target := beq_iff_eq.mp (List.all_eq_true.mp hh m hm)
  have mb : m ||| b = m := beq_iff_eq.mp hm'
  have matchEq : a ||| m = target := by bv_decide
  have hex : maxLo.any (fun w => a ||| w == target)=true := List.any_eq_true.mpr ⟨m,hm,beq_iff_eq.mpr matchEq⟩
  apply List.contains_iff_mem.mp
  simpa only [hex,Bool.not_true,Bool.false_or] using ha.2.2

section Certificate
variable (c0 : base.all (rowCheck 0)=true)
  (c1 : one.all (rowCheck 1)=true) (c2 : two.all (rowCheck 2)=true)
  (ch : hiFactors.all (fun a => hiFactors.all (fun b => binaryOK 3 a b (a &&& b)))=true)
  (cl : loFactors.all (fun a => loFactors.all (fun b => binaryOK 3 a b (a ||| b)))=true)

include c0 c1 c2 ch cl
theorem steps {d : Nat} {a b : Word} (ha : shape d a = true) (hb : shape d b = true) :
    U d a=true ∧ B d a b=true := by
  have fromBank (k : Nat) (allgood : (bank k).all (rowCheck k)=true)
      (aa : a∈bank k) (bb : b∈bank k) : U k a=true ∧ B k a b=true := by
    have row := List.all_eq_true.mp allgood a aa
    simp only [rowCheck,Bool.and_eq_true] at row
    exact ⟨row.1,List.all_eq_true.mp row.2 b bb⟩
  match d with
  | 0 => exact fromBank 0 c0 (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
  | 1 => exact fromBank 1 c1 (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
  | 2 => exact fromBank 2 c2 (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
  | 3 =>
    change ok3 a=true at ha
    change ok3 b=true at hb
    have copy := ha
    simp only [ok3,Bool.and_eq_true,bne_iff_ne] at copy
    have nz : a ≠ target := copy.1.1.1
    have nc : ~~~a ≠ target := by intro h; have h' := congrArg (fun w : Word=> ~~~w) h; exact copy.1.1.2 (by simpa using h')
    have A : binaryOK 3 a b (a &&& b) = true := by
      by_cases h : a &&& b = target
      · exact List.all_eq_true.mp (List.all_eq_true.mp ch a (hitHi ha hb h)) b (hitHi hb ha (by simpa [BitVec.and_comm] using h))
      · simp [binaryOK,needed,h]
    have O : binaryOK 3 a b (a ||| b) = true := by
      by_cases h : a ||| b = target
      · exact List.all_eq_true.mp (List.all_eq_true.mp cl a (hitLo ha hb h)) b (hitLo hb ha (by simpa [BitVec.or_comm] using h))
      · simp [binaryOK,needed,h]
    exact ⟨by simp [U,shape,unaryOK,needed,nz,nc],by simp [B,shape,A,O]⟩
  | k+4 => simp [U,B,shape,unaryOK,binaryOK,needed,Nat.add_assoc]

theorem invariant {S : Finset Word} (cap : S.card ≤ 9) {d w} (hw : Build S d w) :
    shape d w = true ∧ charge S (needed d w) := by
  induction hw with
  | start h => exact ⟨List.contains_iff_mem.mpr h,charge_unit S⟩
  | weaken _ ih =>
    have t := (steps c0 c1 c2 ch cl ih.1 ih.1).1
    simp only [U,Bool.and_eq_true] at t
    exact ⟨t.1.1.1,unary_sound cap t.1.1.2 ih.2 (by simp)⟩
  | flip _ m ih =>
    have t := (steps c0 c1 c2 ch cl ih.1 ih.1).1
    simp only [U,Bool.and_eq_true] at t
    exact ⟨t.1.2,unary_sound cap t.2 ih.2 (by simpa using m)⟩
  | both _ _ m ia ib =>
    have t := (steps c0 c1 c2 ch cl ia.1 ib.1).2
    simp only [B,Bool.and_eq_true] at t
    exact ⟨t.1.1.1,binary_sound cap t.1.1.2 ia.2 ib.2 m⟩
  | either _ _ m ia ib =>
    have t := (steps c0 c1 c2 ch cl ia.1 ib.1).2
    simp only [B,Bool.and_eq_true] at t
    exact ⟨t.1.2,binary_sound cap t.2 ia.2 ib.2 m⟩

theorem reject {S : Finset Word} (cap : S.card ≤ 9) (h : Build S 4 target) : False := by
  have t := (invariant c0 c1 c2 ch cl cap h).2
  simpa [needed,charge] using t
end Certificate

end PEqualNP.Outside.Grant135919.Stock
