import Std.Tactic.BVDecide
import PEqualNP.Defs

namespace OrderThreeSuffix

abbrev Sig := BitVec 7
abbrev Sel := BitVec 5

def boards : List (Nat × Nat) := [(4, 4), (4, 4096), (4, 64), (4, 2), (20, 3745), (0, 8191), (8, 128)]
def incidence (p l : Nat) : Bool := [0,1,3,9].contains ((p+13-l)%13)
def hit (p l : Nat) (z : Nat × Nat) : Bool := z.1.testBit p && z.2.testBit l && incidence p l
def anyFlag (z : Nat × Nat) : Bool :=
  (List.range 13).any fun p => (List.range 13).any fun l => hit p l z
def rowUnion (z : Nat × Nat) : Bool :=
  (List.range 13).any fun p => p != 2 && (List.range 13).any fun l => hit p l z
def signature (f : Nat × Nat → Bool) : Sig :=
  BitVec.ofNat 7 ((boards.zipIdx.map fun (z,j) => if f z then 2^j else 0).sum)
def pencil (p m : Nat) (z : Nat × Nat) : Bool :=
  ([0,1,3,9].zipIdx).any fun (d,i) => m.testBit i && z.2.testBit ((p+13-d)%13)
def menu : List Sig := [0, 16, 31, 32, 33, 34, 36, 40, 48, 49, 50, 52, 56, 64, 112, 113, 114, 116, 120]

theorem suppliedSignatures :
    signature anyFlag = 79 ∧ signature rowUnion ∈ menu ∧
    ((List.range 13).all fun p => menu.contains (signature fun z => z.1.testBit p)) = true ∧
    ((List.range 13).all fun j => menu.contains (signature fun z => z.2.testBit j)) = true ∧
    ((List.range 13).all fun p => p == 2 || (List.range 16).all fun m =>
      menu.contains (signature (pencil p m))) = true := by decide +kernel

def initial (s : Sel) : Sig :=
  if s = 0 then 0 else
  if s = 1 then 16 else
  if s = 2 then 31 else
  if s = 3 then 32 else
  if s = 4 then 33 else
  if s = 5 then 34 else
  if s = 6 then 36 else
  if s = 7 then 40 else
  if s = 8 then 48 else
  if s = 9 then 49 else
  if s = 10 then 50 else
  if s = 11 then 52 else
  if s = 12 then 56 else
  if s = 13 then 64 else
  if s = 14 then 112 else
  if s = 15 then 113 else
  if s = 16 then 114 else
  if s = 17 then 116 else
  120

def combine (isOr : Bool) (x y : Sig) : Sig := if isOr then x ||| y else x &&& y

theorem noFour (a b c d e f g h i j : Sel) (o p q r : Bool) :
    let w0 := combine o (initial a) (initial b)
    let w1 := combine p (if c = 31 then w0 else initial c) (if d = 31 then w0 else initial d)
    let w2 := combine q (if e = 30 then w1 else if e = 31 then w0 else initial e) (if f = 30 then w1 else if f = 31 then w0 else initial f)
    let w3 := combine r (if g = 29 then w2 else if g = 30 then w1 else if g = 31 then w0 else initial g) (if h = 29 then w2 else if h = 30 then w1 else if h = 31 then w0 else initial h)
    (if i = 28 then w3 else if i = 29 then w2 else if i = 30 then w1 else if i = 31 then w0 else initial i) &&& (if j = 28 then w3 else if j = 29 then w2 else if j = 30 then w1 else if j = 31 then w0 else initial j) ≠ 79 := by
  unfold combine initial
  bv_decide

end OrderThreeSuffix
