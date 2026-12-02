import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_179.BasisFour

/-- Each packed matching has one bit in each physical row and code column. -/
def matchings : List Nat := [33825, 18465, 33345, 10305, 17025, 9345, 33810, 18450, 33090, 6210, 16770, 5250, 33300, 10260, 33060, 6180, 8580, 4740, 16920, 9240, 16680, 5160, 8520, 4680]

def hasZeroNibble (w : Nat) : Bool :=
  (w &&& 15) == 0 || ((w >>> 4) &&& 15) == 0 ||
    ((w >>> 8) &&& 15) == 0 || ((w >>> 12) &&& 15) == 0

/-- Zero indicates even determinant, one indicates an uncovered word, two
indicates a cover, and three would record a disagreement with uniqueness. -/
def outcome (w : Nat) : Nat := Id.run do
  let hits := matchings.filter (fun p => (w &&& p) == p)
  if hits.length % 2 == 0 then return 0
  let port := hits.foldl (fun a p => a ^^^ p) 0
  let ok := (List.range 15).all (fun k => hasZeroNibble (port ^^^ (w &&& (4369*(k+1)))))
  if ok != (hits.length == 1) then return 3
  return if ok then 2 else 1

/-- Permuting the four nonzero physical rows into increasing order. -/
def matrices (a : Nat) : List Nat := do
  let o ← List.range (15-a)
  let b := a+1+o
  let t ← List.range (15-b)
  let c := b+1+t
  let u ← List.range (15-c)
  let d := c+1+u
  return a+16*b+256*c+4096*d

def census (a : Nat) : Nat × Nat × Nat × Nat :=
  (matrices a).foldl (fun counts w =>
    match outcome w with
    | 0 => (counts.1+1,counts.2.1,counts.2.2.1,counts.2.2.2)
    | 1 => (counts.1,counts.2.1+1,counts.2.2.1,counts.2.2.2)
    | 2 => (counts.1,counts.2.1,counts.2.2.1+1,counts.2.2.2)
    | _ => (counts.1,counts.2.1,counts.2.2.1,counts.2.2.2+1)) (0,0,0,0)

set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem part1 : census 1 = (140,24,200,0) := by decide +kernel
theorem part2 : census 2 = (110,24,152,0) := by decide +kernel
theorem part3 : census 3 = (92,86,42,0) := by decide +kernel
theorem part4 : census 4 = (61,16,88,0) := by decide +kernel
theorem part5 : census 5 = (48,57,15,0) := by decide +kernel
theorem part6 : census 6 = (36,36,12,0) := by decide +kernel
theorem part7 : census 7 = (24,23,9,0) := by decide +kernel
theorem part8 : census 8 = (7,3,25,0) := by decide +kernel
theorem part9 : census 9 = (4,16,0,0) := by decide +kernel
theorem part10 : census 10 = (2,8,0,0) := by decide +kernel
theorem part11 : census 11 = (0,4,0,0) := by decide +kernel
theorem part12 : census 12 = (1,0,0,0) := by decide +kernel
theorem part13 : census 13 = (0,0,0,0) := by decide +kernel
theorem part14 : census 14 = (0,0,0,0) := by decide +kernel
theorem part15 : census 15 = (0,0,0,0) := by decide +kernel

def total : Nat × Nat × Nat × Nat :=
  (List.range 15).foldl (fun z i =>
    let t := census (i+1)
    (z.1+t.1,z.2.1+t.2.1,z.2.2.1+t.2.2.1,z.2.2.2+t.2.2.2)) (0,0,0,0)

theorem counted : total = (525,297,543,0) := by
  unfold total
  rw [show List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] by decide]
  simp only [List.foldl_cons,List.foldl_nil]
  norm_num only [Nat.reduceAdd,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15]

end PEqualNP.Outside.L_pcx_179.BasisFour
