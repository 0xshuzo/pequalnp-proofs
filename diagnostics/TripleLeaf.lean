import PEqualNP.Defs

namespace TripleLeaf

def neighborhoods : Array Nat := #[131233, 262466, 524934, 1293, 2584, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 274945, 549888, 51203, 102404, 204810, 409620, 819240]
def nb (r : Nat) : Nat := neighborhoods[r]!
def inds : List Nat := List.range 20
def dyads (R : List Nat) : List (Nat × Nat) :=
  R.flatMap fun i => (inds.filter (nb i).testBit).map fun j => (i,j)

-- A label is the mask of its positive raw sources. The rows occupy the low bits.
def leaves (R : List Nat) : List Nat := Id.run do
  let used := R.foldl (fun u i => u ||| nb i) 0
  let rows := R.map (fun i => 2^i)
  let cols := (inds.filter used.testBit).map (fun c => 2^(20+c))
  let extra := (inds.filter (fun i => !(R.contains i))).flatMap fun i =>
    ((inds.filter ((used &&& nb i).testBit)).sublists.map fun sub =>
      sub.foldl (fun (u : Nat) c => u ||| 2^(20+c)) 0)
  return (rows ++ cols ++ extra).eraseDups

def negs (R : List Nat) : List Nat := (List.range (2^R.length)).map fun mask => Id.run do
  let sub := ((List.range R.length).filter mask.testBit).map fun i => R[i]!
  let selected := sub.foldl (fun (u : Nat) i => u ||| 2^i) 0
  let excluded := sub.foldl (fun u i => u ||| nb i) 0
  return selected ||| (((2^20-1) ^^^ excluded) <<< 20)

structure Price where
  rows : List Nat
  weights : Array Int
  limit : Nat

def checked (p : Price) : Bool := Id.run do
  let yes := ((dyads p.rows).map fun e => 2^e.1 ||| 2^(20+e.2)).toArray
  let no := (negs p.rows).toArray
  let works := (leaves p.rows).all fun leaf => Id.run do
    let pos := (List.range yes.size).filter fun i => (yes[i]! &&& leaf) != 0
    let neg := (List.range no.size).filter fun j => (no[j]! &&& leaf) == 0
    return pos.sublists.all fun I =>
      ((neg.map fun j => max 0 ((I.map fun i => p.weights[i*no.size+j]!).sum)).sum ≤ (p.limit : Int))
  return p.weights.size == yes.size*no.size && works &&
    ((p.limit * (yes.size+p.rows.length-1) : Nat) : Int) < p.weights.toList.sum

def prices : List Price := [
  ⟨[0, 1, 2], #[0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], 1⟩,
  ⟨[0, 1, 3], #[3, 0, 0, 0, -3, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 2, 1, 0, -2, 0, 2, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1, -1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0], 3⟩,
  ⟨[0, 2, 7], #[0, 4, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, -2, 2, 0, 2, -2, 0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 2, 0, 2, 2, 0, -2, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 2, 0, 0, -2, 0, 2, 2, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0], 4⟩,
  ⟨[0, 3, 13], #[4, 0, 0, 2, -2, 2, -2, 0, 0, 4, 0, 0, 2, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, -2, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 0, 0, -2, 2, 2, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0], 4⟩,
  ⟨[2, 3, 6], #[0, 5, 0, 0, 2, 0, 1, 0, 4, 0, 0, 2, -2, 3, -2, 0, 0, 5, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 1, 0, 0, 3, 0, 0, 3, 0, -3, 2, 0, 0, 0, 5, 0, 0, 2, 0, 0, 0, 0, 5, 0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 1, 0, 0, 3, 0, 0, -3, 2, 2, 1, 0, 0, 0, 0, 2, 5, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0], 5⟩,
  ⟨[2, 12, 19], #[0, 6, 0, 0, 1, 0, 1, 0, 0, 6, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 6, 0, 0, 1, 0, 1, 0, 4, 0, 0, 2, -2, 4, -2, 0, 0, 0, 6, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, -4, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 0, 4, 0, 0, -4, 2, 2, 2, 0], 6⟩]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem exact_charges : prices.all checked = true := by decide +kernel
end TripleLeaf
