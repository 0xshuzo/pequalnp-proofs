import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5266

private def relation : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 24, 25, 38, 39, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))

private def part (i j : Fin 6) (flag : Bool) : Finset (Fin 6 → Bool) :=
  relation.filter (fun p => (p i == p j) == flag)

private def point (n : Nat) (i : Fin 6) : Bool := n.testBit i.val

private def bit (v : Bool) : ZMod 4 := if v then 1 else 0

private structure Counter where
  flag : Bool
  x : Nat
  a : Nat
  b : Nat
  c : Nat

private def counter (i j : Fin 6) : Counter :=
  match i.val, j.val with
  | 0, 1 => ⟨false, 13, 5, 9, 1⟩
  | 0, 2 => ⟨false, 3, 1, 6, 4⟩
  | 0, 3 => ⟨false, 3, 1, 10, 8⟩
  | 0, 4 => ⟨false, 13, 5, 9, 1⟩
  | 0, 5 => ⟨false, 13, 5, 9, 1⟩
  | 1, 2 => ⟨false, 3, 2, 5, 4⟩
  | 1, 3 => ⟨false, 3, 2, 9, 8⟩
  | 1, 4 => ⟨false, 14, 6, 10, 2⟩
  | 1, 5 => ⟨false, 14, 6, 10, 2⟩
  | 2, 3 => ⟨false, 7, 5, 6, 4⟩
  | 2, 4 => ⟨false, 7, 5, 6, 4⟩
  | 2, 5 => ⟨false, 7, 5, 6, 4⟩
  | 3, 4 => ⟨false, 11, 9, 10, 8⟩
  | 3, 5 => ⟨false, 11, 9, 10, 8⟩
  | 4, 5 => ⟨true, 3, 1, 2, 0⟩
  | _, _ => ⟨false, 0, 0, 0, 0⟩

private def weight (e : Counter) (p : Fin 6 → Bool) : ZMod 4 :=
  if p = point e.c then 3 else if p = point e.a ∨ p = point e.b then 1 else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem allBad : ∀ i j : Fin 6, i < j →
    let e := counter i j
    let S := part i j e.flag
    point e.x ∉ S ∧ (∑ p ∈ S, weight e p) = (1 : ZMod 4) ∧
      ∀ k : Fin 6, (∑ p ∈ S, weight e p * bit (p k)) = bit (point e.x k) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5266

open PEqualNP.Outside.L_lib_5266 in
theorem PEqualNP.Outside.L_lib_5266 : ¬ (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 24, 25, 38, 39, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  rintro ⟨i, j, hij, h⟩
  let e := counter i j
  have bad := allBad i j hij
  apply bad.1
  apply (h e.flag (point e.x)).2
  exact ⟨weight e, bad.2⟩
