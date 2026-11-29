import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17683
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev V := Fin 26
abbrev I := Fin 13
abbrev Cell := I × I
def pair (r : Cell) : V → Bool := Fin.append (fun p => decide (p ∈ ({r.1} : Finset I))) (fun l => decide (l ∈ ({r.2} : Finset I)))
def hook (v : V) (r : Cell) : Cell :=
  if v.val < 13 then (Fin.ofNat 13 v.val,r.2) else (r.1,Fin.ofNat 13 (v.val-13))
def off (v : V) : Finset Cell := Finset.univ.filter fun r =>
  r.1 ∉ singerLines3 r.2 ∧ (hook v r).1 ∈ singerLines3 (hook v r).2
def eraseBit (v : V) (x : V → Bool) : V → Bool := fun i => if i=v then false else x i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thirtySix (v : V) : (off v).card = 36 := by
  fin_cases v <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem erased_order (v : V) : ∀ r : Cell, ∀ i : V,
    eraseBit v (pair (hook v r)) i ≤ pair r i := by
  fin_cases v <;> decide +kernel
end PEqualNP.Outside.L_meta_17683
