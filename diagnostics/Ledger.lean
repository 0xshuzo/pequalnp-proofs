import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9750_aux.Ledger

/-- Trace selected pure right ports back through one paid AND/OR site. -/
def expand (ports : Finset Nat) (gate : Nat × Nat × Nat) : Finset Nat :=
  if gate.1 ∈ ports then insert gate.2.1 (insert gate.2.2 (ports.erase gate.1)) else ports
theorem expand_cost (ports : Finset Nat) (gate : Nat × Nat × Nat) :
    (expand ports gate).card ≤ ports.card+1 := by
  by_cases mem : gate.1 ∈ ports
  · have a := Finset.card_insert_le gate.2.1 (insert gate.2.2 (ports.erase gate.1))
    have b := Finset.card_insert_le gate.2.2 (ports.erase gate.1)
    have c := Finset.card_erase_add_one mem
    simp only [expand,if_pos mem]
    omega
  · simp [expand,mem]
theorem trace_cost (gs : List (Nat × Nat × Nat)) (ports : Finset Nat) :
    (gs.foldl expand ports).card ≤ ports.card+gs.length := by
  induction gs generalizing ports with
  | nil => simp
  | cons g gs ih =>
    have prev := expand_cost ports g
    have tail := ih (expand ports g)
    simpa only [List.foldl_cons,List.length_cons] using
      (show (gs.foldl expand (expand ports g)).card ≤ ports.card+(gs.length+1) by omega)
theorem footprint {raw ports : Finset Nat} {gs : List (Nat × Nat × Nat)} {mixed : Nat}
    (used : raw ⊆ gs.foldl expand ports) (join : ports.card+1 ≤ mixed) :
    raw.card+1 ≤ gs.length+mixed := by
  have t := trace_cost gs ports
  have u := Finset.card_le_card used
  omega

/-- Abstract gate bill with independently checkable interface conditions. -/
theorem compressed_price (left right lcost rcost mixed post total : Nat)
    (floorL : 4 ≤ left) (floorR : 4 ≤ right) (compressed : left≤5 ∨ right≤5)
    (left4 : left=4 → 7≤lcost) (right4 : right=4 → 7≤rcost)
    (left5 : left=5 → 4≤lcost) (right5 : right=5 → 4≤rcost)
    (crossing : 3≤mixed)
    (leftCheap : left=5 → lcost≤5 → 5≤rcost+mixed)
    (rightCheap : right=5 → rcost≤5 → 5≤lcost+mixed)
    (connected : left+right≤post)
    (paid : lcost+rcost+mixed+1+post≤total) : 21≤total := by omega
end PEqualNP.Outside.L_meta_9750_aux.Ledger
