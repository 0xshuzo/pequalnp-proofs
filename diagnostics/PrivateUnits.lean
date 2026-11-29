import PEqualNP.Outside.L_meta_971
namespace ShoreUnits
open Finset PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {D : Dag}
theorem accountant (b : Fin n → Nat) (hb : PureBranch n D b) (x : Fin n) (B : Finset (Fin n))
    (K : Finset Nat) (bounded : K ⊆ inner n D)
    (on : ∀ w ∈ K, x ∈ supp n D w)
    (alone : ∀ w ∈ K, ∀ y ∈ B, y ∈ supp n D w → y = x) :
    surplusOn D K ≤ 1 + ((residualUnits n D b).filter
      (fun u => x ∈ supp n D u.1 ∧ ∀ y ∈ B, y ∈ supp n D u.1 → y = x)).card := by
  classical
  let P := (residualUnits n D b).filter
    (fun u => x ∈ supp n D u.1 ∧ ∀ y ∈ B, y ∈ supp n D u.1 → y = x)
  let special : Sigma (fun _ : Nat => Nat) := ⟨b x,0⟩
  have subset : unitsOn n D K ⊆ insert special P := by
    intro u hu
    obtain ⟨unit,wire⟩ := mem_filter.mp hu
    have xpos := on u.1 wire
    by_cases res : u ∈ reservedUnits n D b
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp res
      have eq : x = v := by simpa only [(hb v hv).2,Finset.mem_singleton] using xpos
      subst v
      exact mem_insert_self _ _
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨unit,⟨x,xpos⟩⟩,res⟩,
        xpos,alone u.1 wire⟩
  have price := Finset.card_le_card subset
  rw [card_unitsOn K bounded] at price
  have add := Finset.card_insert_le special P
  change surplusOn D K ≤ 1+P.card
  omega
end ShoreUnits
