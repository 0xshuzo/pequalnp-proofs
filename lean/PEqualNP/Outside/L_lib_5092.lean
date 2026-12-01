import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5092

private def relation : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

private def point (n : Nat) (i : Fin 7) : Bool := n.testBit i.val

private def coefficient (p : Fin 7 → Bool) : ZMod 4 :=
  if p = point 3 then 3 else if p = point 1 ∨ p = point 2 then 1 else 0

private theorem enterFilter {α : Type} {P : α → Prop} {d : DecidablePred P}
    {s : Finset α} {x : α} (h : x ∈ s ∧ P x) :
    x ∈ @Finset.filter α P d s := by
  letI : DecidablePred P := d
  exact Finset.mem_filter.mpr h

end PEqualNP.Outside.L_lib_5092

open PEqualNP.Outside.L_lib_5092 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_5092 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  have missing : point 0 ∉ relation := by decide +kernel
  apply missing
  change relation = _ at h
  rw [h]
  apply @enterFilter _ _ (fun _ => Classical.propDecidable _) _ _
  refine ⟨Finset.mem_univ _, coefficient, ?_, ?_⟩
  · change (∑ p ∈ relation, coefficient p) = 1
    decide +kernel
  · change ∀ i : Fin 7,
      (∑ p ∈ relation, coefficient p * (if p i then 1 else 0 : ZMod 4)) =
        (if point 0 i then 1 else 0 : ZMod 4)
    decide +kernel
