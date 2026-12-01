import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4638

private def relation : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))

private def point (n : Nat) (i : Fin 5) : Bool := n.testBit i.val

private def coefficient (p : Fin 5 → Bool) : ZMod 2 :=
  if p = point 0 ∨ p = point 4 ∨ p = point 5 then 1 else 0

private theorem enterFilter {α : Type} {P : α → Prop} {d : DecidablePred P}
    {s : Finset α} {x : α} (h : x ∈ s ∧ P x) :
    x ∈ @Finset.filter α P d s := by
  letI : DecidablePred P := d
  exact Finset.mem_filter.mpr h

end PEqualNP.Outside.L_lib_4638

open PEqualNP.Outside.L_lib_4638 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_4638 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  have missing : point 1 ∉ relation := by decide +kernel
  apply missing
  change relation = _ at h
  rw [h]
  apply @enterFilter _ _ (fun _ => Classical.propDecidable _) _ _
  refine ⟨Finset.mem_univ _, coefficient, ?_, ?_⟩
  · change (∑ p ∈ relation, coefficient p) = 1
    decide +kernel
  · change ∀ i : Fin 5,
      (∑ p ∈ relation, coefficient p * (if p i then 1 else 0 : ZMod 2)) =
        (if point 1 i then 1 else 0 : ZMod 2)
    decide +kernel
