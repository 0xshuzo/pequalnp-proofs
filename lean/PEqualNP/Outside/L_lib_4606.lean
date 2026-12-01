import PEqualNP.Defs
open scoped BigOperators

namespace PEqualNP.Outside.L_lib_4606

def bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
def InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
noncomputable def hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
def rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 20, 22, 24, 26, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))

def row (m : Nat) (i : Fin 5) : Bool := m.testBit i.val

def coeff (p : Fin 5 → Bool) : ZMod 4 :=
  if p = row 17 then 1 else if p = row 16 then 3 else if p = row 0 then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma in_hull : row 1 ∈ hull 4 rel := by
  letI : DecidablePred (fun x => InHull 4 rel x) :=
    fun x => Classical.propDecidable (InHull 4 rel x)
  unfold hull
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, coeff, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
lemma excluded : row 1 ∉ rel := by decide +kernel

end PEqualNP.Outside.L_lib_4606

open PEqualNP.Outside.L_lib_4606 in
theorem PEqualNP.Outside.L_lib_4606 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 20, 22, 24, 26, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  change rel = hull 4 rel at h
  have hx := in_hull
  rw [← h] at hx
  exact excluded hx
