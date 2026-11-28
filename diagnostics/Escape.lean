import PEqualNP.Defs

namespace Escape10007
open Finset
open scoped BigOperators

variable {U G T : Type} [Fintype U] [DecidableEq U] [DecidableEq G] [DecidableEq T]

def supplied (catalog : Finset G) (sees : G → Finset T) := catalog.biUnion sees

theorem missingAtMost {m : Nat} (catalog : Finset G) (sees : G → Finset T)
    (actual : U → G) (exception : Finset U)
    (stock : ∀ u, u ∉ exception → actual u ∈ catalog)
    (point : Fin m → U) (inject : Function.Injective point) (view : Fin m → T)
    (observed : ∀ i, view i ∈ sees (actual (point i))) :
    (univ.filter fun i => view i ∉ supplied catalog sees).card ≤ exception.card := by
  classical
  let missing := univ.filter fun i => view i ∉ supplied catalog sees
  have falls (i : Fin m) (hi : i ∈ missing) : point i ∈ exception := by
    by_contra no
    have yes : view i ∈ supplied catalog sees :=
      mem_biUnion.mpr ⟨actual (point i),stock _ no,observed i⟩
    exact (mem_filter.mp hi).2 yes
  calc
    missing.card = (missing.image point).card := (card_image_of_injective missing inject).symm
    _ ≤ exception.card := card_le_card (by
      intro y hy
      obtain ⟨i,hm,rfl⟩ := mem_image.mp hy
      exact falls i hm)

theorem orbitBudget (total k bad : Nat) (charge common exceptional : ℚ)
    (bad_le : bad ≤ total)
    (floor : (total-bad)*common + bad*exceptional ≤ charge)
    (paid : charge ≤ 2*k) :
    (total:ℚ)*common - bad*(common-exceptional) ≤ 2*k := by
  have sub : ((total-bad : Nat) : ℚ) = (total:ℚ)-bad := by exact Nat.cast_sub bad_le
  rw [sub] at floor
  linarith only [floor,paid]

theorem concrete (bad : Nat) (hs : bad ≤ 10)
    (floor : ((62:ℚ)-bad)*(23/40) + bad*(5/12) ≤ 34) : False := by
  have z : (bad:ℚ) ≤ 10 := by exact_mod_cast hs
  linarith

end Escape10007
