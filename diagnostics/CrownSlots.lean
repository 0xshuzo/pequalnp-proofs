import PEqualNP.Defs
namespace StripeCover
open Finset
def colour (x : Finset (Fin 3)) : Fin 3 :=
  if x={1} ∨ x={1,2} then 1 else if x={2} ∨ x={0,2} then 2 else 0
theorem chain : ∀ x y : Finset (Fin 3), colour x=colour y → x⊆y ∨ y⊆x := by decide +kernel
theorem crownSlots {k : Nat} (pool : Finset (Fin k)) (reads : Fin k → Fin 5 → Bool)
    (dist : ∀ a b : Fin 5, a≠b → ∃ t∈pool, reads t a=true ∧ reads t b=false) :
    4 ≤ pool.card := by
  classical
  by_contra! small
  have bound : pool.card ≤ 3 := by omega
  let idx (t : pool) : Fin 3 := Fin.castLE bound ((pool.orderIsoOfFin rfl).symm t)
  have inj : Function.Injective idx := (Fin.castLE_injective bound).comp (pool.orderIsoOfFin rfl).symm.injective
  let code (a : Fin 5) := (univ.filter (fun t : pool => reads t.val a=true)).image idx
  have cut (a b : Fin 5) (ne : a≠b) : ¬code a ⊆ code b := by
    intro sub
    obtain ⟨t,ht,yes,no⟩ := dist a b ne
    let u : pool := ⟨t,ht⟩
    have hu : idx u ∈ code a := mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,yes⟩,rfl⟩
    obtain ⟨v,hv,eq⟩ := mem_image.mp (sub hu)
    have vu := inj eq
    subst v
    have bad := (mem_filter.mp hv).2
    change reads t b=true at bad
    simp [no] at bad
  have unique : Function.Injective (fun a => colour (code a)) := by
    intro a b eq
    by_contra ne
    rcases chain _ _ eq with h|h
    · exact cut a b ne h
    · exact cut b a (Ne.symm ne) h
  have h := Fintype.card_le_of_injective _ unique
  simp at h
end StripeCover
