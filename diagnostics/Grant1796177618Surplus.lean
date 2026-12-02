import Mathlib

namespace Grant1796177618Surplus

/-- Each selected physical position is paid if one other use of its wire is preserved. -/
theorem reusedSlots {α : Type*} [DecidableEq α] (refs : List α)
    (charged : Finset (Fin refs.length))
    (reserve : ∀ i∈charged, ∃ j∉charged, refs[j.val]=refs[i.val]) :
    charged.card ≤ refs.length-refs.toFinset.card := by
  classical
  let keep := Finset.univ \ charged
  let read (i : Fin refs.length) := refs[i.val]
  have sub : refs.toFinset ⊆ keep.image read := by
    intro w hw
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
    let ix : Fin refs.length := ⟨i,hi⟩
    have eqw : read ix=w := eq
    by_cases taken : ix∈charged
    · obtain ⟨j,hj,hv⟩ := reserve ix taken
      exact Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩,hv.trans eqw⟩
    · exact Finset.mem_image.mpr ⟨ix,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,taken⟩,eqw⟩
  have upper := (Finset.card_le_card sub).trans Finset.card_image_le
  have total : keep.card+charged.card=refs.length := by
    simpa [keep] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ charged)
  omega

/-- Port uses may share the same wire across different blocks. They still add if their
actual consuming positions differ and one copy of each selected wire is retained. -/
theorem multipleBlocks {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (refs : List α) (ports : ι → Finset α)
    (slot : (i : ι) → ↥(ports i) → Fin refs.length)
    (inj : Function.Injective (fun t : Σ i, ↥(ports i) => slot t.1 t.2))
    (keep : ∀ i p, ∃ j : Fin refs.length,
      (∀ a b, slot a b≠j) ∧ refs[j.val]=refs[(slot i p).val]) :
    (∑ i, (ports i).card) ≤ refs.length-refs.toFinset.card := by
  classical
  let f (t : Σ i, ↥(ports i)) := slot t.1 t.2
  let used := Finset.univ.image f
  have reserve : ∀ i∈used, ∃ j∉used, refs[j.val]=refs[i.val] := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,away,eq⟩ := keep t.1 t.2
    refine ⟨j,?_,eq⟩
    intro mem
    obtain ⟨s,_,he⟩ := Finset.mem_image.mp mem
    exact away s.1 s.2 he
  have count : used.card = ∑ i, (ports i).card := by
    rw [show used=Finset.univ.image f by rfl,Finset.card_image_of_injective _ inj]
    simp
  rw [←count]
  exact reusedSlots refs used reserve

end Grant1796177618Surplus
