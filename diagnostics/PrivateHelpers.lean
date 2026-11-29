import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.PrivateHelpers
open Finset

variable {V : Type} [DecidableEq V]
def hit (s x : Finset V) : Prop := ∃ i ∈ s, i ∈ x

theorem oneTarget (s t : Finset V) (p q : V) (h : Finset V → Prop)
    (a : ∀ x, hit s x ↔ p ∈ x ∨ h x) (b : ∀ x, hit t x ↔ q ∈ x ∨ h x) :
    s.erase p ⊆ t := by
  intro i hi
  have si := (mem_erase.mp hi).2
  have hp : p ∉ ({i} : Finset V) := by
    intro e
    exact (mem_erase.mp hi).1 (mem_singleton.mp e).symm
  have on := ((a {i}).mp ⟨i,si,mem_singleton_self _⟩).resolve_left hp
  obtain ⟨j,hj,e⟩ := (b {i}).mpr (Or.inr on)
  exact (mem_singleton.mp e) ▸ hj

theorem exclusive (s t : Finset V) (p q : V) (h : Finset V → Prop)
    (a : ∀ x, hit s x ↔ p ∈ x ∨ h x) (b : ∀ x, hit t x ↔ q ∈ x ∨ h x)
    (three : 3 ≤ s.card) (linear : (s ∩ t).card ≤ 1) : False := by
  have sub : s.erase p ⊆ s ∩ t := Finset.subset_inter (erase_subset _ _) (oneTarget s t p q h a b)
  have bound := (Finset.card_le_card sub).trans linear
  by_cases hp : p ∈ s
  · rw [Finset.card_erase_of_mem hp] at bound
    omega
  · rw [Finset.erase_eq_of_notMem hp] at bound
    omega

theorem fixBit (s x : Finset V) (p : V) (h : Finset V → Prop)
    (a : ∀ z, hit s z ↔ p ∈ z ∨ h z) (h0 : p ∉ x) : hit s x ↔ h x := by
  simpa [h0] using a x
end PEqualNP.Outside.L_meta_9838.PrivateHelpers
