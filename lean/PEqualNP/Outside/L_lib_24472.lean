import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24472 : (
  ∀ (v : ℕ) (S S' : Finset (Fin v)), S.card = S'.card →
    ∃ π : Equiv.Perm (Fin v), S.map π.toEmbedding = S'
  ) := by
  classical
  intro v S S' h
  let e : {x // x ∈ S} ≃ {x // x ∈ S'} := Finset.equivOfCardEq h
  have hmem : ∀ x (hx : x ∈ S), (e.extendSubtype x) = (e ⟨x, hx⟩ : Fin v) :=
    fun x hx => Equiv.extendSubtype_apply_of_mem e x hx
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    show e.extendSubtype x ∈ S'
    rw [hmem x hx]
    exact (e ⟨x, hx⟩).2
  · simp [h]
