import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24496 : (
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = d) →
    ∀ u v : Fin n, adj u v = false ↔
      ∃ S : Finset (Fin n), S.card = d ∧ v ∉ S ∧ ∀ z ∈ S, adj u z = true
  ) := by
  intro n d adj h u v
  constructor
  · intro hv
    refine ⟨Finset.univ.filter (fun v => adj u v = true), h u, ?_, ?_⟩
    · simp [hv]
    · intro z hz
      simpa using hz
  · rintro ⟨S, hS, hvS, hz⟩
    have hsub : S ⊆ Finset.univ.filter (fun v => adj u v = true) := fun z hz' => by
      simp [hz z hz']
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hS, h u])
    by_contra hne
    have h1 : adj u v = true := by simpa using hne
    have h2 : v ∈ Finset.univ.filter (fun v => adj u v = true) := by simp [h1]
    rw [← heq] at h2
    exact hvS h2
