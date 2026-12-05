import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25017 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (v : Fin n) (S : Finset (Fin n)),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
     ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
  v ∉ S → (∀ x y, x ∈ S → y ∉ S → y ≠ v → adj x y = false) →
  (∀ x y, (x ∈ S ∨ x = v) → (y ∈ S ∨ y = v) → adj x y = false) ∨
  (∀ x y, x ∉ S → y ∉ S → adj x y = false) := by
  intro n adj v S hsym hirr hnc hcrit hvS hsep
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  push Not at h1 h2
  obtain ⟨x, y, hx, hy, hxy⟩ := h1
  obtain ⟨a, b, ha, hb, hab⟩ := h2
  simp only [ne_eq, Bool.not_eq_false] at hxy hab

  obtain ⟨c1, hc1⟩ := hcrit a b hab

  obtain ⟨c2, hc2⟩ := hcrit x y hxy
  apply hnc
  refine ⟨fun u => if u ∈ S then c1 u else c2 u + (c1 v - c2 v), ?_⟩
  intro u w huw
  have hsep' : ∀ p q, p ∈ S → q ∉ S → q ≠ v → adj q p = false := by
    intro p q hp hq hqv; rw [hsym]; exact hsep p q hp hq hqv
  by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> simp only [hu, hw, ite_true, ite_false]
  · apply hc1 u w huw
    · rintro ⟨rfl, -⟩; exact ha hu
    · rintro ⟨rfl, -⟩; exact hb hu
  · by_cases hwv : w = v
    · subst hwv
      simp only [add_sub_cancel]
      apply hc1 u w huw
      · rintro ⟨rfl, -⟩; exact ha hu
      · rintro ⟨rfl, -⟩; exact hb hu
    · rw [hsep u w hu hw hwv] at huw; exact absurd huw (by simp)
  · by_cases huv : u = v
    · subst huv
      simp only [add_sub_cancel]
      apply hc1 u w huw
      · rintro ⟨-, rfl⟩; exact hb hw
      · rintro ⟨-, rfl⟩; exact ha hw
    · rw [hsep' w u hw hu huv] at huw; exact absurd huw (by simp)
  · intro heq
    have : c2 u = c2 w := by simpa using heq
    refine hc2 u w huw ?_ ?_ this
    · rintro ⟨e1, e2⟩
      subst e1 e2
      rcases hx with hx | hx
      · exact hu hx
      · rcases hy with hy | hy
        · exact hw hy
        · rw [hx, hy, hirr] at hxy; exact absurd hxy (by simp)
    · rintro ⟨e1, e2⟩
      subst e1 e2
      rcases hy with hy | hy
      · exact hu hy
      · rcases hx with hx | hx
        · exact hw hx
        · rw [hx, hy, hirr] at hxy; exact absurd hxy (by simp)
