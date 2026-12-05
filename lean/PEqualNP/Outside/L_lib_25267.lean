import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25267 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n) (c : Fin n → Fin k),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y, x ≠ y → adj a x = true → adj a y = true → adj x y = true) →
    (∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v) →
    (Finset.univ.filter fun x : Fin k => ∀ w, adj a w = true → c w ≠ x).card =
    k - (Finset.univ.filter fun y : Fin n => adj a y = true).card := by
  intro n k adj a c hsym hirr hclq hc
  have hinj : Set.InjOn c ↑(Finset.univ.filter fun y : Fin n => adj a y = true) := by
    intro w1 hw1 w2 hw2 h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw1 hw2
    by_contra hne
    have h1 : w1 ≠ a := by
      rintro rfl
      rw [hirr] at hw1
      exact absurd hw1 (by decide)
    have h2 : w2 ≠ a := by
      rintro rfl
      rw [hirr] at hw2
      exact absurd hw2 (by decide)
    exact hc w1 w2 h1 h2 (hclq w1 w2 hne hw1 hw2) h
  have hset : (Finset.univ.filter fun x : Fin k => ∀ w, adj a w = true → c w ≠ x) =
      Finset.univ \ (Finset.univ.filter fun y : Fin n => adj a y = true).image c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
      not_exists, not_and]
  rw [hset, Finset.card_univ_diff, Finset.card_image_of_injOn hinj, Fintype.card_fin]
