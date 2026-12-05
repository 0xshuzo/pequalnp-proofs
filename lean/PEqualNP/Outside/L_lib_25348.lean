import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25348 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    (∀ u v, adj u v = adj v u) → adj a b = false → (∀ v, adj b v = true → adj a v = true) →
    let q : Fin n → Fin n := fun x => if x = b then a else x
    let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
    ((∃ c' : Fin n → Fin k, ∀ x y, adjQ x y → c' x ≠ c' y) ↔
     (∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v)) := by
  intro n k adj a b hs hab hN
  dsimp only
  constructor
  · rintro ⟨c', hc'⟩
    exact ⟨fun u => c' (if u = b then a else u), fun u v huv => hc' _ _ ⟨u, v, rfl, rfl, huv⟩⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro x y ⟨u, v, rfl, rfl, huv⟩
    by_cases hu : u = b <;> by_cases hv : v = b
    · rw [hu, hv] at huv
      have h2 := hN b huv
      rw [hab] at h2
      exact absurd h2 (by decide)
    · rw [if_pos hu, if_neg hv]
      rw [hu] at huv
      exact hc a v (hN v huv)
    · rw [if_neg hu, if_pos hv]
      rw [hv, hs] at huv
      have h2 := hN u huv
      rw [hs] at h2
      exact hc u a h2
    · rw [if_neg hu, if_neg hv]
      exact hc u v huv
