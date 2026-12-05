import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25349 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    let q : Fin n → Fin n := fun x => if x = b then a else x
    let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
    ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ((∃ c : Fin n → Fin k, ∀ u v,
          (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) = true → c u ≠ c v) ∨
      (∃ c' : Fin n → Fin k, ∀ x y, adjQ x y → c' x ≠ c' y))) := by
  intro n k adj a b
  dsimp only
  constructor
  · rintro ⟨c, hc⟩
    by_cases hab : c a = c b
    · right
      refine ⟨c, ?_⟩
      rintro x y ⟨u, v, rfl, rfl, huv⟩
      have key : ∀ w, c (if w = b then a else w) = c w := by
        intro w
        split_ifs with h
        · rw [h]
          exact hab
        · rfl
      rw [key, key]
      exact hc u v huv
    · left
      refine ⟨c, fun u v huv => ?_⟩
      by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact fun e => hab e.symm
      · rw [if_neg h] at huv
        exact hc u v huv
  · rintro (⟨c, hc⟩ | ⟨c', hc'⟩)
    · refine ⟨c, fun u v huv => hc u v ?_⟩
      split_ifs
      · rfl
      · exact huv
    · exact ⟨fun u => c' (if u = b then a else u), fun u v huv => hc' _ _ ⟨u, v, rfl, rfl, huv⟩⟩
