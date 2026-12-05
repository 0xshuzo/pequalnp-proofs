import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25346 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b c : Fin n),
    adj a c = true →
    ((¬ ∃ col : Fin n → Fin k, ∀ u v, adj u v = true → col u ≠ col v) ↔
     ((¬ ∃ col : Fin n → Fin k, ∀ u v,
          (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) = true → col u ≠ col v) ∧
      (¬ ∃ col : Fin n → Fin k, ∀ u v,
          (if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else adj u v) = true → col u ≠ col v))) := by
  intro n k adj a b c hac
  constructor
  · intro h
    refine ⟨fun ⟨col, hcol⟩ => h ⟨col, fun u v huv => hcol u v (by simp [huv])⟩,
      fun ⟨col, hcol⟩ => h ⟨col, fun u v huv => hcol u v (by simp [huv])⟩⟩
  · rintro ⟨h1, h2⟩ ⟨col, hcol⟩
    by_cases hab : col a = col b
    · apply h2
      refine ⟨col, fun u v huv => ?_⟩
      split_ifs at huv with hc
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hab]
          exact hcol _ _ hac
        · rw [← hab]
          exact fun h => hcol _ _ hac h.symm
      · exact hcol u v huv
    · apply h1
      refine ⟨col, fun u v huv => ?_⟩
      split_ifs at huv with hc
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact fun h => hab h.symm
      · exact hcol u v huv
