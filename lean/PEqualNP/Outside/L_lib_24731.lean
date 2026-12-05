import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24731 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b c : Fin n),
    adj a c = true →
    (¬ ∃ col : Fin n → Fin 3, ∀ u v, (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) u v = true → col u ≠ col v) →
    ((∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) ↔
     (∃ col : Fin n → Fin 3, ∀ u v, (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else adj u v) u v = true → col u ≠ col v))
  ) := by
  intro n adj a b c hac hno
  constructor
  · rintro ⟨col, hcol⟩
    have hab : col a = col b := by
      by_contra hne
      apply hno
      refine ⟨col, fun u v huv => ?_⟩
      simp only at huv
      split_ifs at huv with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact Ne.symm hne
      · exact hcol u v huv
    refine ⟨col, fun u v huv => ?_⟩
    simp only at huv
    split_ifs at huv with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hab]; exact hcol _ _ hac
      · rw [← hab]; exact Ne.symm (hcol _ _ hac)
    · exact hcol u v huv
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun u v huv => hcol u v ?_⟩
    simp only
    split_ifs
    · rfl
    · exact huv

