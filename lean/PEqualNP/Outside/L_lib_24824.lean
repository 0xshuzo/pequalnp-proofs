import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24824_aux

theorem main :
  ∀ n c x : ℕ, c < n → x < n →
    ((x = 0 ∨ ((x ≤ c ∨ ∀ u : ℕ, u < x → u ≤ c) ∧ ∃ u : ℕ, u < n ∧ ¬ u ≤ c)) ↔ x ≤ (c + 1) % n) := by
  intro n c x hc hx
  have hm : (c + 1) % n = if c + 1 < n then c + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show c + 1 = n by omega, Nat.mod_self]
  rw [hm]
  split_ifs with h
  · constructor
    · rintro (h0 | ⟨h1 | h2, _⟩)
      · omega
      · omega
      · rcases Nat.eq_zero_or_pos x with h0 | hx0
        · omega
        · have := h2 (x - 1) (by omega)
          omega
    · intro hx'
      by_cases hx0 : x = 0
      · left; exact hx0
      · right
        exact ⟨Or.inr (fun u hu => by omega), c + 1, h, by omega⟩
  · constructor
    · rintro (h0 | ⟨_, u, hu, hnot⟩)
      · omega
      · omega
    · intro hx'
      left
      omega

end PEqualNP.Outside.L_lib_24824_aux

theorem PEqualNP.Outside.L_lib_24824 :
  ∀ n c x : ℕ, c < n → x < n →
    ((x = 0 ∨ ((x ≤ c ∨ ∀ u : ℕ, u < x → u ≤ c) ∧ ∃ u : ℕ, u < n ∧ ¬ u ≤ c)) ↔ x ≤ (c + 1) % n) := by
  exact PEqualNP.Outside.L_lib_24824_aux.main
