import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25030

  lemma tri : ∀ a b c x : Fin 3, a ≠ x → b ≠ x → c ≠ x → a ≠ b → b ≠ c → a = c := by decide

end PEqualNP.Outside.L_lib_25030

theorem PEqualNP.Outside.L_lib_25030 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (h : Fin n) (k : ℕ) (f : ℕ → Fin n),
    (∀ u v, adj u v = true → c u ≠ c v) →
    (∀ i, i ≤ k → adj h (f i) = true) → (∀ i, i < k → adj (f i) (f (i + 1)) = true) →
    ∀ i, i ≤ k → c (f i) = c (f (i % 2))
  ) := by
  intro n adj c h k f hc hh hf i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h2 : i < 2
    · rw [Nat.mod_eq_of_lt h2]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have e1 := ih j (by omega) (by omega)
      have e2 : c (f (j + 2)) = c (f j) := by
        symm
        refine PEqualNP.Outside.L_lib_25030.tri (c (f j)) (c (f (j+1))) (c (f (j+2))) (c h) ?_ ?_ ?_ ?_ ?_
        · exact fun e => hc _ _ (hh j (by omega)) e.symm
        · exact fun e => hc _ _ (hh (j+1) (by omega)) e.symm
        · exact fun e => hc _ _ (hh (j+2) (by omega)) e.symm
        · exact hc _ _ (hf j (by omega))
        · exact hc _ _ (hf (j+1) (by omega))
      rw [e2, e1]
      congr 2
      omega
