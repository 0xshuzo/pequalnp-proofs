import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25289 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card ≤
    (Finset.univ.filter fun c : Fin n → Fin (k + 1) => ∀ u v, adj u v = true → c u ≠ c v).card := by
  intro n k adj
  apply Finset.card_le_card_of_injOn (fun c => fun u => Fin.castSucc (c u))
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hc ⊢
    intro u v huv h
    exact hc u v huv (Fin.castSucc_injective _ h)
  · intro c1 _ c2 _ h
    funext u
    exact Fin.castSucc_injective _ (congrFun h u)
