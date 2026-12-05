import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25343 :
  ∀ (n1 n2 m k : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
    (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
    (x1 y1 : Fin n1) (x2 y2 : Fin n2),
    f1 x1 = f2 x2 →
    (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
    (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
    adjH (f1 y1) (f2 y2) = true →
    (¬ ∃ c : Fin n1 → Fin k, ∀ u v, adj1 u v = true → c u ≠ c v) →
    (¬ ∃ c : Fin n2 → Fin k, ∀ u v, adj2 u v = true → c u ≠ c v) →
    ¬ ∃ c : Fin m → Fin k, ∀ a b, adjH a b = true → c a ≠ c b := by
  rintro n1 n2 m k adj1 adj2 adjH f1 f2 x1 y1 x2 y2 hx h1 h2 hy hG1 hG2 ⟨c, hc⟩
  have e1 : c (f1 x1) = c (f1 y1) := by
    by_contra hne
    apply hG1
    refine ⟨fun u => c (f1 u), fun u v huv => ?_⟩
    by_cases a1 : u = x1 ∧ v = y1
    · rw [a1.1, a1.2]
      exact hne
    by_cases a2 : u = y1 ∧ v = x1
    · rw [a2.1, a2.2]
      exact fun h => hne h.symm
    exact hc _ _ (h1 u v huv a1 a2)
  have e2 : c (f2 x2) = c (f2 y2) := by
    by_contra hne
    apply hG2
    refine ⟨fun u => c (f2 u), fun u v huv => ?_⟩
    by_cases a1 : u = x2 ∧ v = y2
    · rw [a1.1, a1.2]
      exact hne
    by_cases a2 : u = y2 ∧ v = x2
    · rw [a2.1, a2.2]
      exact fun h => hne h.symm
    exact hc _ _ (h2 u v huv a1 a2)
  exact hc _ _ hy (e1.symm.trans ((congrArg c hx).trans e2))
