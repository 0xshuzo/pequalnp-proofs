import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25313 :
  ∀ (n1 n2 m r : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
    (adjH : Fin m → Fin m → Bool) (adjK : Fin r → Fin r → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
    (g : Fin m → Fin r) (x1 y1 : Fin n1) (x2 y2 : Fin n2),
    (∀ a b, adjH a b = true → adjK (g a) (g b) = true) →
    f1 x1 = f2 x2 →
    (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
    (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
    adjH (f1 y1) (f2 y2) = true →
    (g (f1 x1) = g (f2 x2) ∧
     (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjK (g (f1 u)) (g (f1 v)) = true) ∧
     (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjK (g (f2 u)) (g (f2 v)) = true) ∧
     adjK (g (f1 y1)) (g (f2 y2)) = true) := by
  intro n1 n2 m r adj1 adj2 adjH adjK f1 f2 g x1 y1 x2 y2 hg hx h1 h2 hy
  exact ⟨by rw [hx], fun u v huv a b => hg _ _ (h1 u v huv a b),
    fun u v huv a b => hg _ _ (h2 u v huv a b), hg _ _ hy⟩
