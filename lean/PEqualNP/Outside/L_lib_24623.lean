import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_24623 : (
  ∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
    (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
    (x1 y1 : Fin n1) (x2 y2 : Fin n2),
    f1 x1 = f2 x2 →
    (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
    (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
    adjH (f1 y1) (f2 y2) = true →
    ∀ c : Fin m → Fin 3, (∀ a b, adjH a b = true → c a ≠ c b) →
      (∀ u v, adj1 u v = true → c (f1 u) ≠ c (f1 v)) ∨ (∀ u v, adj2 u v = true → c (f2 u) ≠ c (f2 v))
  ) := by
  first
  | grind
  | aesop
  | (intros; omega)
  | (simp_all; done)
  | tauto
  | (intros; nlinarith)
  | (intros; positivity)
  | (norm_num; done)
  | decide
