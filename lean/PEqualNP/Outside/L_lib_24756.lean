import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24756 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (u v : Fin n),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    u ≠ v → adj u v = false → (∀ w, adj u w = true → adj v w = true) →
    ((∃ c : Fin n → Fin k, ∀ x y, adj x y = true → c x ≠ c y) ↔
     ∃ c : Fin n → Fin k, ∀ x y, x ≠ u → y ≠ u → adj x y = true → c x ≠ c y)
  ) := by
  intro n k adj u v hs h0 huv _ hsub
  classical
  refine ⟨fun ⟨c, hc⟩ => ⟨c, fun x y _ _ h => hc x y h⟩, fun ⟨c, hc⟩ => ?_⟩
  refine ⟨Function.update c u (c v), fun x y h => ?_⟩
  by_cases hx : x = u <;> by_cases hy : y = u
  · rw [hx, hy, h0] at h
    exact absurd h (by simp)
  · rw [hx] at h ⊢
    have hv := hsub y h
    rw [Function.update_of_ne hy]
    simp only [Function.update_self]
    exact hc v y (Ne.symm huv) hy hv
  · rw [hy] at h ⊢
    rw [hs] at h
    have hv := hsub x h
    rw [Function.update_of_ne hx]
    simp only [Function.update_self]
    exact (hc v x (Ne.symm huv) hx hv).symm
  · rw [Function.update_of_ne hx, Function.update_of_ne hy]
    exact hc x y hx hy h
