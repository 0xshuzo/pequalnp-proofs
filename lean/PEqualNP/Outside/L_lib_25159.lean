import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25159_aux

theorem three_colours : ∀ w a b d : Fin 3, a ≠ w → b ≠ w → d ≠ w → a ≠ b → b ≠ d → a = d := by
  intro w a b d
  fin_cases w <;> fin_cases a <;> fin_cases b <;> fin_cases d <;> simp

end PEqualNP.Outside.L_lib_25159_aux

theorem PEqualNP.Outside.L_lib_25159 : (
  ∀ (j : ℕ) (c s : Fin (2 * j + 3) → Fin 3) (w : Fin 3),
    (∀ u v : Fin (2 * j + 3), (u.val + 1) % (2 * j + 3) = v.val → c u ≠ c v) →
    (∀ u v : Fin (2 * j + 3), u.val ≠ 0 → ((u.val + 1) % (2 * j + 3) = v.val ∨ (v.val + 1) % (2 * j + 3) = u.val) → s u ≠ c v) →
    (∀ u : Fin (2 * j + 3), u.val ≠ 0 → s u ≠ w) →
    ∀ z : Fin (2 * j + 3), z.val = 0 → c z = w
  ) := by
  intro j c s w hc hs hw z hz
  by_contra hne

  let c' : Fin (2 * j + 3) → Fin 3 := fun u => if c u = w then s u else c u
  have hnz : ∀ u : Fin (2 * j + 3), c u = w → u.val ≠ 0 := by
    intro u hu h0
    apply hne
    rw [show z = u from Fin.ext (by rw [hz, h0])]
    exact hu
  have hc'w : ∀ u, c' u ≠ w := by
    intro u
    by_cases h : c u = w
    · simp only [c', h, ite_true]; exact hw u (hnz u h)
    · simp only [c', h, ite_false]; exact h
  have hadj : ∀ u v : Fin (2 * j + 3), (u.val + 1) % (2 * j + 3) = v.val → c' u ≠ c' v := by
    intro u v huv
    have h1 := hc u v huv
    by_cases hu : c u = w <;> by_cases hv : c v = w
    · exact absurd (hu.trans hv.symm) h1
    · simp only [c', hu, hv, ite_true, ite_false]
      exact hs u v (hnz u hu) (Or.inl huv)
    · simp only [c', hu, hv, ite_true, ite_false]
      exact fun h => hs v u (hnz v hv) (Or.inr huv) h.symm
    · simp only [c', hu, hv, ite_false]; exact h1
  have key := PEqualNP.Outside.L_lib_25159_aux.three_colours
  have even : ∀ i : ℕ, ∀ hi : 2 * i ≤ 2 * j + 2,
      c' ⟨2 * i, by omega⟩ = c' ⟨0, by omega⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have e1 := hadj ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩
        (by simp only; exact Nat.mod_eq_of_lt (by omega))
      have e2 := hadj ⟨2 * i + 1, by omega⟩ ⟨2 * i + 2, by omega⟩
        (by simp only; exact Nat.mod_eq_of_lt (by omega))
      have h3 := key w _ _ _ (hc'w _) (hc'w _) (hc'w _) e1 e2
      have hfin : (⟨2 * (i + 1), by omega⟩ : Fin (2 * j + 3)) = ⟨2 * i + 2, by omega⟩ :=
        Fin.ext (by simp only; ring)
      rw [hfin, ← h3]
      exact ih (by omega)
  have hlast := even (j + 1) (by omega)
  have hwrap := hadj ⟨2 * (j + 1), by omega⟩ ⟨0, by omega⟩
    (by simp only; rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, Nat.mod_self])
  exact hwrap hlast
