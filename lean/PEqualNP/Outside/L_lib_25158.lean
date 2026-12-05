import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25158

  lemma step : ∀ a b s1 d s2 w c0 sk : Fin 3, (a ≠ w → a = c0) → (a = w → sk = c0) →
      (a = w → sk ≠ b) → a ≠ b → a ≠ s1 → b ≠ d → s1 ≠ d → b ≠ s2 → s1 ≠ w → s2 ≠ w → c0 ≠ w →
      ((d ≠ w → d = c0) ∧ (d = w → s2 = c0)) := by
    intro a b s1 d s2 w c0 sk
    simp only [ne_eq, Fin.ext_iff]
    have := a.isLt; have := b.isLt; have := s1.isLt; have := d.isLt; have := s2.isLt; have := w.isLt; have := c0.isLt; have := sk.isLt
    omega

end PEqualNP.Outside.L_lib_25158

theorem PEqualNP.Outside.L_lib_25158 : (
  ∀ (k : ℕ) (c s : ℕ → Fin 3) (w : Fin 3),
    (∀ i, i < 2 * k → c i ≠ c (i + 1) ∧ c i ≠ s (i + 1)) →
    (∀ i, 1 ≤ i → i < 2 * k → s i ≠ c (i + 1)) →
    (∀ i, 1 ≤ i → i ≤ 2 * k → s i ≠ w) →
    c 0 ≠ w →
    (c (2 * k) ≠ w → c (2 * k) = c 0) ∧ (c (2 * k) = w → s (2 * k) = c 0)
  ) := by
  intro k c s w
  induction k with
  | zero =>
    intro _ _ _ h0
    rw [Nat.mul_zero]
    exact ⟨fun _ => rfl, fun h => absurd h h0⟩
  | succ k ih =>
    intro h1 h2 h3 h0
    have ih' := ih (fun i hi => h1 i (by omega)) (fun i a b => h2 i a (by omega))
      (fun i a b => h3 i a (by omega)) h0
    have e : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e]
    have a1 := h1 (2 * k) (by omega)
    have a2 := h1 (2 * k + 1) (by omega)
    have a3 := h2 (2 * k + 1) (by omega) (by omega)
    have a4 := h3 (2 * k + 1) (by omega) (by omega)
    have a5 := h3 (2 * k + 2) (by omega) (by omega)
    refine PEqualNP.Outside.L_lib_25158.step (c (2*k)) (c (2*k+1)) (s (2*k+1)) (c (2*k+2)) (s (2*k+2)) w (c 0) (s (2*k)) ih'.1 ih'.2 ?_ a1.1 a1.2 a2.1 a3 a2.2 a4 a5 h0
    intro haw
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact absurd (by simpa using haw) h0
    · exact fun e => h2 (2 * k) (by omega) (by omega) e
