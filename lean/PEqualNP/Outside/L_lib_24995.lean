import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24995_aux

open PEqualNP.UniformTemplate

theorem two_tri (v : ℕ) : 2 * (v * (v - 1) / 2) = v * (v - 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self v)

theorem pair_inj (u v u' v' : ℕ) (h : u < v) (h' : u' < v')
    (he : v * (v - 1) / 2 + u = v' * (v' - 1) / 2 + u') : u = u' ∧ v = v' := by
  have e1 := two_tri v
  have e2 := two_tri v'
  obtain ⟨a, rfl⟩ : ∃ a, v = a + 1 := ⟨v - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v' = b + 1 := ⟨v' - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e1 e2 he
  have key : (a + 1) * a + 2 * u = (b + 1) * b + 2 * u' := by omega
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    nlinarith [Nat.mul_le_mul (show a + 1 ≤ b by omega) (show a + 2 ≤ b + 1 by omega)]
  · subst hab
    omega
  · exfalso
    nlinarith [Nat.mul_le_mul (show b + 1 ≤ a by omega) (show b + 2 ≤ a + 1 by omega)]
theorem tri_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  have e1 := two_tri (n + 1)
  have e2 := two_tri n
  have e3 : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  omega

theorem tri_mono (a b : ℕ) (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [tri_succ]
    omega

theorem pidx_lt (n u v : ℕ) (huv : u < v) (hv : v < n) : pairIdx u v < n * (n - 1) / 2 := by
  simp only [pairIdx, min_eq_left huv.le, max_eq_right huv.le]
  have h1 := tri_mono (v + 1) n hv
  rw [tri_succ] at h1
  omega

theorem main :
  ∀ (n : ℕ),
    (∀ u v : ℕ, u < v → v < n → PEqualNP.UniformTemplate.pairIdx u v < n * (n - 1) / 2) ∧
    (∀ k : ℕ, k < n * (n - 1) / 2 → ∃ u v : ℕ, u < v ∧ v < n ∧ PEqualNP.UniformTemplate.pairIdx u v = k) := by
  intro n
  refine ⟨fun u v huv hv => pidx_lt n u v huv hv, ?_⟩
  induction n with
  | zero =>
    intro k hk
    simp at hk
  | succ n ih =>
    intro k hk
    rw [tri_succ] at hk
    by_cases h : k < n * (n - 1) / 2
    · obtain ⟨u, v, h1, h2, h3⟩ := ih k h
      exact ⟨u, v, h1, by omega, h3⟩
    · refine ⟨k - n * (n - 1) / 2, n, by omega, by omega, ?_⟩
      simp only [pairIdx, min_eq_left (show k - n * (n - 1) / 2 ≤ n by omega),
        max_eq_right (show k - n * (n - 1) / 2 ≤ n by omega)]
      omega

end PEqualNP.Outside.L_lib_24995_aux

theorem PEqualNP.Outside.L_lib_24995 :
  ∀ (n : ℕ),
    (∀ u v : ℕ, u < v → v < n → PEqualNP.UniformTemplate.pairIdx u v < n * (n - 1) / 2) ∧
    (∀ k : ℕ, k < n * (n - 1) / 2 → ∃ u v : ℕ, u < v ∧ v < n ∧ PEqualNP.UniformTemplate.pairIdx u v = k) := by
  exact PEqualNP.Outside.L_lib_24995_aux.main
