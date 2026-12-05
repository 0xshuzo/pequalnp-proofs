import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24683 :
  ∀ (n r s t : ℕ), s < n ^ r → t < n ^ r →
    (∀ a : ℕ, 1 ≤ a → a ≤ r → PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n t a) → s = t := by
  intro n r
  induction r with
  | zero =>
    intro s t hs ht _
    simp at hs ht
    omega
  | succ r ih =>
    intro s t hs ht hd
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hs
      · exact h
    have hp : 0 < n ^ r := pow_pos hn r
    have hlow : ∀ x a, 1 ≤ a → a ≤ r →
        PEqualNP.UniformTemplate.dig n (x % n ^ r) a = PEqualNP.UniformTemplate.dig n x a := by
      intro x a ha1 har
      unfold PEqualNP.UniformTemplate.dig
      have hsplit : n ^ r = n ^ (a - 1) * n ^ (r - (a - 1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, Nat.mod_mul_right_div_self]
      exact Nat.mod_mod_of_dvd _ (dvd_pow_self n (by omega))
    have hm := ih (s % n ^ r) (t % n ^ r) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (by
      intro a ha1 har
      rw [hlow s a ha1 har, hlow t a ha1 har]
      exact hd a ha1 (by omega))
    have htop : s / n ^ r = t / n ^ r := by
      have h1 := hd (r + 1) (by omega) le_rfl
      unfold PEqualNP.UniformTemplate.dig at h1
      simp only [Nat.add_sub_cancel] at h1
      have hs' : s / n ^ r < n := by
        rw [Nat.div_lt_iff_lt_mul hp]
        calc s < n ^ (r + 1) := hs
          _ = n * n ^ r := by ring
      have ht' : t / n ^ r < n := by
        rw [Nat.div_lt_iff_lt_mul hp]
        calc t < n ^ (r + 1) := ht
          _ = n * n ^ r := by ring
      rw [Nat.mod_eq_of_lt hs', Nat.mod_eq_of_lt ht'] at h1
      exact h1
    rw [← Nat.mod_add_div s (n ^ r), ← Nat.mod_add_div t (n ^ r), hm, htop]
