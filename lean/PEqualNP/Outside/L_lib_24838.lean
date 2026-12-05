import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24838_aux

theorem digs_iff (n : ℕ) (hn : 1 ≤ n) : ∀ r K : ℕ,
    (∀ a, a < r → (K / n ^ a) % n = n - 1) ↔ n ^ r ∣ K + 1 := by
  intro r
  induction r with
  | zero => intro K; simp
  | succ r ih =>
    intro K
    have e1 : (∀ a, a < r + 1 → (K / n ^ a) % n = n - 1) ↔
        K % n = n - 1 ∧ ∀ a, a < r → (K / n / n ^ a) % n = n - 1 := by
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun a ha => ?_⟩
        have := h (a + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
      · rintro ⟨h0, h⟩ a ha
        rcases a with _ | a
        · simpa using h0
        · rw [pow_succ', ← Nat.div_div_eq_div_mul]
          exact h a (by omega)
    rw [e1, ih (K / n)]
    have hK : K + 1 = n * (K / n) + (K % n + 1) := by
      have := Nat.div_add_mod K n
      omega
    have hn1 : n - 1 + 1 = n := by omega
    constructor
    · rintro ⟨h0, d, hd⟩
      refine ⟨d, ?_⟩
      rw [hK, h0, pow_succ', mul_assoc, ← hd, hn1]
      ring
    · intro hdiv
      have hmod : K % n = n - 1 := by
        have h1 : n ∣ K + 1 := Dvd.dvd.trans (dvd_pow_self n (by omega)) hdiv
        have h2 := Nat.mod_lt K (by omega : n > 0)
        rw [hK] at h1
        have h3 : n ∣ K % n + 1 := (Nat.dvd_add_right (dvd_mul_right n _)).mp h1
        have h4 := Nat.le_of_dvd (by omega) h3
        omega
      refine ⟨hmod, ?_⟩
      have e2 : K + 1 = n * (K / n + 1) := by
        rw [hK, hmod, hn1]
        ring
      rw [e2, pow_succ'] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) hdiv

theorem main :
  ∀ n r k : ℕ, 1 ≤ n → 1 ≤ k →
    ((∀ a : ℕ, a < r → ((k - 1) / n ^ a) % n = n - 1) ↔ n ^ r ∣ k) := by
  intro n r k hn hk
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact digs_iff n hn r K

end PEqualNP.Outside.L_lib_24838_aux

theorem PEqualNP.Outside.L_lib_24838 :
  ∀ n r k : ℕ, 1 ≤ n → 1 ≤ k →
    ((∀ a : ℕ, a < r → ((k - 1) / n ^ a) % n = n - 1) ↔ n ^ r ∣ k) := by
  exact PEqualNP.Outside.L_lib_24838_aux.main
