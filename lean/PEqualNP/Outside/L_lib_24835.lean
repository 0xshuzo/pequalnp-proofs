import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24835 : (
  ∀ (n r : ℕ) (c : ℕ → ℕ → ℕ), 1 ≤ n →
    (∀ a : ℕ, a < r → c a 1 = 0) →
    (∀ a k : ℕ, a < r → 1 ≤ k → (∀ b : ℕ, b < a → c b k = n - 1) → c a (k + 1) = (c a k + 1) % n) →
    (∀ a k : ℕ, a < r → 1 ≤ k → (∃ b : ℕ, b < a ∧ c b k ≠ n - 1) → c a (k + 1) = c a k) →
    ∀ a k : ℕ, a < r → 1 ≤ k → c a k = ((k - 1) / n ^ a) % n
  ) := by
  intro n r c hn h1 hstep hstay

  have succDiv : ∀ q : ℕ, (q % n = n - 1 → (q + 1) / n = q / n + 1) ∧
      (q % n ≠ n - 1 → (q + 1) / n = q / n) := by
    intro q
    have hd := Nat.div_add_mod q n
    have hlt := Nat.mod_lt q (show n > 0 by omega)
    have hnpos : 0 < n := by omega
    have hd2 : q / n * n + q % n = q := by rw [mul_comm]; exact hd
    constructor
    · intro h
      have h' : q % n + 1 = n := by omega
      apply Nat.div_eq_of_lt_le
      · rw [Nat.add_mul, one_mul]; linarith
      · rw [Nat.add_mul, Nat.add_mul, one_mul]; linarith
    · intro h
      have h' : q % n + 1 < n := by omega
      apply Nat.div_eq_of_lt_le
      · generalize q / n * n = t at *; omega
      · rw [Nat.add_mul, one_mul]; generalize q / n * n = t at *; omega
  have carry : ∀ m a : ℕ,
      ((∀ b, b < a → (m / n ^ b) % n = n - 1) → (m + 1) / n ^ a = m / n ^ a + 1) ∧
      (¬ (∀ b, b < a → (m / n ^ b) % n = n - 1) → (m + 1) / n ^ a = m / n ^ a) := by
    intro m a
    induction a with
    | zero => simp
    | succ a ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      by_cases hA : ∀ b, b < a → (m / n ^ b) % n = n - 1
      · rw [ih1 hA]
        by_cases hd : (m / n ^ a) % n = n - 1
        · have hall : ∀ b, b < a + 1 → (m / n ^ b) % n = n - 1 := by
            intro b hb
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | h
            · exact hA b h
            · subst h; exact hd
          exact ⟨fun _ => (succDiv _).1 hd, fun h => absurd hall h⟩
        · refine ⟨fun h => absurd (h a (Nat.lt_succ_self a)) hd, fun _ => (succDiv _).2 hd⟩
      · rw [ih2 hA]
        refine ⟨fun h => absurd (fun b hb => h b (Nat.lt_succ_of_lt hb)) hA, fun _ => rfl⟩
  have main : ∀ m : ℕ, ∀ a, a < r → c a (m + 1) = (m / n ^ a) % n := by
    intro m
    induction m with
    | zero => intro a ha; rw [h1 a ha]; simp
    | succ m ih =>
      intro a ha
      have hiff : (∀ b, b < a → c b (m + 1) = n - 1) ↔ (∀ b, b < a → (m / n ^ b) % n = n - 1) := by
        constructor
        · intro h b hb; rw [← ih b (by omega)]; exact h b hb
        · intro h b hb; rw [ih b (by omega)]; exact h b hb
      by_cases hA : ∀ b, b < a → (m / n ^ b) % n = n - 1
      · rw [hstep a (m + 1) ha (by omega) (hiff.mpr hA), ih a ha, (carry m a).1 hA]
        exact Nat.mod_add_mod _ _ _
      · have hex : ∃ b, b < a ∧ c b (m + 1) ≠ n - 1 := by
          by_contra hne
          exact hA (hiff.mp (fun b hb => by_contra (fun hc => hne ⟨b, hb, hc⟩)))
        rw [hstay a (m + 1) ha (by omega) hex, ih a ha, (carry m a).2 hA]
  intro a k ha hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using main m a ha
