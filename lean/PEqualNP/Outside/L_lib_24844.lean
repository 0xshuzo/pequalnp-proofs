import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24844 : (
  ∀ (p L : ℕ) (W : ℕ → Bool) (F : ℕ → ℕ → Bool), 1 ≤ p →
    (∀ k : ℕ, W k = true ↔ 2 ≤ k ∧ p ∣ (k - 1)) →
    (∀ j : ℕ, 1 ≤ j → j ≤ L → F j 0 = false) →
    (∀ k : ℕ, 1 ≤ L → F 1 (k + 1) = (F 1 k || W (k + 1))) →
    (∀ j k : ℕ, 2 ≤ j → j ≤ L → F j (k + 1) = (F j k || (W (k + 1) && F (j - 1) k))) →
    ∀ j k : ℕ, 1 ≤ j → j ≤ L → (F j k = true ↔ j * p < k)
  ) := by
  intro p L W F hp hW hF0 hF1 hFs
  have arith : ∀ j k : ℕ, ((j + 1) * p < k ∨ (2 ≤ k + 1 ∧ p ∣ k ∧ j * p < k)) ↔ (j + 1) * p < k + 1 := by
    intro j k
    constructor
    · rintro (h | ⟨_, ⟨m, rfl⟩, h⟩)
      · omega
      · have h1 : j < m := Nat.lt_of_mul_lt_mul_left (a := p) (by rw [Nat.mul_comm j p] at h; exact h)
        have h2 : (j + 1) * p ≤ m * p := Nat.mul_le_mul_right p h1
        rw [Nat.mul_comm m p] at h2
        omega
    · intro h
      by_cases h' : (j + 1) * p < k
      · exact Or.inl h'
      · right
        have hk : k = (j + 1) * p := by omega
        refine ⟨?_, ⟨j + 1, by rw [hk, Nat.mul_comm]⟩, ?_⟩
        · nlinarith
        · rw [hk]; nlinarith
  have main : ∀ k j : ℕ, 1 ≤ j → j ≤ L → (F j k = true ↔ j * p < k) := by
    intro k
    induction k with
    | zero => intro j h1 h2; simp [hF0 j h1 h2]
    | succ k ih =>
      intro j h1 h2
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rcases j' with _ | j''
      · rw [show (0 + 1 : ℕ) = 1 from rfl, hF1 k (by omega), Bool.or_eq_true, ih 1 le_rfl h2, hW (k + 1)]
        have := arith 0 k
        simp only [zero_mul, zero_add, Nat.add_sub_cancel] at this ⊢
        rw [← this]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, by omega⟩
        · rintro (h | ⟨h1, h2, _⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2⟩
      · rw [hFs (j'' + 1 + 1) k (by omega) h2, Bool.or_eq_true, Bool.and_eq_true, ih (j'' + 1 + 1) h1 h2,
          Nat.add_sub_cancel, ih (j'' + 1) (by omega) (by omega), hW (k + 1), Nat.add_sub_cancel]
        rw [← arith (j'' + 1) k]
        constructor
        · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, h3⟩
        · rintro (h | ⟨h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
  intro j k h1 h2
  exact main k j h1 h2
