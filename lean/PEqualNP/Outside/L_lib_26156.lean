import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26156 : ∀ (N : List (List ℕ)) (a b : ℕ),
  (∀ y : ℕ, y ∈ N.getD 0 [] → ∃ i : ℕ, i < a ∧ y = 2 + i * b) →
  (∀ y : ℕ, y ∈ N.getD 1 [] → ∃ j : ℕ, j < b ∧ y = 2 + j) →
  (∀ i j y : ℕ, i < a → j < b → y ∈ N.getD (2 + i * b + j) [] →
     ((j + 1 < b ∧ y = 2 + i * b + (j + 1)) ∨ (i + 1 < a ∧ y = 2 + (i + 1) * b + j) ∨
      (j + 1 = b ∧ y = 0) ∨ (i + 1 = a ∧ y = 1))) →
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N a b h0 h1 h3 ⟨p, q, hp0, hq0, hstep, hdisj⟩

  have hB : ∀ C, C + 1 < b → ∀ n t r, r < a → a - r ≤ n → p t = 2 + r * b + C →
      ∃ t' r', r ≤ r' ∧ r' < a ∧ p t' = 2 + r' * b + (C + 1) := by
    intro C hC n
    induction n with
    | zero => intro t r hr hn; omega
    | succ n ih =>
      intro t r hr hn ht
      have hp := (hstep t).1
      rw [ht] at hp
      rcases h3 r C _ hr (by omega) hp with ⟨_, e⟩ | ⟨hr1, e⟩ | ⟨e1, _⟩ | ⟨_, e⟩
      · exact ⟨t + 1, r, le_refl _, hr, e⟩
      · obtain ⟨t', r', h1, h2, h3'⟩ := ih (t + 1) (r + 1) hr1 (by omega) e
        exact ⟨t', r', by omega, h2, h3'⟩
      · omega
      · exact absurd (by rw [e, hq0]) (hdisj (t + 1) 0)

  have hA : ∀ C, C < b → ∀ t r c, r < a → c ≤ C → p t = 2 + r * b + c →
      ∃ t' r', r ≤ r' ∧ r' < a ∧ p t' = 2 + r' * b + C := by
    intro C
    induction C with
    | zero =>
      intro _ t r c hr hc ht
      obtain rfl : c = 0 := by omega
      exact ⟨t, r, le_refl _, hr, ht⟩
    | succ C ih =>
      intro hC t r c hr hc ht
      by_cases hcc : c = C + 1
      · subst hcc; exact ⟨t, r, le_refl _, hr, ht⟩
      · obtain ⟨t1, r1, h1, h2, h3'⟩ := ih (by omega) t r c hr (by omega) ht
        obtain ⟨t2, r2, h4, h5, h6⟩ := hB C hC (a - r1) t1 r1 h2 (le_refl _) h3'
        exact ⟨t2, r2, by omega, h5, h6⟩

  have hinv : ∀ s, ∃ r c, r < a ∧ c < b ∧ q (s + 1) = 2 + r * b + c ∧ s + 2 ≤ q (s + 1) ∧
      ∃ t r', r < r' ∧ r' < a ∧ p t = 2 + r' * b + c := by
    intro s
    induction s with
    | zero =>
      obtain ⟨j0, hj0, ej⟩ := h1 _ (by rw [← hq0]; exact (hstep 0).2)
      obtain ⟨i0, hi0, ei⟩ := h0 _ (by rw [← hp0]; exact (hstep 0).1)
      obtain ⟨t', r', h1', h2', h3'⟩ := hA j0 hj0 1 i0 0 hi0 (Nat.zero_le _) (by rw [ei]; simp)
      refine ⟨0, j0, by omega, hj0, by rw [ej]; simp, by omega, ?_⟩
      by_cases hr0 : r' = 0
      · subst hr0
        exact absurd (by rw [h3', ej]; simp) (hdisj t' 1)
      · exact ⟨t', r', by omega, h2', h3'⟩
    | succ s ih =>
      obtain ⟨r, c, hr, hc, hqs, hge, t, r', hrr, hra, hpt⟩ := ih
      have hq := (hstep (s + 1)).2
      rw [hqs] at hq
      rcases h3 r c _ hr hc hq with ⟨hc1, e⟩ | ⟨hr1, e⟩ | ⟨_, e⟩ | ⟨e1, _⟩
      · obtain ⟨t2, r2, h4, h5, h6⟩ := hB c hc1 (a - r') t r' hra (le_refl _) hpt
        exact ⟨r, c + 1, hr, hc1, e, by omega, t2, r2, by omega, h5, h6⟩
      · have hb : (r + 1) * b = r * b + b := by ring
        by_cases hr2 : r' = r + 1
        · subst hr2
          exact absurd (by rw [hpt, e]) (hdisj t (s + 1 + 1))
        · refine ⟨r + 1, c, hr1, hc, e, ?_, t, r', by omega, hra, hpt⟩
          rw [e, hb]; omega
      · exact absurd (by rw [e, hp0]) (hdisj 0 (s + 1 + 1))
      · omega
  obtain ⟨r, c, hr, hc, hqs, hge, _⟩ := hinv (a * b)
  have : (r + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hr
  have hb : (r + 1) * b = r * b + b := by ring
  omega
