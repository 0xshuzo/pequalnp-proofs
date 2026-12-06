import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29874 : (
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 14], [6, 15], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 13], [4, 5], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 16 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
    intro v hv K hK
    by_contra h
    push_neg at h
    have h1 : (M.getD v []).toFinset ⊆ K.toFinset := by
      intro x hx
      simp only [List.mem_toFinset] at hx ⊢
      exact h x hx
    have h2 := Finset.card_le_card h1
    have h3 := (hM v hv).2.2
    have h4 := List.toFinset_card_le K
    omega
  have fin : ∀ (S T : List ℕ) (A B : List ℕ),
      (4 ∈ A ∧ 8 ∈ B ∧ (∀ v ∈ A, S.getD v 0 ∈ A) ∧ (∀ v ∈ B, T.getD v 0 ∈ B) ∧ (∀ x ∈ A, x ∉ B)) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B hc hmA hmB
    obtain ⟨h3, h5, hA, hB, hd⟩ := hc
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 4 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 8 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 4, fun i => (fun x => T.getD x 0)^[i] 8, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨hmA _ (iA i), hmB _ (iB i)⟩
    · intro i j h
      apply hd _ (iA i)
      simp only at h
      rw [h]
      exact iB j
  have a0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 1 (by simp [N])
  have a0_7 : 7 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 7 (by simp [N])
  have a1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have a1_9 : 9 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 9 (by simp [N])
  have a2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have a2_11 : 11 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 11 (by simp [N])
  have a3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have a3_12 : 12 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 12 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_14 : 14 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 14 (by simp [N])
  have a5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have a5_15 : 15 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 15 (by simp [N])
  have a6_0 : 0 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 0 (by simp [N])
  have a6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by simp [N])
  have a7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 1 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a8_1 : 1 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 1 (by simp [N])
  have a8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 2 (by simp [N])
  have a9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 2 (by simp [N])
  have a9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by simp [N])
  have a10_2 : 2 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 2 (by simp [N])
  have a10_3 : 3 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 3 (by simp [N])
  have a11_3 : 3 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 3 (by simp [N])
  have a11_4 : 4 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 4 (by simp [N])
  have a12_4 : 4 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 4 (by simp [N])
  have a12_13 : 13 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 13 (by simp [N])
  have a13_4 : 4 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 4 (by simp [N])
  have a13_5 : 5 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 5 (by simp [N])
  have a14_5 : 5 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 5 (by simp [N])
  have a14_6 : 6 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 6 (by simp [N])
  have a15_0 : 0 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 0 (by simp [N])
  have a15_6 : 6 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 6 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw1
  interval_cases w
  · clear hwN hne hlt
    exact fin [0, 9, 0, 4, 5, 6, 1, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 0] [1, 3, 4, 5, 6, 9, 10] [0, 2, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_6, a6_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 6 (by norm_num) [0, 1] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw2
    interval_cases w
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 0, 11, 0, 14, 0, 2, 0, 0, 0, 0, 4, 0, 0, 6] [1, 9, 0, 12, 0, 15, 0, 0, 1, 10, 3, 0, 13, 5, 0, 0] [2, 4, 6, 11, 14] [0, 1, 3, 5, 8, 9, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_14, hw2, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a5_15, a8_1, a9_10, a10_3, a12_13, a13_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 6, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 6, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 6, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 11, 0, 14, 0, 7, 2, 0, 0, 0, 4, 0, 0, 6] [1, 9, 0, 12, 0, 15, 0, 0, 1, 10, 3, 0, 13, 5, 0, 0] [2, 4, 6, 7, 11, 14] [0, 1, 3, 5, 8, 9, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_14, hw2, hw3, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a5_15, a8_1, a9_10, a10_3, a12_13, a13_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 9, 0, 10, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 7, 9, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 10, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 7, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 14, 0, 7, 11, 0, 0, 0, 4, 0, 0, 6] [1, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 0] [4, 6, 7, 11, 14] [0, 1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_14, hw2, hw3, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7, 12] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7, 13] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7, 14] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 15 (by norm_num) [0, 6] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw5
          interval_cases w
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 14, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6] [0, 9, 0, 12, 0, 15, 0, 0, 1, 10, 3, 0, 13, 5, 0, 1] [0, 2, 4, 6, 7, 11, 14] [1, 3, 5, 8, 9, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, a6_0, hw3, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a5_15, a8_1, a9_10, a10_3, a12_13, a13_5, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [2, 3, 4, 5, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 15, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [2, 3, 4, 5, 7, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 0, 0, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 8] [0, 1, 4, 6, 9, 10, 14] [2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 9] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 9, 10, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a9_10, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 10, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 11, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 12] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 12, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a12_4, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 13] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 13, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a13_4, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 14, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 1] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 4, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 2, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, hw3, a8_2, a12_13, a13_5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 13, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw3, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 2] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 3] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 5, 0, 0, 0, 0, 0] [0, 0, 3, 12, 0, 0, 8, 0, 2, 0, 0, 0, 13, 6] [0, 1, 4, 5, 9, 10, 15] [2, 3, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 13, 7] [0, 1, 4, 5, 6, 9, 10] [2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw3, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 8] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 9] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 10] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 13, 11] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 12] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 5, 0, 0, 0, 0, 0] [0, 0, 3, 12, 0, 0, 8, 0, 2, 0, 0, 0, 13, 14, 6] [0, 1, 4, 5, 9, 10, 15] [2, 3, 6, 8, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, a12_13, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 13, 15, 0, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw3, a8_2, a12_13, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 15, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 6] [0, 2, 3, 4, 5, 7, 15] [1, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_15, hw3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw5
          interval_cases w
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [2, 0, 3, 4, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a2_3, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [3, 0, 0, 4, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [4, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [5, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [6, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 1, 0, 10, 7, 0, 0, 0, 6] [8, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 7, 9, 10, 14] [0, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a7_1, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [9, 0, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 9, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [10, 0, 0, 4, 5, 6, 0, 0, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [11, 0, 0, 4, 5, 6, 0, 0, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 3, 4, 5, 6, 11] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [12, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 12] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [13, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 13] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [14, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 14] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [15, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 9] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 11, 1] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 2, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, hw3, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 1, 0, 0, 0, 0, 1, 10, 3] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 5, 0, 15, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, hw3, a8_2, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 12, 0, 4, 0, 0, 0] [0, 0, 3, 6, 0, 0, 8, 0, 2] [0, 1, 4, 5, 9, 10, 12, 15] [2, 3, 6, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, hw2, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 2, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, hw3, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 9, 0, 0, 0, 0, 1, 10, 3] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 10, 0, 0, 0, 0, 1, 10, 3] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 13, 0, 15, 0, 2, 2, 0, 0, 0, 0, 5, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, hw3, a8_2, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 12, 0, 4, 0, 0, 0] [0, 0, 3, 14, 0, 0, 8, 0, 2, 0, 0, 0, 0, 0, 6] [0, 1, 4, 5, 9, 10, 12, 15] [2, 3, 6, 8, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, hw2, a8_2, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 15, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, hw3, a8_2, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 12 (by norm_num) [4, 13] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw3, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 13, 0, 0, 4, 6] [7, 0, 3, 12, 0, 15, 0, 2, 2, 0, 0, 0, 5, 0, 0, 0] [1, 4, 6, 9, 10, 13, 14] [0, 2, 3, 5, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a13_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, hw3, a8_2, hw5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 13, 0, 0, 4, 0, 0] [0, 0, 3, 12, 0, 0, 8, 0, 2, 0, 0, 0, 6] [0, 1, 4, 5, 9, 10, 13, 15] [2, 3, 6, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 7] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw3, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 8] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 9] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 10] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 11] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 13, 0, 0, 4, 0, 0] [0, 0, 3, 12, 0, 0, 8, 0, 2, 0, 0, 0, 14, 0, 6] [0, 1, 4, 5, 9, 10, 13, 15] [2, 3, 6, 8, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 15, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw3, a8_2, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 15, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 14, 0, 0, 0, 6] [0, 2, 3, 4, 5, 7, 15] [1, 6, 8, 9, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_15, hw3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, a14_6, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 5 (by norm_num) [6, 15] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [7, 0, 3, 4, 5, 0, 0, 2] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 15, 0, 0, 0, 0, 6] [0, 2, 3, 4, 5, 7] [1, 6, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, hw5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, a15_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 14, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6] [0, 9, 0, 12, 0, 1, 0, 0, 1, 10, 3, 0, 13, 5] [0, 2, 4, 6, 7, 11, 14] [1, 3, 5, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, a6_0, hw3, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, hw5, a8_1, a9_10, a10_3, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 7, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5, 7] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 8, 0, 0, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw5, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 9, 0, 0, 0, 10, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 9, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 10, 0, 0, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 11, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 12, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 12] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 13] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 14] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 9, 0, 10, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 7, 9, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 10, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 7, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 15 (by norm_num) [0, 6] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw5
          interval_cases w
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 14, 0, 0, 11, 0, 0, 0, 4, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 1] [0, 4, 6, 7, 11, 14] [1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw3, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [2, 3, 4, 5, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 11, 0, 0, 0, 3, 0, 0, 0, 7] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 7, 11, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw3, a11_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 0, 0, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 8] [0, 1, 4, 6, 9, 10, 14] [2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 9] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 9, 10, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a9_10, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 10, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 11, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 12] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 12, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a12_4, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 13] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 13, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a13_4, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 14, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 1] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 4, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 1] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 2] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 3] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 5, 0, 0, 0, 0, 0] [0, 0, 3, 12, 0, 0, 8, 0, 2, 0, 0, 0, 13, 6] [0, 1, 4, 5, 9, 10, 15] [2, 3, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 7] [0, 1, 4, 5, 6, 9, 10] [2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 8] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 2, 0, 0, 13, 9] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a9_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 2, 0, 13, 10] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a10_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 13, 11] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 12] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 5, 0, 0, 0, 0, 0] [0, 0, 3, 12, 0, 0, 8, 0, 2, 0, 0, 0, 13, 14, 6] [0, 1, 4, 5, 9, 10, 15] [2, 3, 6, 8, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, a12_13, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 15, 0, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, a12_13, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 15, 0, 11, 0, 0, 0, 3, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 6] [0, 3, 4, 5, 7, 11, 15] [1, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw3, a11_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw5
          interval_cases w
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [2, 0, 3, 4, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a2_3, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [3, 0, 0, 4, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [4, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [5, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [6, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 1, 0, 10, 7, 0, 0, 0, 6] [8, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 7, 9, 10, 14] [0, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a7_1, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [9, 0, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 9, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [10, 0, 0, 4, 5, 6, 0, 0, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 6, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [11, 0, 0, 4, 5, 6, 0, 0, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 3, 4, 5, 6, 11] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [12, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 12] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [13, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 13] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [14, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 14] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [15, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 9] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 11, 1, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 8, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 1, 0, 0, 0, 0, 1] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 5, 0, 15, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, a7_8, a8_2, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 12, 0, 4, 0, 0, 0] [0, 0, 3, 6, 0, 0, 8, 0, 2] [0, 1, 4, 5, 9, 10, 12, 15] [2, 3, 6, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, hw2, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 8, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 9, 0, 0, 0, 0, 1, 2] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, a9_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 10, 0, 0, 0, 0, 1, 0, 2] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, a10_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 13, 0, 15, 0, 8, 2, 0, 0, 0, 0, 5, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, a7_8, a8_2, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 12, 0, 4, 0, 0, 0] [0, 0, 3, 14, 0, 0, 8, 0, 2, 0, 0, 0, 0, 0, 6] [0, 1, 4, 5, 9, 10, 12, 15] [2, 3, 6, 8, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, hw2, a8_2, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 15, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 12 (by norm_num) [4, 13] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 1] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 13, 0, 0, 4, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 5, 0, 0, 0] [1, 4, 6, 9, 10, 13, 14] [0, 2, 3, 5, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a13_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, hw5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 13, 0, 0, 4, 0, 0] [0, 0, 3, 12, 0, 0, 8, 0, 2, 0, 0, 0, 6] [0, 1, 4, 5, 9, 10, 13, 15] [2, 3, 6, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 7] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 8] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 2, 0, 0, 9] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a9_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 2, 0, 10] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a10_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 11] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 15, 0, 0, 0, 10, 13, 0, 0, 4, 0, 0] [0, 0, 3, 12, 0, 0, 8, 0, 2, 0, 0, 0, 14, 0, 6] [0, 1, 4, 5, 9, 10, 13, 15] [2, 3, 6, 8, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_15, a9_10, hw4, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 15, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 15, 0, 11, 0, 0, 0, 3, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 14, 0, 0, 0, 6] [0, 3, 4, 5, 7, 11, 15] [1, 6, 8, 9, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw3, a11_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, a14_6, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 5 (by norm_num) [6, 15] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [7, 0, 0, 4, 5, 0, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 15, 0, 0, 0, 0, 6] [0, 3, 4, 5, 7, 11] [1, 6, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, hw5, hw3, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, a15_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 14, 0, 0, 11, 0, 0, 0, 4, 0, 0, 6] [0, 2, 3, 12, 0, 1, 0, 0, 1, 0, 0, 0, 13, 5] [0, 4, 6, 7, 11, 14] [1, 2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw3, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, hw5, a8_1, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 7, 0, 11, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 7, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, hw3, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 8, 0, 0, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw5, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 9, 0, 0, 0, 10, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 9, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 10, 0, 0, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 11, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 12, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 12] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 13] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 14] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
          · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7, 12] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7, 13] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7, 14] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5, 6, 7, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 6, 9, 0, 0, 10, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 6, 9, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 6, 10, 0, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [3, 4, 5, 6, 10] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 14, 0, 11, 0, 0, 0, 0, 4, 0, 0, 6] [1, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 0] [4, 6, 11, 14] [0, 1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_14, hw2, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 6, 12, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 6, 12] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 6, 13, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 6, 13] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw2, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 6, 14, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 6, 14] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw2, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 1] [4, 5, 6, 15] [1, 2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw2, a15_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, by simp⟩)
  · clear hwN hne hlt
    exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 2] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, by simp⟩)
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    exact fin [0, 9, 0, 4, 14, 0, 1, 0, 0, 10, 3, 0, 0, 0, 6] [7, 0, 11, 0, 0, 15, 0, 8, 2, 0, 0, 5, 0, 0, 0, 0] [1, 3, 4, 6, 9, 10, 14] [0, 2, 5, 7, 8, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_14, a6_1, a9_10, a10_3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_15, a7_8, a8_2, hw1, a15_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 7, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 14 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 14 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 14, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0] [0, 9, 0, 12, 0, 6, 1, 0, 1, 10, 3, 0, 13, 5] [0, 2, 4, 7, 11, 14] [1, 3, 5, 6, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, hw2, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a5_6, a6_1, a8_1, a9_10, a10_3, a12_13, a13_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 14, 0, 0, 0, 0, 10, 3, 0, 0, 0, 1] [7, 0, 11, 0, 0, 0, 0, 2, 2, 0, 0, 6] [1, 3, 4, 9, 10, 14] [0, 2, 6, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_14, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, hw2, a8_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 11, 0, 14, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2] [1, 9, 0, 12, 0, 6, 0, 0, 1, 10, 3, 0, 13, 5] [2, 4, 11, 14] [0, 1, 3, 5, 6, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_14, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a5_6, a6_0, a8_1, a9_10, a10_3, a12_13, a13_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 14] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_14, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 3, 12, 0, 6, 0, 0, 1, 0, 0, 0, 13, 5] [4, 14] [0, 1, 2, 3, 5, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_14, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_6, a6_0, a8_1, a12_13, a13_5, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 11, 0, 14, 0, 0, 2, 0, 0, 0, 4, 0, 0, 7] [1, 9, 0, 12, 0, 6, 0, 0, 1, 10, 3, 0, 13, 5] [2, 4, 7, 11, 14] [0, 1, 3, 5, 6, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_14, hw2, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a5_6, a6_0, a8_1, a9_10, a10_3, a12_13, a13_5, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 15 (by norm_num) [0, 6] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw5
          interval_cases w
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 1] [7, 0, 11, 0, 0, 0, 0, 2, 2, 0, 0, 6] [1, 3, 4, 5, 9, 10, 15] [0, 2, 6, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, hw2, a8_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [2, 3, 4, 5, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 15, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [2, 3, 4, 5, 7, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw2, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 0, 0, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 8] [0, 1, 4, 6, 9, 10, 14] [2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 9] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 9, 10, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a9_10, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 10, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 11, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 12] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 12, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a12_4, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 13] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 13, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a13_4, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 14, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 1] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 4, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 2, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, hw2, a8_2, a12_13, a13_5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 13, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw2, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 2] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 3] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0] [0, 9, 0, 12, 0, 0, 1, 0, 1, 10, 3, 0, 13, 6] [0, 2, 4, 5, 7, 11, 15] [1, 3, 6, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a6_1, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 13, 7] [0, 1, 4, 5, 6, 9, 10] [2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 8] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 9] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 10] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 13, 11] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 12] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 14, 8] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 13, 15, 0, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw2, a8_2, a12_13, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 15, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 6] [0, 2, 3, 4, 5, 7, 15] [1, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_15, hw2, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw5
          interval_cases w
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [2, 0, 3, 4, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a2_3, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [3, 0, 0, 4, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 3, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [4, 0, 0, 0, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [5, 0, 0, 0, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [6, 0, 0, 0, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 1, 0, 10, 7, 0, 0, 0, 6] [8, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 7, 9, 10, 14] [0, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a7_1, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [9, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 9, 10, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [10, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 10, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_15, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [11, 0, 0, 4, 5, 6, 0, 0, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 3, 4, 5, 6, 11] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [12, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 4] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6, 12] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [13, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 4] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6, 13] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [14, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6, 14] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [15, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6, 15] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 9] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 15, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 11, 6] [0, 2, 3, 4, 5, 7, 15] [1, 6, 8, 9, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_15, hw2, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 2, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, hw2, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 1, 0, 0, 0, 0, 1, 10, 3] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 5, 0, 15, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, hw2, a8_2, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0] [0, 9, 0, 6, 0, 0, 1, 0, 1, 10, 3] [0, 2, 4, 5, 7, 11, 15] [1, 3, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a6_1, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 2, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, hw2, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 9, 0, 0, 0, 0, 1, 10, 3] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 10, 0, 0, 0, 0, 1, 10, 3] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 13, 0, 15, 0, 2, 2, 0, 0, 0, 0, 5, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, hw2, a8_2, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 14, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 8] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 15, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, hw2, a8_2, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 12 (by norm_num) [4, 13] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw2, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 13, 0, 0, 4, 6] [7, 0, 3, 12, 0, 15, 0, 2, 2, 0, 0, 0, 5, 0, 0, 0] [1, 4, 6, 9, 10, 13, 14] [0, 2, 3, 5, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a13_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, hw2, a8_2, hw5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0] [0, 9, 0, 12, 0, 0, 1, 0, 1, 10, 3, 0, 6] [0, 2, 4, 5, 7, 11, 15] [1, 3, 6, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a6_1, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 7] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw2, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 8] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 9] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 10] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 11] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 14, 0, 8] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 2, 2, 0, 0, 0, 15, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw2, a8_2, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 14, 0, 0, 0, 8] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 5 (by norm_num) [6, 15] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [7, 0, 3, 4, 5, 0, 0, 2] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 15, 0, 0, 0, 0, 6] [0, 2, 3, 4, 5, 7] [1, 6, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, hw5, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, a15_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 4, 5, 1, 0, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 2, 2, 0, 0, 6] [1, 3, 4, 5, 9, 10] [0, 2, 6, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, hw2, a8_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 7, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5, 7] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw5, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 8, 0, 0, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw5, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 9, 0, 0, 0, 10, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 9, 10] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 10, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 10] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 11, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 12, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 12] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 13] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 14] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 14, 0, 0, 0, 0, 10, 3, 0, 0, 0, 9] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 9, 10, 14] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_14, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 3, 0, 0, 0, 10] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 10, 14] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_14, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 4, 0, 0, 11] [1, 2, 3, 12, 0, 6, 0, 0, 1, 0, 0, 0, 13, 5] [4, 11, 14] [0, 1, 2, 3, 5, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_14, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_6, a6_0, a8_1, a12_13, a13_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 4, 0, 12] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 12, 14] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_14, a12_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 4, 13] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 13, 14] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_14, a13_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 14, 0, 0, 2, 0, 0, 0, 4, 0, 0, 15, 0] [0, 9, 0, 12, 0, 6, 1, 0, 1, 10, 3, 0, 13, 5] [0, 2, 4, 7, 11, 14, 15] [1, 3, 5, 6, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, hw2, a11_4, hw3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a5_6, a6_1, a8_1, a9_10, a10_3, a12_13, a13_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 4, 5, 15, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 7, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw2, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 15, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 7, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 15, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 7, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 1] [7, 0, 11, 0, 0, 0, 0, 6, 2, 0, 0, 6] [1, 3, 4, 5, 9, 10, 15] [0, 2, 6, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, hw2, a8_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 14, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 2] [0, 4, 6, 7, 14] [1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw4
        interval_cases w
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [2, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a3_4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [5, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [6, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 9, 10, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [10, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 10, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a3_4, a4_5, a5_15, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [11, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 12, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [13, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 13, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [14, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 14, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a14_5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [15, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 14, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 8] [0, 4, 6, 7, 14] [1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 9] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 9, 10, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 10, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 14, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 3, 13, 5, 0, 11] [0, 4, 6, 7, 14] [1, 2, 3, 5, 8, 11, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a11_3, a12_13, a13_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 12] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 12, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a12_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 13] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 13, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a13_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 14, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
      · exact absurd rfl hne
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 4, 5, 15, 0, 9, 0, 10, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 7, 9, 10, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw2, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 4, 5, 15, 0, 10, 0, 0, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 7, 10, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw2, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 5, 6, 1, 0, 0, 10, 3] [7, 0, 0, 0, 0, 0, 0, 8, 2] [1, 3, 4, 5, 6, 9, 10] [0, 2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_6, a6_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 2, 1, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 11] [1, 2, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw2, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a8_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 15 (by norm_num) [0, 6] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw5
          interval_cases w
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 1] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 6] [1, 3, 4, 5, 9, 10, 15] [0, 2, 6, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [2, 3, 4, 5, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 11, 0, 0, 0, 3, 0, 0, 0, 7] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 7, 11, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw2, a11_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 0, 0, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 8] [0, 1, 4, 6, 9, 10, 14] [2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 9] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 9, 10, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a9_10, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 10, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a10_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 11, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 12] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 12, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a12_4, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 13] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 13, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a13_4, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 14, 15] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 1] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw2, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 4, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 1] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 2] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 3] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 15, 0, 11, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 3, 12, 0, 0, 1, 0, 1, 0, 0, 0, 13, 6] [0, 4, 5, 7, 11, 15] [1, 2, 3, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a6_1, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 7] [0, 1, 4, 5, 6, 9, 10] [2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 8] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 2, 0, 0, 13, 9] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a9_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 2, 0, 13, 10] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a10_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 13, 11] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 12] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 15, 0, 11, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 3, 12, 0, 0, 1, 0, 1, 0, 0, 0, 13, 14, 6] [0, 4, 5, 7, 11, 15] [1, 2, 3, 6, 8, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a6_1, a8_1, a12_13, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 15, 0, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, a12_13, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 15, 0, 11, 0, 0, 0, 3, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 6] [0, 3, 4, 5, 7, 11, 15] [1, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw2, a11_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw5
          interval_cases w
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [2, 0, 3, 4, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a2_3, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [3, 0, 0, 4, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 3, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [4, 0, 0, 0, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [5, 0, 0, 0, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [6, 0, 0, 0, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 1, 0, 10, 7, 0, 0, 0, 6] [8, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 7, 9, 10, 14] [0, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a7_1, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [9, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 9, 10, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [10, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 3, 4, 5, 10, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_15, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [11, 0, 0, 4, 5, 6, 0, 0, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 3, 4, 5, 6, 11] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a3_4, a4_5, a5_6, a6_0, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [12, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 4] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6, 12] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [13, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 4] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6, 13] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [14, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6, 14] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [15, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 4, 5, 6, 15] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_5, a5_6, a6_0, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw2, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 9] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw2, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 11, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 8, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 1, 0, 0, 0, 0, 1] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 5, 0, 15, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, a7_8, a8_2, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 15, 0, 11, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 3, 6, 0, 0, 1, 0, 1] [0, 4, 5, 7, 11, 15] [1, 2, 3, 6, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a6_1, a8_1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 8, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 9, 0, 0, 0, 0, 1, 2] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, a9_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 10, 0, 0, 0, 0, 1, 0, 2] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, a10_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 13, 0, 15, 0, 8, 2, 0, 0, 0, 0, 5, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, a7_8, a8_2, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 15, 0, 11, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 3, 14, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 6] [0, 4, 5, 7, 11, 15] [1, 2, 3, 6, 8, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a6_1, a8_1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 15, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 12 (by norm_num) [4, 13] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 1] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 13, 0, 0, 4, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 5, 0, 0, 0] [1, 4, 6, 9, 10, 13, 14] [0, 2, 3, 5, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a13_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, hw5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 15, 0, 11, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 3, 12, 0, 0, 1, 0, 1, 0, 0, 0, 6] [0, 4, 5, 7, 11, 15] [1, 2, 3, 6, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a6_1, a8_1, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 7] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 8] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 2, 0, 0, 9] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a9_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 2, 0, 10] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a10_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 11] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 15, 0, 11, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 3, 12, 0, 0, 1, 0, 1, 0, 0, 0, 14, 0, 6] [0, 4, 5, 7, 11, 15] [1, 2, 3, 6, 8, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a6_1, a8_1, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 15, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 15, 0, 11, 0, 0, 0, 3, 0, 0, 0, 0] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 14, 0, 0, 0, 6] [0, 3, 4, 5, 7, 11, 15] [1, 6, 8, 9, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw2, a11_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, a14_6, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 5 (by norm_num) [6, 15] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [7, 0, 0, 4, 5, 0, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 1, 0, 1, 10, 15, 0, 0, 0, 0, 6] [0, 3, 4, 5, 7, 11] [1, 6, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, hw5, hw2, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a6_1, a8_1, a9_10, hw4, a15_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 4, 5, 1, 0, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 6] [1, 3, 4, 5, 9, 10] [0, 2, 6, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 7, 0, 11, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 7, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, hw2, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 8, 0, 0, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw5, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 9, 0, 0, 0, 10, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 9, 10] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 10, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [3, 4, 5, 10] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 11, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 12, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 12] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 13] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 6] [4, 5, 14] [0, 1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, by simp⟩)
          · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 14, 0, 1, 0, 0, 10, 3, 0, 0, 0, 6] [7, 0, 5, 0, 0, 15, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 6, 9, 10, 14] [0, 2, 5, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_14, a6_1, a9_10, a10_3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_15, a7_8, a8_2, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 15, 0, 11, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 6, 0, 0, 0, 1, 0, 1] [0, 3, 4, 5, 7, 11, 15] [1, 2, 6, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw2, a11_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a6_1, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 7, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5, 6, 9, 10] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 8, 0, 0, 0, 0, 0, 2] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 2, 9, 0, 0, 0, 0, 0, 1, 2] [0, 3, 4, 5, 6, 7, 11] [1, 2, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw2, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a8_1, a9_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 2, 10, 0, 0, 0, 0, 0, 1, 0, 2] [0, 3, 4, 5, 6, 7, 11] [1, 2, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw2, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a8_1, a10_2, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 14, 0, 1, 0, 0, 10, 3, 0, 0, 0, 6] [7, 0, 12, 0, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 3, 4, 6, 9, 10, 14] [0, 2, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_14, a6_1, a9_10, a10_3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 14, 0, 1, 0, 0, 10, 3, 0, 0, 0, 6] [7, 0, 13, 0, 0, 15, 0, 8, 2, 0, 0, 0, 0, 5, 0, 0] [1, 3, 4, 6, 9, 10, 14] [0, 2, 5, 7, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_14, a6_1, a9_10, a10_3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_15, a7_8, a8_2, a13_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 15, 0, 11, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 6] [0, 3, 4, 5, 7, 11, 15] [1, 2, 6, 8, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw2, a11_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a6_1, a8_1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 5, 6, 1, 0, 0, 10, 3] [7, 0, 15, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 9, 10] [0, 2, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_6, a6_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 15, 0, 12, 0, 0, 0, 0, 4, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 7, 12, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 15, 0, 13, 0, 0, 0, 0, 0, 4, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 7, 13, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 15, 0, 14, 0, 0, 0, 0, 0, 0, 5, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 7, 14, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a14_5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 15, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 6] [0, 4, 5, 7, 15] [1, 2, 6, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw2, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, by simp⟩)
  · clear hwN hne hlt
    exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 7] [0, 1, 3, 4, 5, 6, 9, 10] [2, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a7_8, a8_2, hw1, by simp⟩)
  · clear hwN hne hlt
    exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 8] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 1 (by norm_num) [2, 9] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [1, 0, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [1, 3, 0, 4, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 3, 4, 5, 6] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 4, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 5, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 6, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 7, 0, 0, 5, 6, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6, 7] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a7_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 4, 5, 6, 7] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 8, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 3, 4, 5, 6, 7] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 4, 5, 6, 7] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 4, 5, 6, 7] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 4, 5, 6, 7] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 3, 4, 5, 6, 0, 9, 0, 2] [0, 8, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 9] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 4, 5, 6, 0, 10, 0, 0, 2] [0, 8, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 10] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, a10_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 8, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 11] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 4, 5, 6, 7, 12] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 4, 5, 6, 7, 13] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 4, 5, 6, 7, 14] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 2, 0, 9] [0, 4, 5, 6, 7, 15] [1, 2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a9_2, hw1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [1, 10, 0, 4, 5, 6, 0, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 3, 4, 5, 6, 10] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a3_4, a4_5, a5_6, a6_0, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 0, 14, 0, 1, 0, 0, 0, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_14, a6_1, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 12, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6, 12] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 13, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6, 13] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 14, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6, 14] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 15, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 9] [0, 1, 4, 5, 6, 15] [2, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 1 (by norm_num) [2, 9] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [1, 0, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [1, 3, 0, 4, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 4, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 5, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 6, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 7, 0, 0, 5, 6, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a7_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 8, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 3, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 3, 4, 5, 6, 0, 9, 0, 2] [0, 8, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 9] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 4, 5, 6, 0, 10, 0, 0, 2] [0, 8, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 10] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw3, a10_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 8, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 11] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw3, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 15] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 15 (by norm_num) [0, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 14, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6] [0, 9, 0, 12, 0, 15, 0, 0, 1, 10, 3, 0, 13, 5, 0, 1] [0, 2, 4, 6, 7, 11, 14] [1, 3, 5, 8, 9, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, a6_0, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a5_15, a8_1, a9_10, a10_3, a12_13, a13_5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 3, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 14, 0, 0, 9, 0, 2, 0, 4, 0, 0, 6] [0, 10, 0, 12, 0, 15, 0, 0, 1, 0, 3, 0, 13, 5, 0, 1] [0, 2, 4, 6, 7, 9, 11, 14] [1, 3, 5, 8, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, a6_0, hw5, a9_2, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a5_15, a8_1, a10_3, a12_13, a13_5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 14, 0, 0, 10, 0, 0, 0, 0, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 1] [0, 4, 6, 7, 10, 14] [1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw5, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 14, 0, 0, 11, 0, 0, 0, 4, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 1] [0, 4, 6, 7, 11, 14] [1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 15] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [2, 3, 4, 5, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 10] [3, 4, 5, 15] [0, 1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a8_1, hw3, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 10] [4, 5, 15] [0, 1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a8_1, hw3, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 10] [4, 5, 15] [0, 1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a8_1, hw3, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 0, 0, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 7] [0, 1, 4, 6, 9, 10, 14] [2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 0, 0, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 8] [0, 1, 4, 6, 9, 10, 14] [2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 2, 0, 0, 0, 0, 0, 9] [1, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0] [2, 3, 4, 5, 9, 15] [0, 1, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, a9_2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a8_1, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 2, 0, 0, 0, 0, 10] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [2, 3, 4, 5, 10, 15] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, a10_2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 11, 0, 4, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 2, 0, 13, 5, 0, 10] [0, 1, 4, 6, 9, 11, 14] [2, 3, 5, 8, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a10_2, a12_13, a13_5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 11, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 12] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 10] [4, 5, 12, 15] [0, 1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a12_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a8_1, hw3, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 13] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 10] [4, 5, 13, 15] [0, 1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a13_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a8_1, hw3, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 10] [4, 5, 14, 15] [0, 1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a8_1, hw3, hw1, by simp⟩)
        · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 1, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 4, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 2, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, hw4, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 3, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 9, 0, 2, 0, 4] [0, 10, 0, 12, 0, 0, 0, 0, 1, 0, 3, 0, 13, 1] [0, 2, 4, 5, 6, 7, 9, 11] [1, 3, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw4, a9_2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a8_1, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 2] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 3] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 9, 0, 2, 0, 4, 0, 0, 0, 0] [0, 10, 0, 12, 0, 0, 1, 0, 1, 0, 3, 0, 13, 6] [0, 2, 4, 5, 7, 9, 11, 15] [1, 3, 6, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw4, a9_2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a6_1, a8_1, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 7] [0, 1, 4, 5, 6, 9, 10] [2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 8] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 10, 0, 0, 5, 6, 0, 0, 0, 0, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 2, 0, 0, 13, 9] [0, 1, 4, 5, 6, 10] [2, 3, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a9_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 9, 0, 2, 0, 4] [0, 10, 0, 12, 0, 0, 0, 0, 1, 0, 3, 0, 13, 10] [0, 2, 4, 5, 6, 7, 9, 11] [1, 3, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw4, a9_2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a8_1, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 13, 11] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 12] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 9, 0, 2, 0, 4, 0, 0, 0, 0] [0, 10, 0, 12, 0, 0, 1, 0, 1, 0, 3, 0, 13, 14, 6] [0, 2, 4, 5, 7, 9, 11, 15] [1, 3, 6, 8, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw4, a9_2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a6_1, a8_1, a10_3, a12_13, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 15, 0, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, a12_13, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 3, 4, 5, 6, 0, 10, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 2, 3, 4, 5, 6, 7, 10] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw4, a10_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw4, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 15] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 6, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw4
        interval_cases w
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 3, 4, 5, 6, 0] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 2, 3, 4, 5, 6] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_3, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 4, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 3, 4, 5, 6] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [5, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [6, 0, 0, 0, 5, 6, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 1, 0, 10, 7, 0, 0, 0, 6] [8, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 7, 9, 10, 14] [0, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a7_1, a9_10, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 3, 4, 5, 6, 0, 0, 0, 2] [0, 10, 0, 0, 0, 0, 0, 1, 1, 0, 7] [0, 2, 3, 4, 5, 6, 9] [1, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_3, a3_4, a4_5, a5_6, a6_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_1, a8_1, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [10, 0, 3, 4, 5, 6, 0, 0, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 2, 3, 4, 5, 6, 10] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_3, a3_4, a4_5, a5_6, a6_0, a10_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 4, 5, 6, 0, 0, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [0, 3, 4, 5, 6, 11] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a3_4, a4_5, a5_6, a6_0, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_6, a6_0, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [13, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_6, a6_0, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [14, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_6, a6_0, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [15, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 15] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_6, a6_0, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 3, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 3, 4, 5, 6, 0, 9, 0, 2] [0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 8] [0, 2, 3, 4, 5, 6, 7, 9] [1, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw4, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_1, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 3, 4, 5, 6, 0, 10, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 2, 3, 4, 5, 6, 7, 10] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw4, a10_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw4, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 15] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 9, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 11, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 2, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, hw4, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 1, 0, 0, 0, 0, 1, 10, 3] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw4, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 5, 0, 15, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, hw4, a8_2, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0] [0, 9, 0, 6, 0, 0, 1, 0, 1, 10, 3] [0, 2, 4, 5, 7, 11, 15] [1, 3, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw4, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a6_1, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 2, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, hw4, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 10, 0, 0, 5, 6, 0, 0, 0, 0, 12, 0, 4] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2] [0, 1, 4, 5, 6, 10, 12] [2, 3, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a9_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 2, 0, 0, 0, 4] [0, 9, 0, 10, 0, 0, 0, 0, 1, 10, 3] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw4, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 13, 0, 15, 0, 2, 2, 0, 0, 0, 0, 5, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, hw4, a8_2, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0] [0, 9, 0, 14, 0, 0, 1, 0, 1, 10, 3, 0, 0, 0, 6] [0, 2, 4, 5, 7, 11, 15] [1, 3, 6, 8, 9, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw4, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a6_1, a8_1, a9_10, a10_3, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 15, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, hw4, a8_2, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 3, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 8, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 9, 0, 2, 0, 4] [0, 10, 0, 1, 0, 0, 0, 0, 1, 0, 3] [0, 2, 4, 5, 6, 7, 9, 11] [1, 3, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw4, a9_2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw5, a8_1, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 5, 0, 15, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, a7_8, a8_2, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 9, 0, 2, 0, 4, 0, 0, 0, 0] [0, 10, 0, 6, 0, 0, 1, 0, 1, 0, 3] [0, 2, 4, 5, 7, 9, 11, 15] [1, 3, 6, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw4, a9_2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw5, a6_1, a8_1, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 8, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 10, 0, 0, 5, 6, 0, 0, 0, 0, 12, 0, 4] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2] [0, 1, 4, 5, 6, 10, 12] [2, 3, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a9_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 9, 0, 2, 0, 4] [0, 10, 0, 10, 0, 0, 0, 0, 1, 0, 3] [0, 2, 4, 5, 6, 7, 9, 11] [1, 3, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw4, a9_2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw5, a8_1, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 13, 0, 15, 0, 8, 2, 0, 0, 0, 0, 5, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, a7_8, a8_2, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 9, 0, 2, 0, 4, 0, 0, 0, 0] [0, 10, 0, 14, 0, 0, 1, 0, 1, 0, 3, 0, 0, 0, 6] [0, 2, 4, 5, 7, 9, 11, 15] [1, 3, 6, 8, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw4, a9_2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw5, a6_1, a8_1, a10_3, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 15, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 3, 4, 5, 6, 0, 10, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 2, 3, 4, 5, 6, 7, 10] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw4, a10_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 8, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 1, 0, 0, 0, 0, 1] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 5, 0, 15, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, a7_8, a8_2, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 15, 0, 11, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 3, 6, 0, 0, 1, 0, 1] [0, 4, 5, 7, 11, 15] [1, 2, 3, 6, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw4, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a6_1, a8_1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 8, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 10, 0, 0, 5, 6, 0, 0, 0, 0, 12, 0, 4] [0, 0, 3, 9, 0, 0, 0, 0, 2, 2] [0, 1, 4, 5, 6, 10, 12] [2, 3, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a9_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 11, 0, 0, 0, 4] [0, 2, 3, 10, 0, 0, 0, 0, 1, 0, 2] [0, 4, 5, 6, 7, 11] [1, 2, 3, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, a10_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 12, 0, 4, 0, 6] [7, 0, 3, 13, 0, 15, 0, 8, 2, 0, 0, 0, 0, 5, 0, 0] [1, 4, 6, 9, 10, 12, 14] [0, 2, 3, 5, 7, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a5_15, a7_8, a8_2, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 15, 0, 11, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 3, 14, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 6] [0, 4, 5, 7, 11, 15] [1, 2, 3, 6, 8, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw4, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a6_1, a8_1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 15, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 15] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 3, 4, 5, 6, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 2, 3, 4, 5, 6, 7] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 2, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, hw4, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 3, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 12 (by norm_num) [4, 13] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 9, 0, 2, 0, 4] [0, 10, 0, 12, 0, 0, 0, 0, 1, 0, 3, 0, 1] [0, 2, 4, 5, 6, 7, 9, 11] [1, 3, 8, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw4, a9_2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a8_1, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 13, 0, 0, 4, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 5, 0, 0, 0] [1, 4, 6, 9, 10, 13, 14] [0, 2, 3, 5, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a13_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, hw5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 9, 0, 2, 0, 4, 0, 0, 0, 0] [0, 10, 0, 12, 0, 0, 1, 0, 1, 0, 3, 0, 6] [0, 2, 4, 5, 7, 9, 11, 15] [1, 3, 6, 8, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw4, a9_2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a6_1, a8_1, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 7] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 8] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 10, 0, 0, 5, 6, 0, 0, 0, 0, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 2, 0, 0, 9] [0, 1, 4, 5, 6, 10, 13] [2, 3, 8, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a9_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 6, 0, 9, 0, 2, 0, 4] [0, 10, 0, 12, 0, 0, 0, 0, 1, 0, 3, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11] [1, 3, 8, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_6, a6_0, hw4, a9_2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a8_1, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 11] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 5, 15, 0, 9, 0, 2, 0, 4, 0, 0, 0, 0] [0, 10, 0, 12, 0, 0, 1, 0, 1, 0, 3, 0, 14, 0, 6] [0, 2, 4, 5, 7, 9, 11, 15] [1, 3, 6, 8, 10, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_5, a5_15, hw4, a9_2, a11_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, a6_1, a8_1, a10_3, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 15, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 3, 4, 5, 6, 0, 10, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 2, 3, 4, 5, 6, 7, 10] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_5, a5_6, a6_0, hw4, a10_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 4, 5, 6, 0, 11, 0, 0, 0, 3] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [0, 3, 4, 5, 6, 7, 11] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw4, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 15] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 14, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 5 (by norm_num) [6, 15] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 15, 0, 0, 0, 6, 6] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 5] [1, 4, 6, 9, 10, 14, 15] [0, 2, 3, 5, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw3, a14_6, a15_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw4, a7_8, a8_2, a12_13, a13_5, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 14, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6] [0, 9, 0, 12, 0, 1, 0, 0, 1, 10, 3, 0, 13, 5] [0, 2, 4, 6, 7, 11, 14] [1, 3, 5, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, a6_0, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, hw4, a8_1, a9_10, a10_3, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 4, 5, 6, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 3, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [7, 0, 11, 0, 14, 0, 0, 9, 0, 2, 0, 4, 0, 0, 6] [0, 10, 0, 12, 0, 1, 0, 0, 1, 0, 3, 0, 13, 5] [0, 2, 4, 6, 7, 9, 11, 14] [1, 3, 5, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, a6_0, hw5, a9_2, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_12, hw4, a8_1, a10_3, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 14, 0, 0, 10, 0, 0, 15, 0, 0, 0, 6, 0] [0, 2, 3, 12, 0, 1, 0, 0, 1, 0, 0, 0, 13, 5] [0, 4, 6, 7, 10, 14, 15] [1, 2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw5, hw3, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, hw4, a8_1, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 14, 0, 0, 11, 0, 0, 0, 4, 0, 0, 6] [0, 2, 3, 12, 0, 1, 0, 0, 1, 0, 0, 0, 13, 5] [0, 4, 6, 7, 11, 14] [1, 2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, hw4, a8_1, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 12, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 13, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 14, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [7, 0, 0, 0, 5, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [0, 4, 5, 6, 7, 15] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw3, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [3, 4, 5] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [4, 5] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 7, 0, 8, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw3, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw4, a7_8, a8_2, a12_13, a13_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 8, 0, 0, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw3, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw4, a8_2, a12_13, a13_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 9, 0, 0, 0, 2] [1, 10, 0, 0, 0, 0, 0, 0, 1, 0, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5, 9] [0, 1, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw4, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a8_1, hw3, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 10, 0, 0, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [2, 3, 4, 5, 10] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw4, a10_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 11, 0, 4, 0, 0, 6] [0, 0, 3, 12, 0, 10, 0, 0, 2, 0, 2, 0, 13, 5] [0, 1, 4, 6, 9, 11, 14] [2, 3, 5, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw4, a8_2, a10_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 14, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 11, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw4, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw3, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 12, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [4, 5, 12] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [4, 5, 13] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 2, 10] [4, 5, 14] [1, 2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw4, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, a10_2, hw1, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 11, 0, 0, 14, 0, 1, 0, 0, 0, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_14, a6_1, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 12, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 12] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 13, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 13] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 14, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 14] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 15, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 10] [0, 1, 4, 5, 6, 15] [2, 8, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw2, a4_5, a5_6, a6_0, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, by simp⟩)
  · exact absurd rfl hne
  · clear hwN hne hlt
    exact fin [0, 9, 0, 4, 14, 0, 1, 0, 0, 10, 3, 0, 0, 0, 6] [7, 0, 11, 0, 0, 15, 0, 8, 2, 0, 0, 12, 13, 5, 0, 0] [1, 3, 4, 6, 9, 10, 14] [0, 2, 5, 7, 8, 11, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_14, a6_1, a9_10, a10_3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_15, a7_8, a8_2, hw1, a12_13, a13_5, a15_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 9, 0, 4, 14, 0, 1, 0, 0, 10, 3, 0, 0, 0, 6] [7, 0, 11, 0, 0, 15, 0, 8, 2, 0, 0, 13, 0, 5, 0, 0] [1, 3, 4, 6, 9, 10, 14] [0, 2, 5, 7, 8, 11, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_14, a6_1, a9_10, a10_3, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_15, a7_8, a8_2, hw1, a13_5, a15_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 14] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 1] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 9, 10, 15] [0, 2, 6, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 0, 0, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 15, 0, 0, 2, 0, 0, 14, 0, 0, 5, 2] [0, 1, 3, 4, 9, 10] [2, 5, 8, 11, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a5_15, a8_2, hw1, a14_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 0, 0, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 15, 0, 0, 2, 0, 0, 14, 0, 0, 5, 5] [0, 1, 3, 4, 9, 10] [2, 5, 8, 11, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a5_15, a8_2, hw1, a14_5, hw3, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 0, 0, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 15, 0, 8, 2, 0, 0, 14, 0, 0, 5, 7] [0, 1, 3, 4, 9, 10] [2, 5, 7, 8, 11, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a5_15, a7_8, a8_2, hw1, a14_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 0, 0, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 15, 0, 0, 2, 0, 0, 14, 0, 0, 5, 8] [0, 1, 3, 4, 9, 10] [2, 5, 8, 11, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a5_15, a8_2, hw1, a14_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 9] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 9, 10, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 10, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 0, 0, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 15, 0, 0, 2, 0, 0, 14, 0, 0, 5, 11] [0, 1, 3, 4, 9, 10] [2, 5, 8, 11, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a5_15, a8_2, hw1, a14_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 0, 0, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 15, 0, 0, 2, 0, 0, 14, 13, 5, 5, 12] [0, 1, 3, 4, 9, 10] [2, 5, 8, 11, 12, 13, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a5_15, a8_2, hw1, a12_13, a13_5, a14_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 0, 0, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 15, 0, 0, 2, 0, 0, 14, 0, 5, 5, 13] [0, 1, 3, 4, 9, 10] [2, 5, 8, 11, 13, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a5_15, a8_2, hw1, a13_5, a14_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 0, 0, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 15, 0, 0, 2, 0, 0, 14, 0, 0, 5, 14] [0, 1, 3, 4, 9, 10] [2, 5, 8, 11, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a5_15, a8_2, hw1, a14_5, hw3, by simp⟩)
      · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 9, 0, 4, 1, 0, 0, 0, 0, 10, 3] [7, 0, 11, 0, 0, 6, 0, 8, 2, 0, 0, 14, 0, 0, 5] [1, 3, 4, 9, 10] [0, 2, 5, 6, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_6, a6_0, a7_8, a8_2, hw1, a14_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 11, 0, 2, 0, 0, 0, 0, 0, 0, 4] [1, 9, 0, 12, 0, 6, 0, 0, 1, 10, 3, 0, 13, 5] [2, 4, 11] [0, 1, 3, 5, 6, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a5_6, a6_0, a8_1, a9_10, a10_3, a12_13, a13_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 3] [1, 2, 11, 0, 0, 6, 0, 0, 1, 0, 0, 14, 0, 0, 5] [3, 4] [0, 1, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a5_6, a6_0, a8_1, hw1, a14_5, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 9, 0, 4, 6, 0, 1, 0, 0, 10, 3] [7, 0, 11, 0, 0, 15, 0, 8, 2, 0, 0, 14, 0, 0, 5, 0] [1, 3, 4, 6, 9, 10] [0, 2, 5, 7, 8, 11, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, hw2, a6_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_15, a7_8, a8_2, hw1, a14_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw3
      interval_cases w
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 7, 0, 0, 1, 0, 10, 3] [2, 0, 11, 0, 0, 6, 0, 0, 2, 0, 0, 14, 0, 0, 5] [1, 3, 4, 7, 9, 10] [0, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, hw2, a7_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a2_11, a5_6, a6_0, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [3, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [5, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 7, 0, 0, 1, 0, 10, 3] [6, 0, 11, 0, 0, 6, 0, 0, 2, 0, 0, 14, 0, 0, 5] [1, 3, 4, 7, 9, 10] [0, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, hw2, a7_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a2_11, a5_6, a6_0, a8_2, hw1, a14_5, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 7, 0, 0, 1, 0, 10, 3] [8, 0, 11, 0, 0, 6, 0, 0, 2, 0, 0, 14, 0, 0, 5] [1, 3, 4, 7, 9, 10] [0, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, hw2, a7_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a2_11, a5_6, a6_0, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 9, 10, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [10, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 10, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_4, a4_5, a5_15, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 7, 0, 0, 1, 0, 10, 3] [11, 0, 11, 0, 0, 6, 0, 0, 2, 0, 0, 14, 0, 0, 5] [1, 3, 4, 7, 9, 10] [0, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, hw2, a7_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a2_11, a5_6, a6_0, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 12, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_15, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 13, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_15, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 7, 0, 0, 1, 0, 10, 3] [14, 0, 11, 0, 0, 6, 0, 0, 2, 0, 0, 14, 0, 0, 5] [1, 3, 4, 7, 9, 10] [0, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, hw2, a7_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a2_11, a5_6, a6_0, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [15, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 1] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 9, 10, 15] [0, 2, 6, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [2, 3, 4, 5, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 1] [2, 3, 4, 5, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 4, 0, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 13, 5, 0, 2] [0, 1, 4, 6, 9, 10, 14] [2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a12_13, a13_5, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 1] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 2] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 3] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [1, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 6] [2, 4, 5, 11, 15] [0, 1, 3, 6, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a6_0, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 7] [0, 1, 4, 5, 6, 9, 10] [2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 8] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 9] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 10] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 13, 11] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 12] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [1, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 13, 14, 6] [2, 4, 5, 11, 15] [0, 1, 3, 6, 8, 9, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a6_0, a8_1, a9_10, a10_3, a12_13, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 15, 0, 2] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 6] [2, 3, 4, 5, 15] [0, 1, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a6_0, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [2, 3, 4, 5, 15] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [2, 3, 4, 5, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 9] [2, 3, 4, 5, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 11, 14, 0, 0, 6] [2, 3, 4, 5, 15] [0, 1, 6, 8, 9, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a6_0, a8_1, a9_10, hw4, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 8, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 1, 0, 0, 0, 0, 1, 10, 3] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 12, 0, 4, 0, 6] [0, 0, 3, 5, 0, 15, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2] [0, 1, 4, 6, 9, 10, 12, 14] [2, 3, 5, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a5_15, a8_2, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [1, 9, 0, 6, 0, 0, 0, 0, 1, 10, 3] [2, 4, 5, 11, 15] [0, 1, 3, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, hw5, a6_0, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 8, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 9, 0, 0, 0, 0, 1, 10, 3] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 10, 0, 0, 0, 0, 1, 10, 3] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, hw5, a8_1, a9_10, a10_3, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 12, 0, 4, 0, 6] [0, 0, 3, 13, 0, 15, 0, 0, 2, 0, 0, 0, 0, 5, 0, 2] [0, 1, 4, 6, 9, 10, 12, 14] [2, 3, 5, 8, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a5_15, a8_2, a13_5, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [1, 9, 0, 14, 0, 0, 0, 0, 1, 10, 3, 0, 0, 0, 6] [2, 4, 5, 11, 15] [0, 1, 3, 6, 8, 9, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, hw5, a6_0, a8_1, a9_10, a10_3, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 15, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 12 (by norm_num) [4, 13] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 1] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 13, 0, 0, 4, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 0, 5, 0, 0, 2] [0, 1, 4, 6, 9, 10, 13, 14] [2, 3, 5, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a13_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, hw5, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [1, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 6] [2, 4, 5, 11, 15] [0, 1, 3, 6, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a6_0, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 7] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 8] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 9] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [0, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 10] [2, 4, 5, 11, 15] [1, 3, 8, 9, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a8_1, a9_10, a10_3, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 11] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 11, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] [1, 9, 0, 12, 0, 0, 0, 0, 1, 10, 3, 0, 14, 0, 6] [2, 4, 5, 11, 15] [0, 1, 3, 6, 8, 9, 10, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_12, a6_0, a8_1, a9_10, a10_3, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 15, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 14, 0, 0, 0, 6] [2, 3, 4, 5, 15] [0, 1, 6, 8, 9, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a6_0, a8_1, a9_10, hw4, a14_6, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 5 (by norm_num) [6, 15] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 15, 0, 0, 0, 6, 6] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 5] [1, 4, 6, 9, 10, 14, 15] [0, 2, 3, 5, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a14_6, a15_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw5, a7_8, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 4, 5, 1, 0, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 9, 10] [0, 2, 6, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 7, 0, 8, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw5, a7_8, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 8, 0, 0, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw5, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 9, 0, 0, 0, 10, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 9, 10] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 10, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 10] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 11, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 12, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 12] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 13] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [4, 5, 14] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw4
        interval_cases w
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [2, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [3, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a3_4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [5, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [6, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, a14_6, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 9, 10, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [10, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 10, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a3_4, a4_5, a5_15, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [11, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 12, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [13, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 13, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 15, 0, 1, 0, 10, 3, 0, 0, 0, 0, 7] [14, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 7, 9, 10, 15] [0, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_15, a7_1, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a2_11, a6_0, a8_2, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [15, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a4_5, a5_15, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 7 (by norm_num) [1, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 7, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 11, 0, 14, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6] [0, 9, 0, 12, 0, 15, 0, 0, 1, 10, 3, 0, 13, 5, 0, 8] [0, 2, 4, 6, 7, 11, 14] [1, 3, 5, 8, 9, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_14, a6_0, hw4, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_12, a5_15, a8_1, a9_10, a10_3, a12_13, a13_5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 15, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 7, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 15, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 7, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 15, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 7, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 14, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 8] [0, 4, 6, 7, 14] [1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, hw3, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 15, 0, 9, 0, 10, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 7, 9, 10, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw4, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 4, 5, 15, 0, 10, 0, 0, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 3, 4, 5, 7, 10, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_15, hw4, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 14, 0, 0, 11, 0, 0, 0, 4, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 8] [0, 4, 6, 7, 11, 14] [1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw4, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 15, 0, 12, 0, 0, 0, 0, 4, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 7, 12, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw4, a12_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 15, 0, 13, 0, 0, 0, 0, 0, 4, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 7, 13, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw4, a13_4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 14, 0, 0, 14, 0, 0, 0, 0, 0, 0, 6] [0, 2, 3, 12, 0, 15, 0, 0, 1, 0, 0, 0, 13, 5, 0, 8] [0, 4, 6, 7, 14] [1, 2, 3, 5, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_14, a6_0, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a5_15, a8_1, a12_13, a13_5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 15, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 1, 0, 0, 14, 0, 0, 6] [0, 4, 5, 7, 15] [1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_15, hw4, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a6_1, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 9] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 9, 10, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a9_10, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 10] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 10, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a10_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 11, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 1] [3, 4, 5, 11, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 4, 0, 0, 0, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 3, 13, 5, 0, 11] [0, 1, 4, 6, 9, 10, 14] [2, 3, 5, 8, 11, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a11_3, a12_13, a13_5, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 5] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 0] [1, 4, 5, 6, 9, 10] [0, 2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 1] [4, 5, 11, 15] [1, 2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 2] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 3] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [1, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 6] [4, 5, 11, 15] [0, 1, 2, 3, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_0, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 7] [0, 1, 4, 5, 6, 9, 10] [2, 3, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 8] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 12, 0, 0, 0, 0, 1, 2, 0, 0, 13, 9] [4, 5, 11, 15] [1, 2, 3, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a9_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 2, 0, 13, 10] [4, 5, 11, 15] [1, 2, 3, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a10_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 13, 11] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 13, 12] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a12_13, hw5, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [1, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 14, 6] [4, 5, 11, 15] [0, 1, 2, 3, 6, 8, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_0, a8_1, a12_13, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 5] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 13, 15, 0, 11] [0, 1, 4, 5, 6, 9, 10] [2, 3, 8, 11, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, a12_13, hw5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 6] [3, 4, 5, 11, 15] [0, 1, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a6_0, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [3, 4, 5, 11, 15] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [3, 4, 5, 11, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 9] [3, 4, 5, 11, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 11, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 3 (by norm_num) [4, 12] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 12, 0, 4] [7, 0, 3, 0, 0, 0, 0, 8, 2] [1, 4, 5, 6, 9, 10, 12] [0, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 1, 0, 0, 0, 0, 1] [4, 5, 11, 15] [1, 2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 2, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 12, 0, 4, 0, 6] [0, 0, 3, 5, 0, 15, 0, 0, 2, 0, 0, 3, 0, 0, 0, 11] [0, 1, 4, 6, 9, 10, 12, 14] [2, 3, 5, 8, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a5_15, a8_2, a11_3, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [1, 2, 3, 6, 0, 0, 0, 0, 1] [4, 5, 11, 15] [0, 1, 2, 3, 6, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw5, a6_0, a8_1, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 7, 0, 0, 0, 8, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a7_8, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 8, 0, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 9, 0, 0, 0, 0, 1, 2] [4, 5, 11, 15] [1, 2, 3, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, a9_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 10, 0, 0, 0, 0, 1, 0, 2] [4, 5, 11, 15] [1, 2, 3, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw5, a8_1, a10_2, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 11, 0, 0, 0, 0, 2, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 12, 0, 4, 0, 6] [0, 0, 3, 13, 0, 15, 0, 0, 2, 0, 0, 3, 0, 5, 0, 11] [0, 1, 4, 6, 9, 10, 12, 14] [2, 3, 5, 8, 11, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a12_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a5_15, a8_2, a11_3, a13_5, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [1, 2, 3, 14, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 6] [4, 5, 11, 15] [0, 1, 2, 3, 6, 8, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw5, a6_0, a8_1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 12, 0, 4] [0, 0, 3, 15, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 11] [0, 1, 4, 5, 6, 9, 10, 12] [2, 3, 8, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw5, a8_2, a11_3, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 12 (by norm_num) [4, 13] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 5, 6, 1, 0, 0, 10, 13, 0, 0, 4] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 0] [1, 4, 5, 6, 9, 10, 13] [0, 2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_5, a5_6, a6_1, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 1] [4, 5, 11, 15] [1, 2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 2] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 3] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 13, 0, 0, 4, 6] [0, 0, 3, 12, 0, 15, 0, 0, 2, 0, 0, 3, 5, 0, 0, 11] [0, 1, 4, 6, 9, 10, 13, 14] [2, 3, 5, 8, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a13_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a5_15, a8_2, a11_3, hw5, hw3, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [1, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 6] [4, 5, 11, 15] [0, 1, 2, 3, 6, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_0, a8_1, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 7] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a7_8, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 0, 8] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 12, 0, 0, 0, 0, 1, 2, 0, 0, 9] [4, 5, 11, 15] [1, 2, 3, 8, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a9_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 2, 0, 10] [4, 5, 11, 15] [1, 2, 3, 8, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a10_2, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 11] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0, 11] [1, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 14, 0, 6] [4, 5, 11, 15] [0, 1, 2, 3, 6, 8, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a11_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_0, a8_1, hw5, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 10, 13, 0, 0, 4] [0, 0, 3, 12, 0, 0, 0, 0, 2, 0, 0, 3, 15, 0, 0, 11] [0, 1, 4, 5, 6, 9, 10, 13] [2, 3, 8, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a9_10, hw4, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, a8_2, a11_3, hw5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 14, 0, 0, 0, 6] [3, 4, 5, 11, 15] [0, 1, 6, 8, 9, 10, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, a11_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a6_0, a8_1, a9_10, hw4, a14_6, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 5 (by norm_num) [6, 15] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 15, 0, 0, 0, 6, 6] [7, 0, 3, 12, 0, 0, 0, 8, 2, 0, 0, 0, 13, 5] [1, 4, 6, 9, 10, 14, 15] [0, 2, 3, 5, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw4, a14_6, a15_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, hw5, a7_8, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 4, 5, 1, 0, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 9, 10] [0, 2, 6, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 3, 4, 5, 2] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [2, 3, 4, 5] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 7, 0, 8, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw5, a7_8, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 14, 0, 0, 0, 0, 10, 15, 0, 0, 0, 6, 0] [0, 0, 3, 12, 0, 8, 0, 0, 2, 0, 0, 0, 13, 5] [0, 1, 4, 6, 9, 10, 14, 15] [2, 3, 5, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_14, a6_0, a9_10, hw4, a14_6, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_12, hw5, a8_2, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 9, 0, 0, 0, 10, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 9, 10] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 10, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 10] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 11, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 5, 11] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw5, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 12, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 12] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 13] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [4, 5, 14] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw5, a14_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw4, a15_0, by simp⟩)
          · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 4, 0, 0, 12] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 12, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a12_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 13] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 13, 15] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a13_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 14 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 14 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 9, 0, 4, 5, 6, 1, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 0] [1, 3, 4, 5, 6, 9, 10] [0, 2, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_6, a6_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw1, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 6 (by norm_num) [0, 1] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw5
          interval_cases w
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 2, 0, 2, 0, 0, 14, 0, 0, 6] [0, 1, 3, 4, 5, 9, 10, 15] [2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw5, a8_2, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 6, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 1] [3, 4, 5, 6] [1, 2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 6, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 1] [4, 5, 6] [1, 2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 6, 5] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 1] [4, 5, 6] [1, 2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, hw4, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 7, 8, 2, 0, 0, 14, 0, 0, 6] [0, 1, 3, 4, 5, 9, 10, 15] [2, 6, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw5, a7_8, a8_2, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 8, 0, 2, 0, 0, 14, 0, 0, 6] [0, 1, 3, 4, 5, 9, 10, 15] [2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw5, a8_2, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 6, 9, 0, 0, 10, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 1] [3, 4, 5, 6, 9, 10] [1, 2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw5, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 6, 10, 0, 0, 0, 3] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 1] [3, 4, 5, 6, 10] [1, 2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw5, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 11, 0, 2, 0, 0, 14, 0, 0, 6] [0, 1, 3, 4, 5, 9, 10, 15] [2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw5, a8_2, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 6, 12, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 1] [4, 5, 6, 12] [1, 2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 6, 13, 0, 0, 0, 0, 0, 0, 4] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 1] [4, 5, 6, 13] [1, 2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 15, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 14, 0, 2, 0, 0, 14, 0, 0, 6] [0, 1, 3, 4, 5, 9, 10, 15] [2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_15, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw5, a8_2, hw1, a14_6, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 6] [0, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 1] [4, 5, 6, 15] [1, 2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw5, a15_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a8_1, hw1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 2] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 0] [3, 4, 5, 14, 15] [0, 1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 1] [3, 4, 5, 14, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 4, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 6, 0, 0, 1, 10, 5] [3, 4, 14] [0, 1, 5, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_14, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a5_6, a6_0, a8_1, a9_10, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 6] [3, 4, 5, 14, 15] [0, 1, 6, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a6_0, a8_1, a9_10, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14] [0, 9, 0, 0, 0, 0, 0, 1, 1, 10, 7] [3, 4, 5, 14, 15] [1, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a7_1, a8_1, a9_10, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 8] [3, 4, 5, 14, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 3, 14] [0, 9, 0, 0, 0, 0, 0, 0, 1, 10, 9] [3, 4, 5, 14, 15] [1, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_15, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, a9_10, hw5, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 11, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 6, 0, 0, 1, 10, 12, 0, 13, 5] [3, 4, 14] [0, 1, 5, 6, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_14, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a5_6, a6_0, a8_1, a9_10, hw5, a12_13, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 6, 0, 0, 1, 10, 13, 0, 0, 5] [3, 4, 14] [0, 1, 5, 6, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_14, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a5_6, a6_0, a8_1, a9_10, hw5, a13_5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 10, 14, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 10, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, a9_10, hw5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 9, 0, 0, 0, 0, 0, 0, 1, 10, 15, 0, 0, 0, 0, 0] [3, 4, 14] [0, 1, 8, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_14, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a8_1, a9_10, hw5, a15_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 3, 12, 0, 6, 0, 0, 1, 0, 0, 0, 13, 5] [4, 14] [0, 1, 2, 3, 5, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_14, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_6, a6_0, a8_1, a12_13, a13_5, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 7] [0, 1, 3, 4, 5, 6, 9, 10] [2, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a7_8, a8_2, hw1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 8] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 1 (by norm_num) [2, 9] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 0, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 4, 5, 6] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 3, 0, 4, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 3, 4, 5, 6] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a3_4, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 4, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 4, 5, 6] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 5, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 4, 5, 6] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 6, 0, 0, 5, 6, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 4, 5, 6] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a4_5, a5_6, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 7, 0, 0, 5, 6, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 4, 5, 6, 7] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a4_5, a5_6, a6_0, a7_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 8, 0, 0, 0, 0, 0, 0, 1] [4, 5, 14, 15] [1, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a8_1, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 10, 0, 4, 5, 6, 0, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 3, 4, 5, 6, 10] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a3_4, a4_5, a5_6, a6_0, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 11, 0, 0, 14, 0, 1, 0, 0, 0, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_14, a6_1, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 12, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 4, 5, 6, 12] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a4_5, a5_6, a6_0, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 13, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 4, 5, 6, 13] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a4_5, a5_6, a6_0, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 14, 0, 0, 14, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw5, a4_14, a6_1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 15, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 2, 0, 14, 0, 0, 9] [0, 1, 4, 5, 6, 15] [2, 8, 9, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw5, a4_5, a5_6, a6_0, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a9_2, hw1, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 9 (by norm_num) [2, 10] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 1] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · simp at hwN
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 3, 4, 5, 6, 9] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 5] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 6] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 9] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 1, 0, 7] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 7, 9] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, a7_1, hw5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 9, 0, 0, 0, 0, 0, 0, 1, 8] [4, 5, 14, 15] [1, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a8_1, hw5, by simp⟩)
          · exact absurd rfl hne
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 11, 0, 4, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 11, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a11_4, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 12, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 9, 12] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 13, 0, 0, 0, 4] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 9, 13] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 9, 0, 0, 14, 0, 1, 0, 0, 14, 0, 0, 0, 0, 6] [7, 0, 3, 12, 0, 15, 0, 8, 2, 0, 0, 0, 13, 5, 0, 0] [1, 4, 6, 9, 14] [0, 2, 3, 5, 7, 8, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a4_14, a6_1, hw5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_12, a5_15, a7_8, a8_2, a12_13, a13_5, a15_0, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 0, 5, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 2, 14, 0, 0, 10] [0, 1, 4, 5, 6, 9, 15] [2, 8, 10, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a4_5, a5_6, a6_0, hw5, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, a10_2, hw1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 11] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw4, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 4, 5, 6, 1, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 13, 0, 12] [1, 3, 4, 5, 6, 9, 10] [0, 2, 7, 8, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_6, a6_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw1, a12_13, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 1] [4, 5, 14, 15] [1, 2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 13, 2, 12] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, a12_13, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 3] [4, 5, 14, 15] [1, 2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [1, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 6] [4, 5, 14, 15] [0, 1, 2, 3, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_0, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 13, 7, 12] [0, 1, 3, 4, 5, 6, 9, 10] [2, 7, 8, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a7_8, a8_2, hw1, a12_13, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 13, 8, 12] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, a12_13, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 3, 12, 0, 0, 0, 0, 1, 2, 0, 0, 13, 9] [4, 5, 14, 15] [1, 2, 3, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a9_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 2, 0, 13, 10] [4, 5, 14, 15] [1, 2, 3, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a10_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 13, 11, 12] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, a12_13, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 13, 12, 12] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, a12_13, hw5, hw4, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 13, 14, 12] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, a12_13, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 13, 15, 12, 14] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 12, 13, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, a12_13, hw5, hw4, hw3, by simp⟩)
        · clear hwN hne hlt
          obtain ⟨w, hw5, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
          obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw5
          interval_cases w
          · clear hwN hne hlt
            exact fin [0, 9, 0, 4, 5, 6, 1, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 13] [1, 3, 4, 5, 6, 9, 10] [0, 2, 7, 8, 11, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_6, a6_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw1, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 1] [4, 5, 14, 15] [1, 2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 2, 13] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 3] [4, 5, 14, 15] [1, 2, 3, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a12_13, hw5, by simp⟩)
          · simp at hwN
          · simp at hwN
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [1, 2, 3, 12, 0, 0, 0, 0, 1, 0, 0, 0, 13, 6] [4, 5, 14, 15] [0, 1, 2, 3, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_0, a8_1, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 7, 13] [0, 1, 3, 4, 5, 6, 9, 10] [2, 7, 8, 11, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a7_8, a8_2, hw1, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 8, 13] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 3, 12, 0, 0, 0, 0, 1, 2, 0, 0, 13, 9] [4, 5, 14, 15] [1, 2, 3, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a9_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [0, 0, 0, 0, 5, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 14] [0, 2, 3, 12, 0, 0, 0, 0, 1, 0, 2, 0, 13, 10] [4, 5, 14, 15] [1, 2, 3, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_15, a14_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_12, a8_1, a10_2, a12_13, hw5, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 11, 13] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 13, 12, 13] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, a12_13, hw5, hw4, by simp⟩)
          · exact absurd rfl hne
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 14, 13] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw5, hw4, by simp⟩)
          · clear hwN hne hlt
            exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 15, 13, 14] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 13, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw5, hw4, hw3, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 9, 0, 4, 5, 6, 0, 0, 0, 10, 3] [0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 14, 0, 0, 15, 14] [0, 1, 3, 4, 5, 6, 9, 10] [2, 8, 11, 14, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, a4_5, a5_6, a6_0, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a8_2, hw1, hw4, hw3, by simp⟩)
      · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 9, 0, 0, 0, 0, 10, 3] [1, 2, 11, 0, 0, 6, 0, 0, 1, 0, 0, 14, 0, 0, 5] [3, 4, 9, 10] [0, 1, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, hw2, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a5_6, a6_0, a8_1, hw1, a14_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 10, 0, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 6, 0, 0, 1, 0, 0, 14, 0, 0, 5] [3, 4, 10] [0, 1, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, hw2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a5_6, a6_0, a8_1, hw1, a14_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 4] [1, 2, 3, 12, 0, 6, 0, 0, 1, 0, 0, 0, 13, 5] [4, 11] [0, 1, 2, 3, 5, 6, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_6, a6_0, a8_1, a12_13, a13_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 6, 0, 0, 1, 0, 0, 14, 0, 0, 5] [4, 12] [0, 1, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a5_6, a6_0, a8_1, hw1, a14_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 6, 0, 0, 1, 0, 0, 14, 0, 0, 5] [4, 13] [0, 1, 2, 5, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a5_6, a6_0, a8_1, hw1, a14_5, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 15, 0, 1, 0, 0, 10, 3, 0, 0, 0, 0, 6] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 5] [1, 3, 4, 6, 9, 10, 15] [0, 2, 5, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, hw2, a6_1, a9_10, a10_3, a15_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, hw3, a7_8, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 4, 5, 1, 0, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 6] [1, 3, 4, 5, 9, 10] [0, 2, 6, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, hw3, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 15, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 2, 0, 0, 2, 0, 0, 14, 0, 0, 5] [0, 1, 3, 4, 9, 10, 15] [2, 5, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw3, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 15, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 7, 0, 8, 2, 0, 0, 14, 0, 0, 5] [0, 1, 3, 4, 9, 10, 15] [2, 5, 7, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw3, a7_8, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 15, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 8, 0, 0, 2, 0, 0, 14, 0, 0, 5] [0, 1, 3, 4, 9, 10, 15] [2, 5, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw3, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 9, 0, 0, 0, 10, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 9, 10] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw3, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 10, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [3, 4, 5, 10] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, hw3, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 15, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 11, 0, 0, 2, 0, 0, 14, 0, 0, 5] [0, 1, 3, 4, 9, 10, 15] [2, 5, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw3, a8_2, hw1, a14_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 12, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 12] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw3, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 6] [4, 5, 13] [0, 1, 2, 6, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, hw3, a13_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_11, a6_0, a8_1, hw1, a14_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 4, 15, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0] [0, 0, 11, 0, 0, 14, 0, 0, 2, 0, 0, 14, 0, 0, 5] [0, 1, 3, 4, 9, 10, 15] [2, 5, 8, 11, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_9, a3_4, hw2, a9_10, a10_3, a15_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, hw3, a8_2, hw1, a14_5, by simp⟩)
      · simp at hwN
  · clear hwN hne hlt
    exact fin [0, 9, 0, 4, 5, 6, 1, 0, 0, 10, 3] [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 15, 0, 0, 0, 0] [1, 3, 4, 5, 6, 9, 10] [0, 2, 7, 8, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_9, a3_4, a4_5, a5_6, a6_1, a9_10, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw1, a15_0, by simp⟩)
