import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29389 : (
  let N : List (List ℕ) := [[9, 10], [2, 11], [12, 13], [4, 5], [5, 6], [6, 14], [15, 16], [0, 8], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [6, 7], [7, 8, 16], [7, 8]]
  ∀ M : List (List ℕ), M.length = 17 →
    (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 17 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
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
  have fin : ∀ (S T : List ℕ) (A B : List ℕ), 10 ∈ A → 14 ∈ B →
      (∀ v ∈ A, S.getD v 0 ∈ A) → (∀ v ∈ B, T.getD v 0 ∈ B) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      (∀ x ∈ A, x ∉ B) →
      ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B h3 h5 hA hB hmA hmB hd
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 10 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 14 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 10, fun i => (fun x => T.getD x 0)^[i] 14, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨hmA _ (iA i), hmB _ (iB i)⟩
    · intro i j h
      apply hd _ (iA i)
      simp only at h
      rw [h]
      exact iB j
  have a0_9 : 9 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 9 (by simp [N])
  have a0_10 : 10 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 10 (by simp [N])
  have a1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have a1_11 : 11 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 11 (by simp [N])
  have a2_12 : 12 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 12 (by simp [N])
  have a2_13 : 13 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 13 (by simp [N])
  have a3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have a3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 5 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 6 (by simp [N])
  have a5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have a5_14 : 14 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 14 (by simp [N])
  have a6_15 : 15 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 15 (by simp [N])
  have a6_16 : 16 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 16 (by simp [N])
  have a7_0 : 0 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 0 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a8_0 : 0 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 0 (by simp [N])
  have a8_1 : 1 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 1 (by simp [N])
  have a9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by simp [N])
  have a9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 2 (by simp [N])
  have a9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by simp [N])
  have a10_1 : 1 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 1 (by simp [N])
  have a10_2 : 2 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 2 (by simp [N])
  have a11_2 : 2 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 2 (by simp [N])
  have a11_3 : 3 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 3 (by simp [N])
  have a12_3 : 3 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 3 (by simp [N])
  have a12_4 : 4 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 4 (by simp [N])
  have a12_13 : 13 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 13 (by simp [N])
  have a13_3 : 3 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 3 (by simp [N])
  have a13_4 : 4 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 4 (by simp [N])
  have a14_6 : 6 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 6 (by simp [N])
  have a14_7 : 7 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 7 (by simp [N])
  have a15_7 : 7 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 7 (by simp [N])
  have a15_8 : 8 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 8 (by simp [N])
  have a15_16 : 16 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 16 (by simp [N])
  have a16_7 : 7 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 7 (by simp [N])
  have a16_8 : 8 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 8 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 3 (by norm_num) [4, 5] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw1
  interval_cases w
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [0, 1] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 8, 2, 0, 0, 0, 4, 0, 6, 7, 0] [0, 1, 3, 9, 10, 11] [2, 4, 5, 6, 7, 8, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a9_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a7_8, hw3, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 15, 8, 3, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 4, 10, 12] [3, 5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw2, a10_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_5, a5_6, a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 8, 4, 0, 0, 0, 0, 0, 6, 7, 0] [0, 1, 2, 3, 9, 10, 12] [4, 5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 6, 15, 8, 5, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 6, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 7, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 8, 9, 2, 0, 0, 4, 0, 6, 7, 0] [0, 1, 3, 10, 11] [2, 4, 5, 6, 7, 8, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_10, a1_11, hw1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a7_8, hw3, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 5, 6, 15, 0, 10, 0, 2, 0, 4, 0, 0, 8, 0] [9, 11, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 7, 0, 0] [2, 4, 5, 6, 8, 10, 12, 15] [0, 1, 3, 7, 9, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, hw3, a10_2, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a7_0, a9_1, a11_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 15, 8, 11, 0, 0, 3, 0, 0, 6, 7, 0] [1, 2, 4, 10, 12] [3, 5, 6, 7, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw2, a10_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_5, a5_6, a6_15, a7_8, hw3, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 13, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 8, 12, 0, 0, 0, 4, 0, 6, 7, 0] [0, 1, 2, 3, 9, 10, 13] [4, 5, 6, 7, 8, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_13, hw1, a9_1, a10_1, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a7_8, hw3, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 8, 13, 0, 0, 0, 0, 4, 6, 7, 0] [0, 1, 2, 3, 9, 10, 12] [4, 5, 6, 7, 8, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a7_8, hw3, a13_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 14, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 15, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 16, 0, 0, 0, 0, 0, 6, 7, 7] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, a16_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 2, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 4, 0, 0, 0, 8, 0] [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 6, 15, 0, 1, 0, 1, 5, 0, 0, 0, 8, 0] [9, 0, 12, 4, 3, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 5, 6, 8, 10, 11, 15] [0, 2, 3, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, hw2, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 15, 0, 1, 0, 1, 6, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 14, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 6, 8, 10, 11, 15] [0, 2, 3, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_14, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 7, 0, 0, 6, 7, 0] [2, 3, 4, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 8, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 9, 0, 0, 6, 7, 0] [2, 3, 4, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 12, 4, 0, 0, 8, 0] [9, 0, 13, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 12, 15] [0, 2, 3, 7, 9, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, hw1, a7_0, a9_2, a13_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 13, 0, 4, 0, 8, 0] [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 13, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a13_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 14, 0, 0, 6, 7, 0] [2, 3, 4, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 15, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 6, 16, 0, 0, 2, 0, 0, 3, 0, 6, 0, 7] [1, 8, 10, 11, 15] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_16, a7_0, a9_2, a12_3, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 16, 0, 0, 0, 0, 8] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11, 16] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 7, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 16 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 2, 0, 4, 0, 0, 16, 0] [0, 11, 0, 5, 0, 14, 0, 8, 1, 0, 0, 3, 0, 0, 7, 0, 0] [0, 2, 4, 6, 9, 10, 12, 15, 16] [1, 3, 5, 7, 8, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a9_2, a10_2, a12_4, a15_16, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_14, a7_8, a8_1, a11_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 6, 15, 0, 0, 0, 1, 3, 0, 0, 0, 16, 1] [9, 0, 12, 0, 8, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 10, 11, 15, 16] [0, 2, 4, 7, 8, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a10_1, a11_3, a15_16, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a8_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 6, 16, 2] [0, 1, 3, 9, 10, 11] [2, 4, 5, 6, 12, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a9_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a12_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 0, 8, 0, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 3] [0, 1, 2, 4, 8, 9, 10, 12] [3, 5, 6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw2, a8_0, a9_1, a10_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_5, a5_6, a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 4] [0, 1, 2, 3, 9, 10, 12] [4, 5, 6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 4, 8, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 5] [0, 1, 2, 3, 4, 8, 9, 10, 12] [5, 6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, a3_4, hw2, a8_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 4, 8, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 6] [0, 1, 2, 3, 4, 8, 9, 10, 12] [6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, a3_4, hw2, a8_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 16, 9] [0, 1, 3, 10, 11] [2, 4, 5, 6, 9, 12, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_10, a1_11, hw1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a9_2, a12_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 6, 15, 0, 0, 0, 1, 3, 0, 0, 0, 16, 10] [9, 0, 12, 0, 8, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 10, 11, 15, 16] [0, 2, 4, 7, 8, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a10_1, a11_3, a15_16, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a8_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 0, 8, 0, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 15, 0, 0, 0, 0, 3, 0, 0, 6, 16, 11] [0, 1, 2, 4, 8, 9, 10, 12] [3, 5, 6, 11, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw2, a8_0, a9_1, a10_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_5, a5_6, a6_15, a11_3, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 13, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 6, 16, 12] [0, 1, 2, 3, 9, 10, 13] [4, 5, 6, 12, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_13, hw1, a9_1, a10_1, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a12_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 4, 6, 16, 13] [0, 1, 2, 3, 9, 10, 12] [4, 5, 6, 13, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a13_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 4, 8, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 14] [0, 1, 2, 3, 4, 8, 9, 10, 12] [6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, a3_4, hw2, a8_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 4, 8, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12] [6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, a3_4, hw2, a8_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 9, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 12, 0, 10, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0] [9, 11, 0, 5, 0, 6, 15, 0, 0, 1, 0, 3, 0, 0, 6, 7, 0] [2, 4, 10, 12] [0, 1, 3, 5, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a3_5, a5_6, a6_15, a7_0, a9_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 11, 0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0] [9, 0, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 11, 12] [0, 1, 6, 7, 9, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a6_15, a7_0, a9_1, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 5, 0, 6, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 0, 11, 0, 0, 0, 0, 2, 0, 2, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 15] [0, 2, 4, 7, 9, 11, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_5, a5_6, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a11_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 4, 0, 0, 5, 6, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_6, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 6, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 4, 11, 0, 0, 0, 0, 2, 0, 2, 3, 0, 7, 0, 0] [1, 5, 6, 8, 10, 15] [0, 2, 3, 4, 7, 9, 11, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, hw2, a7_0, a9_2, a11_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 6, 0, 0, 0, 0, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 14, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 6, 8, 10, 15] [0, 2, 3, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_14, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 11, 0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0] [9, 7, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 11, 12] [0, 1, 6, 7, 9, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a6_15, a7_0, a9_1, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_1, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 11, 0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0] [9, 9, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 11, 12] [0, 1, 6, 7, 9, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a6_15, a7_0, a9_1, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 12, 0, 5, 0, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [9, 0, 13, 0, 11, 0, 0, 0, 0, 2, 0, 2, 0, 4, 7, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15] [0, 2, 4, 7, 9, 11, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, hw2, a7_0, a9_2, a11_2, a13_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 5, 0, 6, 15, 0, 1, 0, 1, 0, 0, 3, 0, 8, 0] [9, 0, 12, 0, 11, 0, 0, 0, 0, 2, 0, 2, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15] [0, 2, 4, 7, 9, 11, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_5, a5_6, a6_15, a8_1, a10_1, a13_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a11_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 11, 0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0] [9, 14, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 11, 12] [0, 1, 6, 7, 9, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a6_15, a7_0, a9_1, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 6, 16, 0, 0, 2, 0, 0, 3, 0, 6, 0, 7] [1, 8, 10, 15] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_16, a7_0, a9_2, a12_3, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 8] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 16] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_1, a10_1, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 12, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 13, 0, 0, 0, 0, 2, 0, 0, 4, 4, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a13_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 14, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 16, 0, 1, 0, 1, 3, 0, 0, 0, 0, 8] [9, 0, 12, 0, 15, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 7, 0] [1, 3, 5, 6, 8, 10, 11, 16] [0, 2, 4, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_16, a8_1, a10_1, a11_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 16, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 7] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, a16_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    exact fin [0, 11, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 10, 11] [0, 2, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [9, 10] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw1, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 4, 0, 0, 0, 8, 0] [9, 0, 12, 2, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 6, 15, 0, 1, 0, 1, 5, 0, 0, 0, 8, 0] [9, 0, 12, 2, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 5, 6, 8, 10, 11, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 15, 0, 1, 0, 1, 6, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 14, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 6, 8, 10, 11, 15] [0, 2, 3, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_14, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 7, 0, 0, 6, 7, 0] [2, 3, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw1, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 8, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 9, 0, 0, 6, 7, 0] [2, 3, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw1, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 12, 4, 0, 0, 8, 0] [9, 0, 13, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 12, 15] [0, 2, 3, 7, 9, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, hw1, a7_0, a9_2, a13_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 13, 0, 4, 0, 8, 0] [9, 0, 12, 2, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 13, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a13_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 14, 0, 0, 6, 7, 0] [2, 3, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw1, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 15, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 6, 16, 0, 0, 2, 0, 0, 3, 0, 6, 0, 7] [1, 8, 10, 11, 15] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_16, a7_0, a9_2, a12_3, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 16, 0, 0, 0, 0, 8] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11, 16] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw1, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 4, 0, 0, 0, 8, 0] [9, 0, 12, 2, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 6, 15, 0, 1, 0, 1, 5, 0, 0, 0, 8, 0] [9, 0, 12, 2, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 5, 6, 8, 10, 11, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 15, 0, 1, 0, 1, 6, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 14, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 6, 8, 10, 11, 15] [0, 2, 3, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_14, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 7, 0, 0, 6, 7, 0] [2, 3, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw1, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 8, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 9, 0, 0, 0, 0, 0] [2, 0, 12, 4, 5, 6, 15, 0, 0, 0, 0, 0, 3, 0, 6, 7, 0] [1, 9, 10, 11] [0, 2, 3, 4, 5, 6, 7, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a9_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 12, 4, 0, 0, 8, 0] [9, 0, 13, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 12, 15] [0, 2, 3, 7, 9, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, hw1, a7_0, a9_2, a13_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 13, 0, 4, 0, 8, 0] [9, 0, 12, 2, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 13, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a13_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 2, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 14, 0, 0, 6, 7, 0] [2, 3, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw1, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 15, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 6, 16, 0, 0, 2, 0, 0, 3, 0, 6, 0, 7] [1, 8, 10, 11, 15] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_16, a7_0, a9_2, a12_3, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 16, 0, 0, 0, 0, 8] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11, 16] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 0, 6, 0, 15, 0, 1, 0, 1, 0, 4, 0, 0, 8, 0] [3, 0, 0, 5, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 4, 6, 8, 10, 12, 15] [0, 3, 5, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a4_6, a6_15, a8_1, a10_1, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_5, a5_14, a7_0, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 2, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 10, 12] [0, 4, 5, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 6, 0, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [5, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 6, 8, 10, 12, 15] [0, 5, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_14, a7_0, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 2, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_0, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 2, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 2, 12, 0, 6, 0, 15, 0, 1, 0, 1, 0, 4, 0, 0, 8, 0] [11, 0, 0, 5, 0, 14, 0, 0, 0, 0, 0, 3, 0, 0, 7, 0, 0] [1, 2, 4, 6, 8, 10, 12, 15] [0, 3, 5, 7, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a4_6, a6_15, a8_1, a10_1, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_5, a5_14, a7_0, a11_3, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 13, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0] [12, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 6, 7, 0] [1, 2, 3, 10, 13] [0, 4, 5, 6, 7, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_13, hw1, a10_1, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_15, a7_0, a12_4, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 2, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [13, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 4, 6, 7, 0] [1, 2, 3, 10, 12] [0, 4, 5, 6, 7, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_15, a7_0, a13_4, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_0, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 5, 6, 16, 0, 1, 0, 1, 0, 3, 0, 0, 0, 8] [15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 16] [0, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_16, a8_1, a10_1, a12_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_0, a14_7, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_0, a14_7, a16_7, by simp⟩) (by decide)
  · exact absurd rfl hne
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    exact fin [0, 11, 0, 6, 0, 0, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 5, 14, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 6, 8, 10, 11, 15] [0, 2, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_14, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [0, 1] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 11, 0, 7, 0, 0, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 0, 2, 0, 0, 0, 4, 0, 6, 8, 0] [0, 1, 3, 7, 9, 10, 11] [2, 4, 5, 6, 8, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a7_0, a9_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, hw3, a12_4, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 15, 8, 3, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 4, 10, 12] [3, 5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw2, a10_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_5, a5_6, a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 7, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 4, 0, 0, 0, 0, 0, 6, 8, 0] [0, 1, 2, 3, 7, 9, 10, 12] [4, 5, 6, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw1, a7_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, hw3, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 6, 15, 8, 5, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 6, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 7, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [10, 11, 0, 7, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 0, 9, 2, 0, 0, 4, 0, 6, 8, 0] [0, 1, 3, 7, 10, 11] [2, 4, 5, 6, 8, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_10, a1_11, hw1, a7_0, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, hw3, a9_2, a12_4, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 5, 6, 15, 0, 10, 0, 2, 0, 4, 0, 0, 8, 0] [9, 11, 0, 7, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 7, 0, 0] [2, 4, 5, 6, 8, 10, 12, 15] [0, 1, 3, 7, 9, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, hw3, a10_2, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a7_0, a9_1, a11_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 15, 8, 11, 0, 0, 3, 0, 0, 6, 7, 0] [1, 2, 4, 10, 12] [3, 5, 6, 7, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw2, a10_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_5, a5_6, a6_15, a7_8, hw3, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 13, 7, 0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 12, 0, 0, 0, 4, 0, 6, 8, 0] [0, 1, 2, 3, 7, 9, 10, 13] [4, 5, 6, 8, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_13, hw1, a7_0, a9_1, a10_1, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, hw3, a12_4, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 7, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 13, 0, 0, 0, 0, 4, 6, 8, 0] [0, 1, 2, 3, 7, 9, 10, 12] [4, 5, 6, 8, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw1, a7_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, hw3, a13_4, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 14, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 15, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 16, 0, 0, 0, 0, 0, 6, 7, 7] [1, 2, 3, 4, 10, 12] [6, 7, 8, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw2, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw3, a14_6, a15_7, a16_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 2, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 4, 0, 0, 0, 8, 0] [9, 0, 12, 7, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 6, 15, 0, 1, 0, 1, 5, 0, 0, 0, 8, 0] [9, 0, 12, 4, 3, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 5, 6, 8, 10, 11, 15] [0, 2, 3, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, hw2, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 15, 0, 1, 0, 1, 6, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 14, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 6, 8, 10, 11, 15] [0, 2, 3, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_14, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 7, 0, 0, 6, 7, 0] [2, 3, 4, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 8, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 9, 0, 0, 6, 7, 0] [2, 3, 4, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 12, 4, 0, 0, 8, 0] [9, 0, 13, 7, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 12, 15] [0, 2, 3, 7, 9, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, hw1, a7_0, a9_2, a13_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 13, 0, 4, 0, 8, 0] [9, 0, 12, 7, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 13, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a13_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0] [9, 11, 0, 0, 0, 0, 15, 0, 0, 1, 0, 14, 0, 0, 6, 7, 0] [2, 3, 4, 10, 12] [0, 1, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a6_15, a7_0, a9_1, hw3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 15, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 6, 16, 0, 0, 2, 0, 0, 3, 0, 6, 0, 7] [1, 8, 10, 11, 15] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_16, a7_0, a9_2, a12_3, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 16, 0, 0, 0, 0, 8] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11, 16] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 7, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 16 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 11, 0, 7, 0, 0, 0, 8, 1, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 16, 0] [1, 3, 7, 8, 10, 11] [0, 2, 4, 5, 6, 9, 12, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a7_8, a8_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_6, a6_15, a9_2, a12_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 6, 15, 0, 0, 0, 1, 3, 0, 0, 0, 16, 1] [9, 0, 12, 0, 8, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 10, 11, 15, 16] [0, 2, 4, 7, 8, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a10_1, a11_3, a15_16, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a8_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 11, 0, 7, 0, 0, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 6, 16, 2] [0, 1, 3, 7, 9, 10, 11] [2, 4, 5, 6, 12, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a7_0, a9_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a12_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 0, 8, 0, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 3] [0, 1, 2, 4, 8, 9, 10, 12] [3, 5, 6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw2, a8_0, a9_1, a10_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_5, a5_6, a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 7, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 4] [0, 1, 2, 3, 7, 9, 10, 12] [4, 5, 6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw1, a7_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 4, 8, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 5] [0, 1, 2, 3, 4, 8, 9, 10, 12] [5, 6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, a3_4, hw2, a8_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 4, 8, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 6] [0, 1, 2, 3, 4, 8, 9, 10, 12] [6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, a3_4, hw2, a8_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [10, 11, 0, 7, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 16, 9] [0, 1, 3, 7, 10, 11] [2, 4, 5, 6, 9, 12, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_10, a1_11, hw1, a7_0, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a9_2, a12_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 6, 15, 0, 0, 0, 1, 3, 0, 0, 0, 16, 10] [9, 0, 12, 0, 8, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 10, 11, 15, 16] [0, 2, 4, 7, 8, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a10_1, a11_3, a15_16, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a8_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 0, 8, 0, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 15, 0, 0, 0, 0, 3, 0, 0, 6, 16, 11] [0, 1, 2, 4, 8, 9, 10, 12] [3, 5, 6, 11, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw2, a8_0, a9_1, a10_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_5, a5_6, a6_15, a11_3, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 13, 7, 0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 6, 16, 12] [0, 1, 2, 3, 7, 9, 10, 13] [4, 5, 6, 12, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_13, hw1, a7_0, a9_1, a10_1, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a12_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 7, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 4, 6, 16, 13] [0, 1, 2, 3, 7, 9, 10, 12] [4, 5, 6, 13, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, hw1, a7_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a13_4, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 4, 8, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 14] [0, 1, 2, 3, 4, 8, 9, 10, 12] [6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, a3_4, hw2, a8_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 2, 12, 4, 8, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 16, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12] [6, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_2, a2_12, a3_4, hw2, a8_0, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a14_6, a15_16, hw3, by simp⟩) (by decide)
      · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 9, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 12, 0, 10, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0] [9, 11, 0, 5, 0, 6, 15, 0, 0, 1, 0, 3, 0, 0, 6, 7, 0] [2, 4, 10, 12] [0, 1, 3, 5, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, hw2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a3_5, a5_6, a6_15, a7_0, a9_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 11, 0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0] [9, 0, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 11, 12] [0, 1, 6, 7, 9, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a6_15, a7_0, a9_1, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 5, 0, 6, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 0, 11, 0, 0, 0, 0, 2, 0, 2, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 15] [0, 2, 4, 7, 9, 11, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_5, a5_6, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a11_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 4, 0, 0, 5, 6, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 7, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_6, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 6, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 4, 11, 0, 0, 0, 0, 2, 0, 2, 3, 0, 7, 0, 0] [1, 5, 6, 8, 10, 15] [0, 2, 3, 4, 7, 9, 11, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, hw2, a7_0, a9_2, a11_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 6, 0, 0, 0, 0, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 14, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 6, 8, 10, 15] [0, 2, 3, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_14, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 11, 0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0] [9, 7, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 11, 12] [0, 1, 6, 7, 9, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a6_15, a7_0, a9_1, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_1, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 11, 0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0] [9, 9, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 11, 12] [0, 1, 6, 7, 9, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a6_15, a7_0, a9_1, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 12, 0, 5, 0, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [9, 0, 13, 0, 11, 0, 0, 0, 0, 2, 0, 2, 0, 4, 7, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15] [0, 2, 4, 7, 9, 11, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, hw2, a7_0, a9_2, a11_2, a13_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 5, 0, 6, 15, 0, 1, 0, 1, 0, 0, 3, 0, 8, 0] [9, 0, 12, 0, 11, 0, 0, 0, 0, 2, 0, 2, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15] [0, 2, 4, 7, 9, 11, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_5, a5_6, a6_15, a8_1, a10_1, a13_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a11_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 11, 0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0] [9, 14, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 6, 7, 0] [2, 3, 4, 10, 11, 12] [0, 1, 6, 7, 9, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, hw2, a10_2, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a6_15, a7_0, a9_1, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 6, 16, 0, 0, 2, 0, 0, 3, 0, 6, 0, 7] [1, 8, 10, 15] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_16, a7_0, a9_2, a12_3, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 8] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 16] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_1, a10_1, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 12, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 13, 0, 0, 0, 0, 2, 0, 0, 4, 4, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a13_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 14, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 16, 0, 1, 0, 1, 3, 0, 0, 0, 0, 8] [9, 0, 12, 0, 15, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 7, 0] [1, 3, 5, 6, 8, 10, 11, 16] [0, 2, 4, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_16, a8_1, a10_1, a11_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 16, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 7] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw2, a7_0, a9_2, a12_4, a14_7, a16_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    exact fin [0, 11, 0, 8, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 8, 10, 11] [0, 2, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a8_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 8 (by norm_num) [0, 1] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw2
    interval_cases w
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 11, 0, 9, 0, 0, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 8, 2, 0, 0, 0, 4, 0, 6, 7, 0] [1, 3, 9, 10, 11] [2, 4, 5, 6, 7, 8, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a9_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a7_8, hw2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [9, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 4, 5, 6, 15, 8, 3, 0, 0, 0, 0, 0, 6, 7, 0] [0, 1, 9, 10, 11] [3, 4, 5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a9_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_15, a7_8, hw2, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 4, 0, 0, 0, 8, 0] [9, 0, 12, 9, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 6, 15, 0, 1, 0, 1, 5, 0, 0, 0, 8, 0] [9, 0, 12, 9, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 5, 6, 8, 10, 11, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a5_6, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 15, 0, 1, 0, 1, 6, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 14, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 6, 8, 10, 11, 15] [0, 2, 3, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a6_15, a8_1, a10_1, hw3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_14, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 7, 0, 0, 0, 0, 0] [0, 0, 0, 4, 5, 6, 15, 0, 3, 0, 0, 0, 0, 0, 6, 8, 0] [0, 1, 7, 9, 10, 11] [3, 4, 5, 6, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a7_0, a9_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_15, hw2, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 1, 8, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 9, 0, 0, 0, 0, 0] [0, 0, 0, 4, 5, 6, 15, 8, 3, 0, 0, 0, 0, 0, 6, 7, 0] [1, 9, 10, 11] [3, 4, 5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a9_1, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_15, a7_8, hw2, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10, 11] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 12, 4, 0, 0, 8, 0] [9, 0, 13, 9, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 12, 15] [0, 2, 3, 7, 9, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, hw1, a7_0, a9_2, a13_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 5, 6, 15, 0, 1, 0, 1, 13, 0, 4, 0, 8, 0] [9, 0, 12, 9, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 11, 13, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, a6_15, a8_1, a10_1, hw3, a13_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 5, 6, 15, 0, 3, 0, 2, 0, 3, 0, 0, 8, 0] [9, 11, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 0, 0, 7, 0, 0] [2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 1, 7, 9, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, a4_5, a5_6, a6_15, hw2, a10_2, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a7_0, a9_1, hw3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 15, 0, 0, 0, 7, 0] [0, 0, 0, 4, 5, 6, 16, 0, 3, 0, 0, 0, 0, 0, 6, 0, 8] [0, 1, 7, 9, 10, 11, 15] [3, 4, 5, 6, 8, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a7_0, a9_1, a10_1, hw3, a15_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_16, hw2, a14_6, a16_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 16, 0, 0, 0, 0, 7] [0, 0, 0, 4, 5, 6, 15, 0, 3, 0, 0, 0, 0, 0, 6, 8, 0] [0, 1, 7, 9, 10, 11, 16] [3, 4, 5, 6, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, a7_0, a9_1, a10_1, hw3, a16_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_15, hw2, a14_6, a15_8, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 8, 4, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [4, 5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a7_8, hw2, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 6, 15, 8, 5, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [5, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_15, a7_8, hw2, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 6, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw2, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 7, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw2, a14_6, a15_7, by simp⟩) (by decide)
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 0 (by norm_num) [9, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw3
      interval_cases w
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 6, 0, 15, 0, 9, 2, 2, 0, 4, 0, 0, 8, 0] [1, 11, 0, 5, 0, 14, 0, 0, 0, 0, 0, 3, 0, 0, 7, 0, 0] [2, 4, 6, 8, 9, 10, 12, 15] [0, 1, 3, 5, 7, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_6, a6_15, hw2, a9_2, a10_2, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a1_11, a3_5, a5_14, a7_0, a11_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 9, 0, 0, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0] [2, 0, 12, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 6, 7, 0] [1, 3, 9, 10, 11] [0, 2, 4, 5, 6, 7, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a9_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a2_12, a4_5, a5_6, a6_15, a7_0, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 0, 6, 0, 15, 0, 1, 0, 1, 0, 4, 0, 0, 8, 0] [3, 0, 0, 5, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 4, 6, 8, 10, 12, 15] [0, 3, 5, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a4_6, a6_15, a8_1, a10_1, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_5, a5_14, a7_0, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [0, 4, 5, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 6, 0, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [5, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 6, 8, 10, 12, 15] [0, 5, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_14, a7_0, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_0, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 12, 0, 6, 0, 15, 0, 1, 0, 1, 0, 4, 0, 0, 8, 0] [11, 0, 0, 5, 0, 14, 0, 0, 0, 0, 0, 3, 0, 0, 7, 0, 0] [1, 2, 4, 6, 8, 10, 12, 15] [0, 3, 5, 7, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a4_6, a6_15, a8_1, a10_1, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_5, a5_14, a7_0, a11_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 13, 9, 0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 0, 0, 0] [12, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 6, 7, 0] [1, 2, 3, 9, 10, 13] [0, 4, 5, 6, 7, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_13, hw1, a9_1, a10_1, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_6, a6_15, a7_0, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [13, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 4, 6, 7, 0] [1, 2, 3, 9, 10, 12] [0, 4, 5, 6, 7, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_6, a6_15, a7_0, a13_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_0, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 6, 16, 0, 1, 0, 1, 0, 3, 0, 0, 0, 8] [15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 16] [0, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_16, a8_1, a10_1, a12_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_0, a14_7, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_0, a14_7, a16_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 0, 12, 0, 5, 6, 15, 0, 10, 0, 2, 0, 4, 0, 0, 8, 0] [9, 11, 0, 9, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 7, 0, 0] [2, 4, 5, 6, 8, 10, 12, 15] [0, 1, 3, 7, 9, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, hw2, a10_2, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a7_0, a9_1, a11_3, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [0, 0, 12, 4, 5, 6, 15, 8, 11, 0, 0, 2, 3, 0, 6, 7, 0] [0, 1, 9, 10] [2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a9_1, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, a4_5, a5_6, a6_15, a7_8, hw2, a11_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 9, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 8, 11, 0, 0, 2, 4, 0, 6, 7, 0] [1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 11, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw1, a9_1, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a7_8, hw2, a11_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 4, 0, 0, 5, 6, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 9, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 4, 5, 6, 8, 10, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_6, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 6, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 9, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 5, 6, 8, 10, 15] [0, 2, 3, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw1, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 6, 0, 0, 0, 0, 15, 0, 1, 0, 1, 0, 0, 0, 0, 8, 0] [9, 0, 12, 4, 5, 14, 0, 0, 0, 2, 0, 0, 3, 0, 7, 0, 0] [1, 6, 8, 10, 15] [0, 2, 3, 4, 5, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_15, a8_1, a10_1, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_14, a7_0, a9_2, a12_3, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 7, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [0, 0, 12, 4, 5, 6, 15, 0, 11, 0, 0, 2, 3, 0, 6, 8, 0] [0, 1, 7, 9, 10] [2, 3, 4, 5, 6, 8, 11, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a7_0, a9_1, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, a4_5, a5_6, a6_15, hw2, a11_2, a12_3, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 8, 10] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_1, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 9, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [0, 0, 12, 4, 5, 6, 15, 8, 11, 0, 0, 2, 3, 0, 6, 7, 0] [1, 9, 10] [2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a9_1, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, a4_5, a5_6, a6_15, a7_8, hw2, a11_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] [9, 0, 12, 4, 5, 6, 15, 0, 0, 2, 0, 0, 3, 0, 6, 7, 0] [1, 10] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a3_4, a4_5, a5_6, a6_15, a7_0, a9_2, a12_3, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 12, 0, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 13, 0, 5, 6, 15, 8, 11, 0, 0, 2, 0, 4, 6, 7, 0] [1, 3, 9, 10, 12] [2, 4, 5, 6, 7, 8, 11, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_13, a4_5, a5_6, a6_15, a7_8, hw2, a11_2, a13_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 9, 0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 0, 0, 0] [0, 0, 12, 0, 5, 6, 15, 8, 11, 0, 0, 2, 4, 0, 6, 7, 0] [1, 3, 9, 10, 13] [2, 4, 5, 6, 7, 8, 11, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw1, a9_1, a10_1, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, a5_6, a6_15, a7_8, hw2, a11_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 4, 5, 6, 15, 0, 11, 0, 2, 2, 3, 0, 0, 8, 0] [9, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 7, 0, 0] [2, 3, 4, 5, 6, 8, 10, 11, 12, 15] [0, 1, 7, 9, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, a4_5, a5_6, a6_15, hw2, a10_2, a11_2, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a7_0, a9_1, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 15, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 7, 0] [0, 0, 12, 4, 5, 6, 16, 0, 11, 0, 0, 2, 3, 0, 6, 0, 8] [0, 1, 7, 9, 10, 15] [2, 3, 4, 5, 6, 8, 11, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a7_0, a9_1, a10_1, a15_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, a4_5, a5_6, a6_16, hw2, a11_2, a12_3, a14_6, a16_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [9, 16, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 7] [0, 0, 12, 4, 5, 6, 15, 0, 11, 0, 0, 2, 3, 0, 6, 8, 0] [0, 1, 7, 9, 10, 16] [2, 3, 4, 5, 6, 8, 11, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, hw3, a7_0, a9_1, a10_1, a16_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a3_4, a4_5, a5_6, a6_15, hw2, a11_2, a12_3, a14_6, a15_8, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 13, 9, 0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 8, 12, 0, 0, 0, 4, 0, 6, 7, 0] [1, 2, 3, 9, 10, 13] [4, 5, 6, 7, 8, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_13, hw1, a9_1, a10_1, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a7_8, hw2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 5, 6, 15, 8, 13, 0, 0, 0, 0, 4, 6, 7, 0] [1, 2, 3, 9, 10, 12] [4, 5, 6, 7, 8, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_15, a7_8, hw2, a13_4, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 14, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw2, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 15, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 9, 10, 12] [6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw2, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 9, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 8, 16, 0, 0, 0, 0, 0, 6, 7, 7] [1, 2, 3, 9, 10, 12] [6, 7, 8, 14, 15, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, hw1, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_15, a7_8, hw2, a14_6, a15_7, a16_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    exact fin [0, 11, 0, 10, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 10, 11] [0, 2, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    exact fin [0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 10, 11] [0, 2, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    exact fin [0, 11, 0, 12, 0, 0, 0, 0, 0, 0, 1, 3, 3, 0, 0, 0, 0] [9, 0, 13, 0, 5, 6, 15, 0, 0, 2, 0, 0, 0, 4, 6, 7, 0] [1, 3, 10, 11, 12] [0, 2, 4, 5, 6, 7, 9, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a10_1, a11_3, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, a4_5, a5_6, a6_15, a7_0, a9_2, a13_4, a14_6, a15_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    exact fin [0, 11, 0, 13, 0, 0, 0, 0, 0, 0, 1, 3, 0, 3, 0, 0, 0] [9, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 10, 11, 13] [0, 2, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a10_1, a11_3, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [9, 10] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 5, 0, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [0, 11, 0, 14, 0, 0, 15, 8, 1, 0, 0, 3, 0, 0, 6, 7, 0] [0, 2, 4, 5, 9, 10, 12] [1, 3, 6, 7, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, hw3, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a7_8, a8_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 1, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 5, 2, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0] [9, 11, 0, 14, 0, 0, 15, 0, 0, 1, 0, 3, 0, 0, 6, 7, 0] [2, 4, 5, 10, 12] [0, 1, 3, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, hw3, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a6_15, a7_0, a9_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 3, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 5, 4, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0] [9, 11, 0, 14, 0, 0, 15, 0, 0, 1, 0, 3, 0, 0, 6, 7, 0] [2, 4, 5, 10, 12] [0, 1, 3, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, hw3, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a6_15, a7_0, a9_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 5, 7, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [0, 11, 0, 14, 0, 0, 15, 0, 1, 0, 0, 3, 0, 0, 6, 8, 0] [0, 2, 4, 5, 7, 9, 10, 12] [1, 3, 6, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, hw3, a7_0, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a8_1, a11_3, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 8, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 8, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 5, 9, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [1, 11, 0, 14, 0, 0, 15, 0, 0, 0, 0, 3, 0, 0, 6, 7, 0] [2, 4, 5, 9, 10, 12] [0, 1, 3, 6, 7, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, hw3, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_11, hw1, a6_15, a7_0, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 10, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 11, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 12, 0, 0, 0, 0, 1, 3, 3, 0, 0, 0, 0] [9, 0, 13, 0, 6, 0, 15, 0, 0, 2, 0, 0, 0, 4, 6, 7, 0] [1, 3, 5, 10, 11, 12] [0, 2, 4, 6, 7, 9, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, a4_6, a6_15, a7_0, a9_2, a13_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 13, 0, 0, 0, 0, 1, 3, 0, 3, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11, 13] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 15, 0, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 6, 0, 16, 0, 0, 2, 0, 0, 4, 0, 6, 0, 7] [1, 3, 5, 8, 10, 11, 15] [0, 2, 4, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_16, a7_0, a9_2, a12_4, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 16, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 8] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 8, 10, 11, 16] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 5, 0, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [0, 11, 0, 14, 0, 0, 15, 8, 1, 0, 0, 3, 0, 0, 6, 7, 0] [0, 2, 4, 5, 9, 10, 12] [1, 3, 6, 7, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, hw3, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a7_8, a8_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 1, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 5, 2, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0] [9, 11, 0, 14, 0, 0, 15, 0, 0, 1, 0, 3, 0, 0, 6, 7, 0] [2, 4, 5, 10, 12] [0, 1, 3, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, hw3, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a6_15, a7_0, a9_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 3, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 5, 4, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0] [9, 11, 0, 14, 0, 0, 15, 0, 0, 1, 0, 3, 0, 0, 6, 7, 0] [2, 4, 5, 10, 12] [0, 1, 3, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, hw3, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a6_15, a7_0, a9_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 5, 7, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [0, 11, 0, 14, 0, 0, 15, 0, 1, 0, 0, 3, 0, 0, 6, 8, 0] [0, 2, 4, 5, 7, 9, 10, 12] [1, 3, 6, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, hw3, a7_0, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a8_1, a11_3, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 8, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 8, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 9, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0] [2, 0, 12, 0, 6, 0, 15, 0, 0, 0, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 9, 10, 11] [0, 2, 4, 6, 7, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a9_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_12, a4_6, a6_15, a7_0, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 10, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 11, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 12, 0, 0, 0, 0, 1, 3, 3, 0, 0, 0, 0] [9, 0, 13, 0, 6, 0, 15, 0, 0, 2, 0, 0, 0, 4, 6, 7, 0] [1, 3, 5, 10, 11, 12] [0, 2, 4, 6, 7, 9, 13, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_13, a4_6, a6_15, a7_0, a9_2, a13_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 13, 0, 0, 0, 0, 1, 3, 0, 3, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 10, 11, 13] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a10_1, a11_3, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 15, 0, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 6, 0, 16, 0, 0, 2, 0, 0, 4, 0, 6, 0, 7] [1, 3, 5, 8, 10, 11, 15] [0, 2, 4, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_16, a7_0, a9_2, a12_4, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 16, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 8] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 8, 10, 11, 16] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 0, 5, 6, 15, 0, 1, 0, 1, 0, 4, 0, 0, 8, 0] [3, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 4, 5, 6, 8, 10, 12, 15] [0, 3, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a4_5, a5_6, a6_15, a8_1, a10_1, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw1, a7_0, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 5, 0, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [0, 11, 0, 14, 0, 0, 15, 8, 1, 0, 0, 3, 0, 0, 6, 7, 0] [0, 2, 4, 5, 9, 10, 12] [1, 3, 6, 7, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, hw3, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a7_8, a8_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 1, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 10, 12] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 2, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 10, 12] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 3, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 10, 12] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 0, 12, 0, 5, 4, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0] [9, 11, 0, 14, 0, 0, 15, 0, 0, 1, 0, 3, 0, 0, 6, 7, 0] [2, 4, 5, 10, 12] [0, 1, 3, 6, 7, 9, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_12, a4_5, hw3, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a1_11, hw1, a6_15, a7_0, a9_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 5, 7, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [0, 11, 0, 14, 0, 0, 15, 0, 1, 0, 0, 3, 0, 0, 6, 8, 0] [0, 2, 4, 5, 7, 9, 10, 12] [1, 3, 6, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, hw3, a7_0, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a8_1, a11_3, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 8, 0, 0, 1, 0, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 8, 10, 12] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a8_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 9, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 9, 10, 12] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 10, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 10, 12] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 11, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 10, 11, 12] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a10_1, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 12, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 10, 12] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 13, 0, 0, 0, 0, 1, 0, 3, 3, 0, 0, 0] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 10, 12, 13] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a10_1, a12_3, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 15, 0, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [4, 0, 0, 0, 6, 0, 16, 0, 0, 0, 0, 0, 0, 0, 6, 0, 7] [1, 2, 3, 5, 8, 10, 12, 15] [0, 4, 6, 7, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_16, a7_0, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 5, 0, 16, 0, 0, 1, 0, 1, 0, 3, 0, 0, 0, 8] [4, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 5, 8, 10, 12, 16] [0, 4, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_5, hw3, a8_1, a10_1, a12_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_6, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 6, 0, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [5, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 6, 8, 10, 12, 15] [0, 5, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_14, a7_0, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw3, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 2, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 3, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 7, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw3, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 8, 0, 0, 0, 1, 0, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 8, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a8_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 9, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 9, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 10, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 11, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 11, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a10_1, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 12, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 13, 0, 0, 0, 0, 0, 1, 0, 3, 3, 0, 0, 0] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 10, 12, 13] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a10_1, a12_3, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 6, 15, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 14, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 11, 15] [0, 2, 4, 7, 9, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, a5_6, a6_15, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, hw3, a7_0, a9_2, a12_4, a14_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 15, 0, 0, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [6, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 6, 0, 7] [1, 2, 3, 4, 8, 10, 12, 15] [0, 6, 7, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_16, a7_0, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 16, 0, 0, 0, 1, 0, 1, 0, 3, 0, 0, 0, 8] [6, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 8, 10, 12, 16] [0, 6, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, hw3, a8_1, a10_1, a12_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a14_6, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_0, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 5, 0, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [0, 11, 0, 14, 0, 0, 15, 8, 1, 0, 0, 3, 0, 0, 6, 7, 0] [0, 2, 4, 5, 9, 10, 12] [1, 3, 6, 7, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, hw3, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a7_8, a8_1, a11_3, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 1, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 2, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 3, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 4, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 0, 12, 0, 5, 7, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0] [0, 11, 0, 14, 0, 0, 15, 0, 1, 0, 0, 3, 0, 0, 6, 8, 0] [0, 2, 4, 5, 7, 9, 10, 12] [1, 3, 6, 8, 11, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, hw3, a7_0, a9_2, a10_2, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a6_15, a8_1, a11_3, a14_6, a15_8, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 8, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 8, 10, 11] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 9, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 9, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a9_1, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 10, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 11, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 10, 11, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a10_1, a11_2, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 12, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 10, 12] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a10_1, a12_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 2, 12, 4, 5, 13, 0, 0, 0, 0, 1, 0, 3, 3, 0, 0, 0] [8, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0] [1, 2, 3, 4, 5, 10, 12, 13] [0, 6, 7, 8, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, hw3, a10_1, a12_3, a13_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_15, a7_0, a8_0, a14_6, a15_7, by simp⟩) (by decide)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 15, 0, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 6, 0, 16, 0, 0, 2, 0, 0, 4, 0, 6, 0, 7] [1, 3, 5, 8, 10, 11, 15] [0, 2, 4, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_16, a7_0, a9_2, a12_4, a14_6, a16_7, by simp⟩) (by decide)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 5, 0, 16, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 8] [9, 0, 12, 0, 6, 0, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 5, 8, 10, 11, 16] [0, 2, 4, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a3_5, hw3, a8_1, a10_1, a11_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 2, 12, 0, 5, 6, 15, 0, 1, 0, 1, 0, 4, 0, 0, 8, 0] [11, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 7, 0, 0] [1, 2, 4, 5, 6, 8, 10, 12, 15] [0, 3, 7, 11, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a4_5, a5_6, a6_15, a8_1, a10_1, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw1, a7_0, a11_3, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 13, 0, 5, 6, 15, 0, 1, 0, 1, 0, 0, 4, 0, 8, 0] [12, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 7, 0, 0] [1, 2, 4, 5, 6, 8, 10, 13, 15] [0, 3, 7, 12, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_13, a4_5, a5_6, a6_15, a8_1, a10_1, a13_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw1, a7_0, a12_3, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 0, 5, 6, 15, 0, 1, 0, 1, 0, 4, 0, 0, 8, 0] [13, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 0, 0] [1, 2, 4, 5, 6, 8, 10, 12, 15] [0, 3, 7, 13, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a4_5, a5_6, a6_15, a8_1, a10_1, a12_4, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw1, a7_0, a13_3, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_0, a14_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 5, 6, 16, 0, 1, 0, 1, 0, 3, 0, 0, 0, 8] [15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 16] [0, 7, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_16, a8_1, a10_1, a12_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_0, a14_7, a15_7, by simp⟩) (by decide)
    · clear hwN hne hlt
      exact fin [0, 2, 12, 4, 5, 6, 15, 0, 1, 0, 1, 0, 3, 0, 0, 8, 0] [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15] [0, 7, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_12, a3_4, a4_5, a5_6, a6_15, a8_1, a10_1, a12_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_0, a14_7, a16_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    exact fin [0, 11, 0, 15, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 8, 0] [9, 0, 12, 0, 5, 6, 16, 0, 0, 2, 0, 0, 4, 0, 6, 0, 7] [1, 3, 8, 10, 11, 15] [0, 2, 4, 5, 6, 7, 9, 12, 14, 16] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a8_1, a10_1, a11_3, a15_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_6, a6_16, a7_0, a9_2, a12_4, a14_6, a16_7, by simp⟩) (by decide)
  · clear hwN hne hlt
    exact fin [0, 11, 0, 16, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 8] [9, 0, 12, 0, 5, 6, 15, 0, 0, 2, 0, 0, 4, 0, 6, 7, 0] [1, 3, 8, 10, 11, 16] [0, 2, 4, 5, 6, 7, 9, 12, 14, 15] (by decide) (by decide) (by decide) (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw1, a8_1, a10_1, a11_3, a16_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_9, a2_12, a4_5, a5_6, a6_15, a7_0, a9_2, a12_4, a14_6, a15_7, by simp⟩) (by decide)
