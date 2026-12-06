import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30030 : (
  let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [12, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 15 ∧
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
      (14 ∈ A ∧ 15 ∈ B ∧ (∀ v ∈ A, S.getD v 0 ∈ A) ∧ (∀ v ∈ B, T.getD v 0 ∈ B) ∧ (∀ x ∈ A, x ∉ B)) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 15 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B hc hmA hmB
    obtain ⟨h3, h5, hA, hB, hd⟩ := hc
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 14 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 15 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 14, fun i => (fun x => T.getD x 0)^[i] 15, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨hmA _ (iA i), hmB _ (iB i)⟩
    · intro i j h
      apply hd _ (iA i)
      simp only at h
      rw [h]
      exact iB j
  have a0_7 : 7 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 7 (by simp [N])
  have a0_8 : 8 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 8 (by simp [N])
  have a1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have a1_10 : 10 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 10 (by simp [N])
  have a2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have a2_11 : 11 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 11 (by simp [N])
  have a3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have a3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 5 (by simp [N])
  have a4_12 : 12 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 12 (by simp [N])
  have a4_13 : 13 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 13 (by simp [N])
  have a5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have a5_14 : 14 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 14 (by simp [N])
  have a6_0 : 0 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 0 (by simp [N])
  have a6_15 : 15 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 15 (by simp [N])
  have a7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 1 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 9 (by simp [N])
  have a8_1 : 1 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 1 (by simp [N])
  have a8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 2 (by simp [N])
  have a8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by simp [N])
  have a9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by simp [N])
  have a9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 2 (by simp [N])
  have a10_2 : 2 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 2 (by simp [N])
  have a10_3 : 3 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 3 (by simp [N])
  have a11_3 : 3 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 3 (by simp [N])
  have a11_4 : 4 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 4 (by simp [N])
  have a12_5 : 5 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 5 (by simp [N])
  have a12_6 : 6 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 6 (by simp [N])
  have a12_13 : 13 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 13 (by simp [N])
  have a13_5 : 5 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 5 (by simp [N])
  have a13_6 : 6 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 6 (by simp [N])
  have a14_0 : 0 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 0 (by simp [N])
  have a14_6 : 6 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 6 (by simp [N])
  have a15_0 : 0 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 0 (by simp [N])
  have a15_1 : 1 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 1 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 6 (by norm_num) [0, 15] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw1
  interval_cases w
  · simp at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 1, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 14] [1, 2, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a4_12, hw1, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 2, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 5, 0, 0, 0] [0, 10, 0, 4, 12, 0, 1, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 14, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 1] [0, 4, 5, 7, 8, 9, 12, 14] [1, 2, 6, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_14, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw1, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 7, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 8, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 2, 0, 9, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, a9_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 2, 10, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 10, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a10_2, hw3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 12, 5, 0, 0] [0, 10, 0, 4, 13, 0, 1, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 11, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, hw1, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 13, 0, 5, 0] [0, 10, 0, 4, 12, 0, 1, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 5, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 1] [0, 5, 7, 8, 9, 14] [1, 2, 3, 4, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw1, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 0, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 2, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 0, 0, 13, 3, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 4, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 7, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 8, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 2, 0, 4, 13, 9, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 9, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a9_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 2, 0, 13, 10, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a10_2, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 11, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 12, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 14, 0] [0, 10, 0, 5, 0, 6, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 0, 0, 13, 15, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a12_13, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 7, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 1, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 8, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 1, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a15_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 10, 3, 0, 0, 0, 0] [0, 2, 11, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 10, 14] [1, 2, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a10_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a4_12, hw1, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 11, 0, 3, 0, 0, 0] [0, 2, 4, 0, 12, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 11, 14] [1, 2, 4, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a11_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a4_12, hw1, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 5, 0, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 0, 1, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 14, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 7, 8, 9, 11, 12, 14] [1, 2, 6, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_14, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, hw1, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 7, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 8, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 8, 2, 2, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a9_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_2, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 12, 0, 0, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 4, 13, 0, 1, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, hw1, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 13, 0, 0, 14, 0, 8, 2, 0, 0, 0, 0, 5, 0] [0, 10, 0, 4, 12, 0, 1, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 14, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 1, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 12, 0, 0, 5, 0, 0] [0, 2, 3, 4, 13, 0, 1, 0, 0, 0, 0, 0, 0, 6, 0, 1] [0, 5, 7, 8, 9, 12, 14] [1, 2, 3, 4, 6, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_13, hw1, a13_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 13, 0, 0, 0, 5, 0] [0, 2, 3, 4, 12, 0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 1] [0, 5, 7, 8, 9, 13, 14] [1, 2, 3, 4, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw1, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 14, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 1, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 12, 6, 1, 0, 0, 0, 0, 0, 5, 0, 6] [7, 0, 0, 0, 0, 0, 0, 8, 9, 15, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 12, 14] [0, 7, 8, 9, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a15_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 2, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 12, 0, 2, 0, 0, 0, 0, 4, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 14] [1, 2, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a4_12, hw1, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 2, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 5, 0, 0, 0] [0, 10, 0, 4, 12, 0, 15, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a6_15, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 14, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 1] [0, 4, 5, 7, 8, 9, 12, 14] [1, 2, 6, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_14, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw1, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 7, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 8, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 2, 0, 9, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, a9_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 2, 10, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 10, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a10_2, hw3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 12, 5, 0, 0] [0, 10, 0, 4, 13, 0, 15, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 11, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, a6_15, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 13, 0, 5, 0] [0, 10, 0, 4, 12, 0, 15, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a6_15, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 5, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 1] [0, 5, 7, 8, 9, 14] [1, 2, 3, 4, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw1, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 11, 0, 12, 0, 2, 0, 0, 0, 0, 4, 6, 0, 6] [7, 10, 0, 5, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0] [2, 4, 6, 11, 12, 14] [0, 1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_11, a4_12, hw1, a11_4, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_10, a3_5, hw3, a7_1, a10_3, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 2, 0, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 5, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 4, 0, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 5, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw3, a12_5, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a7_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a8_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a9_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 11, 0, 0, 0, 0, 0, 3, 5, 0, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 5, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw3, a11_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a13_5, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 7, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 2, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 8, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 2, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a15_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 10, 3, 0, 0, 0, 0] [0, 2, 11, 0, 12, 0, 2, 0, 0, 0, 0, 4, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 10, 14] [1, 2, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a10_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a4_12, hw1, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 11, 0, 3, 0, 0, 0] [0, 2, 4, 0, 12, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 11, 14] [1, 2, 4, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a11_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a4_12, hw1, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 5, 0, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 0, 15, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a6_15, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 14, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 6, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 7, 8, 9, 11, 12, 14] [1, 2, 6, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_14, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, hw1, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 7, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 8, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 8, 2, 2, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a9_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_2, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 12, 0, 0, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 4, 13, 0, 15, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, a6_15, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 13, 0, 0, 14, 0, 8, 2, 0, 0, 0, 0, 5, 0] [0, 10, 0, 4, 12, 0, 15, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a6_15, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 14, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 12, 0, 0, 5, 0, 0] [0, 2, 3, 4, 13, 0, 2, 0, 0, 0, 0, 0, 0, 6, 0, 1] [0, 5, 7, 8, 9, 12, 14] [1, 2, 3, 4, 6, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_13, hw1, a13_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 13, 0, 0, 0, 5, 0] [0, 2, 3, 4, 12, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 1] [0, 5, 7, 8, 9, 13, 14] [1, 2, 3, 4, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw1, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 14, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 2, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 12, 6, 2, 0, 0, 0, 0, 0, 5, 0, 6] [7, 0, 0, 0, 0, 0, 0, 8, 9, 15, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 12, 14] [0, 7, 8, 9, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_12, a5_6, hw1, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a15_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 3, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 12, 6, 3, 0, 0, 0, 0, 0, 5, 0, 6] [7, 2, 11, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0] [3, 4, 5, 6, 12, 14] [0, 1, 2, 7, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_12, a5_6, hw1, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_11, a7_1, hw2, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 2, 0, 0, 0] [0, 10, 0, 4, 12, 6, 3, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 5, 0, 0, 0] [0, 10, 0, 4, 12, 0, 3, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 0, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 6, 0, 0, 0] [0, 10, 0, 4, 12, 0, 0, 0, 0, 0, 3, 0, 13, 1, 0, 1] [0, 2, 6, 7, 8, 11, 14] [1, 3, 4, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a10_3, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 2, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 6, 0, 0, 0] [0, 10, 0, 4, 12, 0, 0, 0, 0, 0, 3, 0, 13, 3, 0, 1] [0, 2, 6, 7, 8, 11, 14] [1, 3, 4, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a10_3, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 4, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 7, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 8, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 2, 0, 4, 13, 9, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 9, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a9_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 6, 0, 0, 0] [0, 10, 0, 4, 12, 0, 0, 0, 0, 0, 3, 0, 13, 10, 0, 1] [0, 2, 6, 7, 8, 11, 14] [1, 3, 4, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a10_3, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 11, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 12, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 14, 0] [0, 10, 0, 5, 0, 6, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 6, 0, 0, 0] [0, 10, 0, 4, 12, 0, 0, 0, 0, 0, 3, 0, 13, 15, 0, 1] [0, 2, 6, 7, 8, 11, 14] [1, 3, 4, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a10_3, a12_13, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 7, 0, 0, 0] [0, 10, 0, 4, 12, 6, 3, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 8, 0, 0, 0] [0, 10, 0, 4, 12, 6, 3, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 2, 0, 9, 0, 0, 0] [0, 10, 0, 4, 12, 6, 3, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, a9_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 12, 6, 3, 0, 0, 0, 0, 0, 5, 0, 6] [7, 2, 11, 0, 0, 0, 0, 1, 0, 0, 2, 10, 0, 0, 0, 0] [3, 4, 5, 6, 12, 14] [0, 1, 2, 7, 10, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_12, a5_6, hw1, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_11, a7_1, a10_2, hw2, a15_0, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 12, 5, 0, 0] [0, 10, 0, 4, 13, 0, 3, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 11, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, hw1, a10_3, a13_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 13, 0, 5, 0] [0, 10, 0, 4, 12, 0, 3, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 0] [0, 10, 0, 4, 12, 6, 3, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 12, 6, 3, 0, 0, 0, 0, 0, 5, 0, 6] [7, 2, 11, 0, 0, 0, 0, 1, 0, 0, 0, 15, 0, 0, 0, 0] [3, 4, 5, 6, 12, 14] [0, 1, 2, 7, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_12, a5_6, hw1, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_11, a7_1, hw2, a15_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 12, 0, 4, 0, 0, 0, 0, 0, 6, 0, 6] [7, 2, 3, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 6, 12, 14] [0, 1, 2, 3, 5, 7, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_12, hw1, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_5, hw2, a7_1, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 12, 0, 4, 0, 0, 0, 0, 0, 6, 0, 6] [7, 2, 3, 5, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 6, 12, 14] [0, 1, 2, 3, 5, 7, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_12, hw1, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_5, hw2, a7_1, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 4, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw2, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 12, 4, 4, 0, 0, 0, 0, 0, 5, 0, 6] [7, 2, 11, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0] [4, 5, 6, 12, 14] [0, 1, 2, 7, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_12, hw2, hw1, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_11, a7_1, hw3, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 2, 0, 0, 0] [0, 10, 0, 4, 12, 4, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw2, a10_3, a12_5, a15_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 5, 0, 0, 0] [0, 10, 0, 4, 12, 0, 4, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 6, 0, 0, 0] [0, 10, 0, 4, 12, 4, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 6, 7, 8, 11, 14] [1, 3, 4, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a6_0, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw2, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 7, 0, 0, 0] [0, 10, 0, 4, 12, 4, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw2, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 8, 0, 0, 0] [0, 10, 0, 4, 12, 4, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw2, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 2, 0, 9, 0, 0, 0] [0, 10, 0, 4, 12, 4, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 11, 14] [1, 3, 4, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, a9_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw2, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 12, 4, 4, 0, 0, 0, 0, 0, 5, 0, 6] [7, 2, 11, 0, 0, 0, 0, 1, 0, 0, 2, 10, 0, 0, 0, 0] [4, 5, 6, 12, 14] [0, 1, 2, 7, 10, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_12, hw2, hw1, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_11, a7_1, a10_2, hw3, a15_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 12, 5, 0, 0] [0, 10, 0, 4, 13, 0, 4, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 11, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, hw1, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 13, 0, 5, 0] [0, 10, 0, 4, 12, 0, 4, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 0] [0, 10, 0, 4, 12, 4, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw2, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 12, 4, 4, 0, 0, 0, 0, 0, 5, 0, 6] [7, 2, 11, 0, 0, 0, 0, 1, 0, 0, 0, 15, 0, 0, 0, 0] [4, 5, 6, 12, 14] [0, 1, 2, 7, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_12, hw2, hw1, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_11, a7_1, hw3, a15_0, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a7_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a8_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a9_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 12, 0, 4, 0, 0, 0, 0, 0, 6, 0, 6] [7, 2, 3, 5, 0, 11, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0] [4, 6, 12, 14] [0, 1, 2, 3, 5, 7, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_12, hw1, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_5, hw2, a7_1, a11_3, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a13_5, a15_1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 13 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 0, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 6] [7, 2, 3, 4, 12, 0, 0, 1, 0, 0, 0, 0, 13, 1, 0, 0] [5, 6, 14] [0, 1, 2, 3, 4, 7, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, a7_1, a12_13, hw2, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 2, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 6] [7, 2, 3, 4, 12, 0, 0, 1, 0, 0, 0, 0, 13, 3, 0, 0] [5, 6, 14] [0, 1, 2, 3, 4, 7, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, a7_1, a12_13, hw2, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 4, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 7, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 8, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 2, 0, 4, 13, 9, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 9, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a9_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 6] [7, 2, 3, 4, 12, 0, 0, 1, 0, 0, 2, 0, 13, 10, 0, 0] [5, 6, 14] [0, 1, 2, 3, 4, 7, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, a7_1, a10_2, a12_13, hw2, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 11, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 12, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 14, 0] [0, 10, 0, 5, 0, 6, 5, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 6] [7, 2, 3, 4, 12, 0, 0, 1, 0, 0, 0, 0, 13, 15, 0, 0] [5, 6, 14] [0, 1, 2, 3, 4, 7, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, a7_1, a12_13, hw2, a15_0, by simp⟩)
  · exact absurd rfl hne
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 12, 6, 7, 9, 0, 2, 0, 0, 5, 0, 6] [8, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 9, 12, 14] [0, 1, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_12, a5_6, hw1, a7_9, a9_2, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a1_10, a8_1, hw2, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw2, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 3, 5, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 12, 0, 15, 0, 0, 0, 4, 0, 6, 0, 0, 1] [0, 2, 3, 5, 7, 8, 14] [1, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_5, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a4_12, a6_15, hw2, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 3, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 2, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 14, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 6, 0, 0, 15, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 7, 8, 11, 12, 14] [1, 3, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_14, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a6_15, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 7, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 8, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 9, 0, 0, 0, 8, 2, 2, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 9, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a9_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 11, 0, 0, 0, 8, 2, 0, 0, 3, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 11, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a11_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 13, 14, 0, 8, 2, 0, 0, 4, 0, 5, 0] [0, 10, 0, 12, 0, 0, 15, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 4, 5, 7, 8, 11, 13, 14] [1, 3, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a5_14, a7_8, a8_2, a11_4, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a6_15, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 14, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 13, 0, 0, 15, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 4, 5, 7, 8, 11, 12, 14] [1, 3, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_14, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a6_15, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 14, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 15, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 15, 0, 0, 0, 6, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 7, 8, 12, 14] [1, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a6_15, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 3, 4, 12, 6, 0, 0, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 1, 0, 0, 7, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 14] [1, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_3, a3_4, a4_12, a5_6, a6_0, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a7_1, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 9, 0, 2, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14] [1, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_9, a9_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a8_1, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 1, 9, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a9_1, hw2, a15_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 3, 5, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 12, 0, 15, 0, 0, 0, 11, 4, 6, 0, 0, 1] [0, 2, 3, 5, 7, 8, 14] [1, 4, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_5, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a4_12, a6_15, hw2, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 13, 14, 0, 8, 2, 0, 0, 0, 0, 5, 0] [0, 10, 0, 0, 0, 0, 15, 0, 0, 0, 12, 0, 6, 0, 0, 1] [0, 2, 3, 4, 5, 7, 8, 13, 14] [1, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_13, a5_14, a7_8, a8_2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a6_15, hw2, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 15, 0, 0, 0, 13, 0, 0, 6, 0, 1] [0, 2, 3, 4, 5, 7, 8, 12, 14] [1, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a6_15, hw2, a13_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 7, 1, 0, 0, 14, 0, 0, 0, 6] [8, 0, 3, 4, 12, 0, 0, 0, 2, 0, 0, 0, 5, 0, 0, 0] [1, 6, 7, 10, 14] [0, 2, 3, 4, 5, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a7_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_3, a3_4, a4_12, hw3, a8_2, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 7, 1, 0, 0, 14, 0, 0, 0, 6] [8, 0, 3, 4, 12, 2, 0, 0, 2, 0, 0, 0, 5, 0, 0, 0] [1, 6, 7, 10, 14] [0, 2, 3, 4, 5, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a7_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_3, a3_4, a4_12, hw3, a8_2, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 7, 1, 0, 0, 14, 0, 0, 0, 6] [8, 0, 3, 4, 12, 4, 0, 0, 2, 0, 0, 0, 5, 0, 0, 0] [1, 6, 7, 10, 14] [0, 2, 3, 4, 5, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a7_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_3, a3_4, a4_12, hw3, a8_2, a12_5, a15_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a7_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a8_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a9_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 7, 1, 0, 0, 14, 0, 0, 0, 6] [8, 0, 3, 4, 12, 11, 0, 0, 2, 0, 0, 3, 5, 0, 0, 0] [1, 6, 7, 10, 14] [0, 2, 3, 4, 5, 8, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a7_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_3, a3_4, a4_12, hw3, a8_2, a11_3, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a13_5, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw2, a15_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 12, 6, 8, 0, 2, 0, 0, 0, 5, 0, 6] [7, 10, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 14] [0, 1, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_12, a5_6, hw1, a8_2, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_10, a7_1, hw2, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw2, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 3, 5, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 12, 0, 15, 0, 0, 0, 4, 0, 6, 0, 0, 1] [0, 2, 3, 5, 7, 8, 14] [1, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_5, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a4_12, a6_15, hw2, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 3, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 2, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 14, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 6, 0, 0, 15, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 7, 8, 11, 12, 14] [1, 3, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_14, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a6_15, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 7, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 8, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 9, 0, 0, 0, 8, 2, 2, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 9, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a9_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 11, 0, 0, 0, 8, 2, 0, 0, 3, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 11, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a11_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 13, 14, 0, 8, 2, 0, 0, 4, 0, 5, 0] [0, 10, 0, 12, 0, 0, 15, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 4, 5, 7, 8, 11, 13, 14] [1, 3, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a5_14, a7_8, a8_2, a11_4, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a6_15, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 14, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 13, 0, 0, 15, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 4, 5, 7, 8, 11, 12, 14] [1, 3, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_14, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a6_15, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 14, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 15, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 15, 0, 0, 0, 6, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 7, 8, 12, 14] [1, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a6_15, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 3, 4, 12, 6, 0, 0, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 1, 0, 0, 7, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 14] [1, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_3, a3_4, a4_12, a5_6, a6_0, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a7_1, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 9, 0, 2, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14] [1, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_9, a9_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a8_1, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 1, 9, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a9_1, hw2, a15_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 3, 5, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 12, 0, 15, 0, 0, 0, 11, 4, 6, 0, 0, 1] [0, 2, 3, 5, 7, 8, 14] [1, 4, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_5, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a4_12, a6_15, hw2, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 13, 14, 0, 8, 2, 0, 0, 0, 0, 5, 0] [0, 10, 0, 0, 0, 0, 15, 0, 0, 0, 12, 0, 6, 0, 0, 1] [0, 2, 3, 4, 5, 7, 8, 13, 14] [1, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_13, a5_14, a7_8, a8_2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a6_15, hw2, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 15, 0, 0, 0, 13, 0, 0, 6, 0, 1] [0, 2, 3, 4, 5, 7, 8, 12, 14] [1, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a6_15, hw2, a13_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 8, 0, 1, 0, 14, 0, 0, 0, 6] [7, 0, 3, 4, 12, 0, 0, 9, 0, 2, 0, 0, 5, 0, 0, 0] [1, 6, 8, 10, 14] [0, 2, 3, 4, 5, 7, 9, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a8_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, hw3, a7_9, a9_2, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 8, 0, 1, 0, 14, 0, 0, 0, 6] [7, 0, 3, 4, 12, 2, 0, 9, 0, 2, 0, 0, 5, 0, 0, 0] [1, 6, 8, 10, 14] [0, 2, 3, 4, 5, 7, 9, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a8_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, hw3, a7_9, a9_2, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 8, 0, 1, 0, 14, 0, 0, 0, 6] [7, 0, 3, 4, 12, 4, 0, 9, 0, 2, 0, 0, 5, 0, 0, 0] [1, 6, 8, 10, 14] [0, 2, 3, 4, 5, 7, 9, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a8_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, hw3, a7_9, a9_2, a12_5, a15_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a7_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a8_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a9_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 8, 0, 1, 0, 14, 0, 0, 0, 6] [7, 0, 3, 4, 12, 11, 0, 9, 0, 2, 0, 3, 5, 0, 0, 0] [1, 6, 8, 10, 14] [0, 2, 3, 4, 5, 7, 9, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a8_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, hw3, a7_9, a9_2, a11_3, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a13_5, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw2, a15_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 10 (by norm_num) [2, 3] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 12, 6, 9, 0, 0, 2, 0, 0, 5, 0, 6] [7, 10, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 9, 12, 14] [0, 1, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_12, a5_6, hw1, a9_2, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_10, a7_1, hw2, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw2, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 3, 5, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 12, 0, 9, 0, 0, 1, 4, 0, 6, 0, 0, 1] [0, 2, 3, 5, 7, 8, 14] [1, 4, 6, 9, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_5, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a4_12, hw1, a9_1, hw2, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 3, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 9, 0, 0, 1, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, hw1, a9_1, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 2, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 9, 0, 0, 1, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, hw1, a9_1, hw2, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 14, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 6, 0, 0, 9, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 7, 8, 11, 12, 14] [1, 3, 6, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_14, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, hw1, a9_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 7, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 9, 0, 0, 1, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, hw1, a9_1, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 8, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 9, 0, 0, 1, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, hw1, a9_1, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 9, 0, 0, 0, 8, 2, 2, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 15, 0, 0, 0, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 9, 14] [1, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a9_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, a6_15, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 11, 0, 0, 0, 8, 2, 0, 0, 3, 0, 0, 0] [0, 10, 0, 0, 0, 6, 9, 0, 0, 1, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 11, 14] [1, 5, 6, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a11_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, hw1, a9_1, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 13, 14, 0, 8, 2, 0, 0, 4, 0, 5, 0] [0, 10, 0, 12, 0, 0, 9, 0, 0, 1, 3, 0, 6, 0, 0, 1] [0, 2, 4, 5, 7, 8, 11, 13, 14] [1, 3, 6, 9, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a5_14, a7_8, a8_2, a11_4, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, hw1, a9_1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 14, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 13, 0, 0, 9, 0, 0, 1, 3, 0, 0, 6, 0, 1] [0, 2, 4, 5, 7, 8, 11, 12, 14] [1, 3, 6, 9, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_14, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, hw1, a9_1, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 3, 14, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 6, 9, 0, 0, 1, 5, 0, 0, 0, 0, 1] [0, 2, 3, 7, 8, 14] [1, 5, 6, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a5_6, hw1, a9_1, hw2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 6, 0, 8, 2, 0, 0, 4, 5, 0, 0] [0, 10, 0, 15, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 8, 11, 12, 14] [1, 3, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a5_6, a6_0, a7_8, a8_2, a11_4, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw3, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 9, 0, 0, 1, 6, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 7, 8, 12, 14] [1, 6, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a9_1, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 3, 4, 12, 6, 0, 0, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 1, 0, 0, 7, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 14] [1, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_3, a3_4, a4_12, a5_6, a6_0, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a7_1, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 9, 0, 2, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 9, 12, 14] [1, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_9, a9_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a8_1, hw2, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 1, 9, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a9_1, hw2, a15_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 3, 5, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 12, 0, 9, 0, 0, 1, 11, 4, 6, 0, 0, 1] [0, 2, 3, 5, 7, 8, 14] [1, 4, 6, 9, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_5, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a4_12, hw1, a9_1, hw2, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 13, 14, 0, 8, 2, 0, 0, 0, 0, 5, 0] [0, 10, 0, 0, 0, 0, 9, 0, 0, 1, 12, 0, 6, 0, 0, 1] [0, 2, 3, 4, 5, 7, 8, 13, 14] [1, 6, 9, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_13, a5_14, a7_8, a8_2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a9_1, hw2, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 9, 0, 0, 1, 13, 0, 0, 6, 0, 1] [0, 2, 3, 4, 5, 7, 8, 12, 14] [1, 6, 9, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a9_1, hw2, a13_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 9, 0, 0, 1, 14, 0, 0, 0, 6] [7, 0, 3, 4, 12, 0, 0, 8, 2, 0, 0, 0, 5, 0, 0, 0] [1, 6, 9, 10, 14] [0, 2, 3, 4, 5, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a9_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, hw3, a7_8, a8_2, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 9, 0, 0, 1, 14, 0, 0, 0, 6] [7, 0, 3, 4, 12, 2, 0, 8, 2, 0, 0, 0, 5, 0, 0, 0] [1, 6, 9, 10, 14] [0, 2, 3, 4, 5, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a9_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, hw3, a7_8, a8_2, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 9, 0, 0, 1, 14, 0, 0, 0, 6] [7, 0, 3, 4, 12, 4, 0, 8, 2, 0, 0, 0, 5, 0, 0, 0] [1, 6, 9, 10, 14] [0, 2, 3, 4, 5, 7, 8, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a9_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, hw3, a7_8, a8_2, a12_5, a15_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a7_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a8_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a9_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 10, 0, 0, 0, 0, 9, 0, 0, 1, 14, 0, 0, 0, 6] [7, 0, 3, 4, 12, 11, 0, 8, 2, 0, 0, 3, 5, 0, 0, 0] [1, 6, 9, 10, 14] [0, 2, 3, 4, 5, 7, 8, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw1, a9_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, hw3, a7_8, a8_2, a11_3, a12_5, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a13_5, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 3, 4, 12, 6, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 8, 12, 14] [1, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_3, a3_4, a4_12, a5_6, a6_0, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, hw2, a15_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 10, 0, 0, 0, 2, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a10_2, a12_5, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 12, 0, 10, 0, 0, 0, 2, 4, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 14] [1, 2, 4, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a4_12, hw1, a10_2, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 2, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 5, 0, 0, 0] [0, 10, 0, 4, 12, 0, 10, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 14, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 10, 0, 0, 0, 2, 6, 0, 0, 0, 1] [0, 4, 5, 7, 8, 9, 12, 14] [1, 2, 6, 10, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_14, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw1, a10_2, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 7, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 8, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 2, 0, 9, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, a9_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 2, 10, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 10, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a10_2, hw3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 12, 5, 0, 0] [0, 10, 0, 4, 13, 0, 10, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 11, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, hw1, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 13, 0, 5, 0] [0, 10, 0, 4, 12, 0, 10, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 5, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 10, 0, 0, 0, 2, 0, 6, 0, 0, 1] [0, 5, 7, 8, 9, 14] [1, 2, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw1, a10_2, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 0, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 2, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 0, 0, 13, 3, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 4, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 7, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 8, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 2, 0, 4, 13, 9, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 9, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a9_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 2, 0, 13, 10, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 10, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a10_2, a12_13, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 11, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 12, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 13, 14, 0] [0, 10, 0, 5, 0, 6, 10, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 7, 8, 11, 12, 13, 14] [1, 3, 5, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a7_8, a8_2, a11_4, a12_13, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, a5_6, hw1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 0, 0, 13, 15, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 12, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a12_13, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 7, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 10, 0, 0, 0, 2, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a10_2, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 8, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 10, 0, 0, 0, 2, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a10_2, a12_5, a15_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 10, 3, 0, 0, 0, 0] [0, 2, 11, 0, 12, 0, 15, 0, 0, 0, 0, 4, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 10, 14] [1, 2, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a10_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a4_12, a6_15, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 11, 0, 3, 0, 0, 0] [0, 2, 4, 0, 12, 0, 10, 0, 0, 0, 2, 0, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 11, 14] [1, 2, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a11_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a4_12, hw1, a10_2, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 5, 0, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 0, 10, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 14, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 6, 0, 0, 0, 10, 0, 0, 0, 2, 0, 0, 0, 0, 1] [0, 3, 4, 5, 7, 8, 9, 11, 12, 14] [1, 2, 6, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_14, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, hw1, a10_2, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 7, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 8, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 8, 2, 2, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a9_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_2, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 12, 0, 0, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 4, 13, 0, 10, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, hw1, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 13, 0, 0, 14, 0, 8, 2, 0, 0, 0, 0, 5, 0] [0, 10, 0, 4, 12, 0, 10, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 14, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 10, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 12, 0, 0, 5, 0, 0] [0, 2, 3, 4, 13, 0, 10, 0, 0, 0, 2, 0, 0, 6, 0, 1] [0, 5, 7, 8, 9, 12, 14] [1, 2, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_13, hw1, a10_2, a13_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 13, 0, 0, 0, 5, 0] [0, 2, 3, 4, 12, 0, 10, 0, 0, 0, 2, 0, 6, 0, 0, 1] [0, 5, 7, 8, 9, 13, 14] [1, 2, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw1, a10_2, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 14, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 10, 0, 0, 0, 2, 0, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a10_2, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 12, 6, 10, 0, 0, 0, 2, 0, 5, 0, 6] [7, 0, 0, 0, 0, 0, 0, 8, 9, 15, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 10, 12, 14] [0, 7, 8, 9, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_12, a5_6, hw1, a10_2, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a15_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 11, 0, 0, 0, 0, 3, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a11_3, a12_5, a15_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 3, 0, 0, 0, 0, 0] [0, 2, 11, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 14] [1, 2, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a4_12, hw1, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 2, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 5, 0, 0, 0] [0, 10, 0, 4, 12, 0, 15, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a6_15, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 14, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 11, 0, 0, 0, 0, 6, 0, 0, 0, 1] [0, 4, 5, 7, 8, 9, 12, 14] [1, 2, 6, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_14, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw1, hw3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 7, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 8, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 2, 0, 9, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 9, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, a9_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 2, 10, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 10, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a10_2, hw3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 12, 5, 0, 0] [0, 10, 0, 4, 13, 0, 15, 0, 0, 0, 3, 0, 0, 6, 0, 1] [0, 2, 5, 7, 8, 11, 12, 14] [1, 3, 4, 6, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, a6_15, a10_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 14, 0, 8, 2, 0, 0, 13, 0, 5, 0] [0, 10, 0, 4, 12, 0, 15, 0, 0, 0, 3, 0, 6, 0, 0, 1] [0, 2, 5, 7, 8, 11, 13, 14] [1, 3, 4, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a5_14, a7_8, a8_2, hw3, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a6_15, a10_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 0, 0, 0, 8, 2, 0, 0, 14, 0, 0, 0] [0, 10, 0, 4, 12, 6, 15, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 7, 8, 11, 14] [1, 3, 4, 5, 6, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a7_8, a8_2, hw3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, a6_15, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 12, 6, 0, 8, 9, 4, 0, 0, 5, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 1] [0, 4, 5, 6, 7, 8, 9, 12, 14] [1, 2, 11, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 5, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 11, 0, 0, 0, 0, 3, 6, 0, 0, 1] [0, 5, 7, 8, 9, 14] [1, 2, 3, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw1, a11_3, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6, 0, 6] [7, 2, 3, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 6, 11, 12, 14] [0, 1, 2, 3, 5, 7, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_12, hw1, a11_4, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_5, hw3, a7_1, a15_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 2, 0, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 5, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 4, 0, 0, 0, 0, 0, 0, 5, 0, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 5, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw3, a12_5, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a7_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a8_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a9_1, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 11, 0, 0, 0, 0, 0, 3, 5, 0, 0, 1] [0, 6, 7, 8, 9, 14] [1, 2, 3, 4, 5, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw3, a11_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a13_5, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw3, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 7, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 11, 0, 0, 0, 0, 3, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a11_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 8, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 11, 0, 0, 0, 0, 3, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a11_3, a12_5, a15_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 10, 3, 0, 0, 0, 0] [0, 2, 11, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 10, 14] [1, 2, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a10_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_11, a4_12, hw1, a11_4, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 11, 0, 0, 0, 3, 3, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a11_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a15_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 14, 0, 8, 9, 11, 0, 3, 0, 0, 0] [0, 2, 4, 0, 12, 0, 15, 0, 0, 0, 0, 0, 6, 0, 0, 1] [0, 3, 5, 7, 8, 9, 11, 14] [1, 2, 4, 6, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_14, a7_8, a8_9, hw2, a11_3, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a4_12, a6_15, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 5, 0, 0, 14, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 0, 11, 0, 0, 0, 3, 3, 6, 0, 0, 1] [0, 2, 5, 7, 8, 14] [1, 3, 4, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a11_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 14, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 6, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 7, 8, 9, 11, 12, 14] [1, 2, 6, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_14, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a6_15, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 7, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 11, 0, 0, 0, 3, 3, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a11_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 8, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 11, 0, 0, 0, 3, 3, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a11_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 8, 2, 2, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 11, 0, 0, 0, 3, 3, 5, 0, 0, 1] [0, 2, 7, 8, 9, 14] [1, 3, 4, 5, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a9_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a11_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_2, a15_1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 12, 0, 0, 14, 0, 8, 2, 0, 0, 0, 5, 0, 0] [0, 10, 0, 4, 13, 0, 11, 0, 0, 0, 3, 3, 0, 6, 0, 1] [0, 2, 5, 7, 8, 12, 14] [1, 3, 4, 6, 10, 11, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_13, hw1, a10_3, a11_3, a13_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 13, 0, 0, 14, 0, 8, 2, 0, 0, 0, 0, 5, 0] [0, 10, 0, 4, 12, 0, 11, 0, 0, 0, 3, 3, 6, 0, 0, 1] [0, 2, 5, 7, 8, 13, 14] [1, 3, 4, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a5_14, a7_8, a8_2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, hw1, a10_3, a11_3, a12_6, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 14, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0] [0, 10, 0, 4, 12, 6, 11, 0, 0, 0, 3, 3, 5, 0, 0, 1] [0, 2, 7, 8, 14] [1, 3, 4, 5, 6, 10, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw3, a7_8, a8_2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_4, a4_12, a5_6, hw1, a10_3, a11_3, a12_5, a15_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 12, 6, 0, 8, 9, 11, 0, 3, 5, 0, 0] [0, 2, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14] [1, 2, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_12, a5_6, a6_0, a7_8, a8_9, hw2, a11_3, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 12, 0, 0, 5, 0, 0] [0, 2, 3, 4, 13, 0, 11, 0, 0, 0, 0, 3, 0, 6, 0, 1] [0, 5, 7, 8, 9, 12, 14] [1, 2, 3, 4, 6, 11, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a12_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_13, hw1, a11_3, a13_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 14, 0, 8, 9, 13, 0, 0, 0, 5, 0] [0, 2, 3, 4, 12, 0, 11, 0, 0, 0, 0, 3, 6, 0, 0, 1] [0, 5, 7, 8, 9, 13, 14] [1, 2, 3, 4, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_14, a7_8, a8_9, hw2, a13_5, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, hw1, a11_3, a12_6, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 14, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 6, 11, 0, 0, 0, 0, 3, 5, 0, 0, 1] [0, 7, 8, 9, 14] [1, 2, 3, 4, 5, 6, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_12, a5_6, hw1, a11_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 12, 6, 11, 0, 0, 0, 0, 3, 5, 0, 6] [7, 0, 0, 0, 0, 0, 0, 8, 9, 15, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 11, 12, 14] [0, 7, 8, 9, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_12, a5_6, hw1, a11_3, a12_5, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, a8_9, hw2, a15_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6] [7, 2, 3, 4, 13, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0] [6, 12, 14] [0, 1, 2, 3, 4, 5, 7, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_13, hw2, a7_1, a13_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6] [7, 2, 3, 4, 13, 2, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0] [6, 12, 14] [0, 1, 2, 3, 4, 5, 7, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_13, hw2, a7_1, a13_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6] [7, 2, 3, 4, 13, 4, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0] [6, 12, 14] [0, 1, 2, 3, 4, 5, 7, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_13, hw2, a7_1, a13_5, a15_0, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a7_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a8_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a9_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6] [7, 2, 3, 4, 13, 11, 0, 1, 0, 0, 0, 3, 0, 5, 0, 0] [6, 12, 14] [0, 1, 2, 3, 4, 5, 7, 11, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a12_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_13, hw2, a7_1, a11_3, a13_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a13_5, a15_1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 6, 6] [7, 2, 3, 4, 12, 0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0] [6, 13, 14] [0, 1, 2, 3, 4, 5, 7, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a13_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, hw2, a7_1, a12_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 6, 6] [7, 2, 3, 4, 12, 2, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0] [6, 13, 14] [0, 1, 2, 3, 4, 5, 7, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a13_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, hw2, a7_1, a12_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 6, 6] [7, 2, 3, 4, 12, 4, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0] [6, 13, 14] [0, 1, 2, 3, 4, 5, 7, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a13_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, hw2, a7_1, a12_5, a15_0, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a7_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a8_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a9_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 6, 6] [7, 2, 3, 4, 12, 11, 0, 1, 0, 0, 0, 3, 5, 0, 0, 0] [6, 13, 14] [0, 1, 2, 3, 4, 5, 7, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a13_6, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, hw2, a7_1, a11_3, a12_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a13_5, a15_1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 5 (by norm_num) [6, 14] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 6] [7, 2, 3, 4, 12, 0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0] [6, 14] [0, 1, 2, 3, 4, 5, 7, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, hw2, a7_1, a12_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 6] [7, 2, 3, 4, 12, 2, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0] [6, 14] [0, 1, 2, 3, 4, 5, 7, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, hw2, a7_1, a12_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 6] [7, 2, 3, 4, 12, 4, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0] [6, 14] [0, 1, 2, 3, 4, 5, 7, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, hw2, a7_1, a12_5, a15_0, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [8, 0, 11, 0, 12, 0, 0, 0, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 7, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 8, 11, 12, 14] [1, 3, 5, 7, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_11, a4_12, a6_0, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a7_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 9, 0, 2, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 8, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 9, 11, 12, 14] [1, 3, 5, 8, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_9, a9_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a8_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 9, 0, 0, 0, 1, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 9, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a9_1, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 6] [7, 2, 3, 4, 12, 11, 0, 1, 0, 0, 0, 3, 5, 0, 0, 0] [6, 14] [0, 1, 2, 3, 4, 5, 7, 11, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a1_2, a2_3, a3_4, a4_12, hw2, a7_1, a11_3, a12_5, a15_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 13, 0, 0, 8, 2, 0, 0, 4, 0, 6, 0] [0, 10, 0, 5, 0, 12, 0, 0, 0, 0, 3, 0, 5, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 13, 14] [1, 3, 5, 10, 12, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_13, a6_0, a7_8, a8_2, a11_4, a13_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a12_5, a15_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 13, 0, 0, 0, 0, 3, 0, 0, 5, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 13, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a13_5, a15_1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 11, 0, 12, 0, 0, 8, 2, 0, 0, 4, 6, 0, 0] [0, 10, 0, 5, 0, 15, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] [0, 2, 4, 6, 7, 8, 11, 12, 14] [1, 3, 5, 10, 15] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_11, a4_12, a6_0, a7_8, a8_2, a11_4, a12_6, a14_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_10, a3_5, hw2, a10_3, a15_1, by simp⟩)
  · simp at hwN
