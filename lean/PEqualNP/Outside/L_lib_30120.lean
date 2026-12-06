import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30120 : (
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 11], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [4, 5], [5, 12], [5, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 14 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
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
      (0 ∈ A ∧ 7 ∈ B ∧ (∀ v ∈ A, S.getD v 0 ∈ A) ∧ (∀ v ∈ B, T.getD v 0 ∈ B) ∧ (∀ x ∈ A, x ∉ B)) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B hc hmA hmB
    obtain ⟨h3, h5, hA, hB, hd⟩ := hc
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 0 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 7 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 0, fun i => (fun x => T.getD x 0)^[i] 7, rfl, rfl, ?_, ?_⟩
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
  have a1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by simp [N])
  have a2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have a2_4 : 4 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 4 (by simp [N])
  have a3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have a3_10 : 10 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 10 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_11 : 11 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 11 (by simp [N])
  have a5_0 : 0 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 0 (by simp [N])
  have a5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have a6_0 : 0 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 0 (by simp [N])
  have a6_13 : 13 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 13 (by simp [N])
  have a7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 1 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 2 (by simp [N])
  have a8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by simp [N])
  have a9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by simp [N])
  have a9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 2 (by simp [N])
  have a10_4 : 4 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 4 (by simp [N])
  have a10_5 : 5 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 5 (by simp [N])
  have a11_5 : 5 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 5 (by simp [N])
  have a11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 12 (by simp [N])
  have a12_5 : 5 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 5 (by simp [N])
  have a12_6 : 6 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 6 (by simp [N])
  have a13_0 : 0 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 0 (by simp [N])
  have a13_1 : 1 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 1 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 13 (by norm_num) [0, 1] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw1
  interval_cases w
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 0, 12, 6, 2] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [1, 0] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 3, 10, 0, 0, 0, 0, 0, 0, 5] [0, 4, 0, 0, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 3, 5, 10] [1, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 5, 0, 0, 0, 0] [0, 0, 3, 4, 11, 0, 13, 8, 2, 0, 0, 12, 6, 3] [0, 1, 5] [2, 3, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 6, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 7, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 8, 0, 0, 0, 0, 0, 1, 9, 1] [0, 2, 3, 4, 5] [1, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, a8_9, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1, 9] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 3, 4, 11, 0, 13, 8, 2, 0, 0, 12, 6, 3] [0, 1, 5, 10] [2, 3, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 11, 0, 0, 0, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 3, 4, 5] [1, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 12, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 3, 4, 5] [1, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 13, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, a13_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 2, 4, 0, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 3, 5, 10] [1, 2, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 2, 3, 10, 0, 1, 0, 1, 0, 0, 5] [0, 4, 6, 11, 12] [1, 2, 3, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, hw4, a7_1, a10_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 2, 0, 8, 2] [0, 1, 3, 10] [2, 4, 5, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 2, 3, 10, 0, 3, 0, 1, 0, 0, 5] [0, 4, 6, 11, 12] [1, 2, 3, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, hw4, a7_1, a10_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 4, 0, 8, 2] [0, 1, 3, 10] [2, 4, 5, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, hw4, a7_8, a8_2, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 7, 0, 8, 2] [0, 1, 3, 10] [2, 4, 5, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 8, 0, 8, 2] [0, 1, 3, 10] [2, 4, 5, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 9, 0, 8, 2, 2] [0, 1, 3, 10] [2, 4, 5, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, hw4, a7_8, a8_2, a9_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 2, 3, 10, 0, 10, 0, 1, 0, 0, 5] [0, 4, 6, 11, 12] [1, 2, 3, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, hw4, a7_1, a10_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 11, 0, 8, 2, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, hw4, a7_8, a8_2, a11_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 12, 0, 8, 2, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 7, 8, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, hw4, a7_8, a8_2, a12_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [4, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 2, 3, 10, 0, 13, 0, 1, 0, 0, 5, 0, 0, 1] [0, 4, 6, 11, 12] [1, 2, 3, 5, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, hw4, a7_1, a10_5, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 1] [0, 4, 5] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 4, 5] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 3] [0, 4, 5] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 4, 5] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw3, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 4, 5] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 4, 5] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 1, 9] [0, 4, 5] [1, 2, 3, 7, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a9_1, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 11, 12, 6, 1] [0, 4, 5] [1, 2, 3, 6, 7, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw3, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 12, 0, 6, 1] [0, 4, 5] [1, 2, 3, 6, 7, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw3, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 4, 5] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw3, a13_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [5, 0, 0, 0, 0, 0] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 1, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 2, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 3, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 4, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 7, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 8, 0, 1, 2] [0, 6] [1, 2, 3, 4, 5, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 9, 0, 1, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 10, 0, 1, 0, 0, 4] [0, 6] [1, 2, 3, 4, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a10_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 11, 0, 1, 0, 0, 0, 5] [0, 6] [1, 2, 3, 4, 5, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a11_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 12, 0, 1, 0, 0, 0, 0, 5] [0, 6] [1, 2, 3, 4, 5, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a12_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 13, 0, 1, 0, 0, 0, 0, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a13_1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 8] [1, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 9, 0] [0, 2, 1, 0, 0, 0, 0, 1] [0, 8, 9] [1, 2, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a7_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 3, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 4, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 5, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 6, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 7] [0, 1, 2] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 8] [0, 1, 2] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 10, 4, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 11, 0, 5, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 12, 0, 0, 5, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 13, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 5, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 5, 8] [1, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [8, 0, 4, 0, 11, 0, 0, 0, 2, 0, 0, 12, 0] [0, 3, 0, 10, 0, 6, 13, 1, 0, 0, 5, 0, 0, 1] [0, 2, 4, 8, 11, 12] [1, 3, 5, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_11, a8_2, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a5_6, a6_13, a7_1, a10_5, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 6, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 12, 1] [0, 2, 6, 8] [1, 3, 4, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 6, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 12, 3] [0, 2, 6, 8] [1, 3, 4, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 12, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 6, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 4, 12, 10] [0, 2, 6, 8] [1, 3, 4, 7, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a10_4, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 11] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [8, 0, 6, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 12, 13, 1] [0, 2, 6, 8] [1, 3, 4, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a11_12, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 7, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 8, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 9, 0, 0, 0, 0, 8, 2, 2] [0, 1, 3, 4, 5] [2, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, a9_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 10, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 5, 8, 10] [1, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 4 (by norm_num) [5, 11] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [8, 0, 4, 0, 0, 0, 0, 0, 2] [0, 3, 0, 10, 0, 6, 13, 1, 0, 0, 5, 0, 0, 1] [0, 2, 4, 8] [1, 3, 5, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, hw4, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a5_6, a6_13, a7_1, a10_5, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 1, 0, 0, 1] [0, 2, 5, 8, 11] [1, 3, 4, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 2, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 3, 0, 0, 1] [0, 2, 5, 8, 11] [1, 3, 4, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 6, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 5, 8, 11] [1, 3, 4, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 7, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 8, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 9, 0, 0, 8, 2, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, a9_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 10, 0, 0, 1, 0, 0, 4] [0, 2, 5, 8, 11] [1, 3, 4, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, a10_4, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 12, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 5, 8, 11] [1, 3, 4, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a6_13, a7_1, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 13, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 5, 8, 11] [1, 3, 4, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 11 (by norm_num) [5, 12] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [8, 0, 4, 0, 11, 0, 0, 0, 2, 0, 0, 0] [0, 3, 0, 10, 0, 6, 13, 1, 0, 0, 5, 0, 0, 1] [0, 2, 4, 8, 11] [1, 3, 5, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_11, a8_2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a5_6, a6_13, a7_1, a10_5, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 1] [0, 2, 5, 8, 12] [1, 3, 4, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 3] [0, 2, 5, 8, 12] [1, 3, 4, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 6, 0, 1] [0, 2, 5, 8, 12] [1, 3, 4, 6, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 4, 10] [0, 2, 5, 8, 12] [1, 3, 4, 7, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a10_4, hw4, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 13, 0, 1] [0, 2, 5, 8, 12] [1, 3, 4, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 6, 1, 1] [0, 2, 8, 13] [1, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 6, 3, 1] [0, 2, 8, 13] [1, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 6, 5, 1] [0, 2, 8, 13] [1, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 6, 10, 1, 0, 0, 4] [0, 2, 8, 13] [1, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, a7_1, a10_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 9] [1, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 0, 1] [0, 9] [1, 2, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a7_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 3, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 4, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 5, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 6, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 7] [0, 1, 2] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 8] [0, 1, 2] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 10, 4, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 11, 0, 5, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 12, 0, 0, 5, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 13, 0, 0, 0, 3] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 0, 5, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 5, 9] [1, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [9, 0, 4, 0, 11, 0, 0, 0, 0, 2, 0, 12, 0] [0, 3, 0, 10, 0, 6, 13, 1, 0, 0, 5, 0, 0, 1] [0, 2, 4, 9, 11, 12] [1, 3, 5, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_11, a9_2, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a5_6, a6_13, a7_1, a10_5, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 6, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 12, 1] [0, 2, 6, 9] [1, 3, 4, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 6, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 12, 3] [0, 2, 6, 9] [1, 3, 4, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 12, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 6, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 4, 12, 10] [0, 2, 6, 9] [1, 3, 4, 7, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a10_4, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 11] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [9, 0, 6, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 12, 13, 1] [0, 2, 6, 9] [1, 3, 4, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a11_12, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 7, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 8, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 9, 0, 0, 0, 0, 8, 2, 2] [0, 1, 3, 4, 5] [2, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, a9_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 10, 0, 0, 0, 0, 0, 0, 2, 5] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 5, 9, 10] [1, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 4 (by norm_num) [5, 11] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [9, 0, 4, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 10, 0, 6, 13, 1, 0, 0, 5, 0, 0, 1] [0, 2, 4, 9] [1, 3, 5, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, hw4, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a5_6, a6_13, a7_1, a10_5, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 11, 0, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 1, 0, 0, 1] [0, 2, 5, 9, 11] [1, 3, 4, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 2, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 11, 0, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 3, 0, 0, 1] [0, 2, 5, 9, 11] [1, 3, 4, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [9, 0, 11, 0, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 6, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 5, 9, 11] [1, 3, 4, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 7, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 8, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 9, 0, 0, 8, 2, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, a9_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 11, 0, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 10, 0, 0, 1, 0, 0, 4] [0, 2, 5, 9, 11] [1, 3, 4, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, a10_4, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [9, 0, 11, 0, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 12, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 5, 9, 11] [1, 3, 4, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a6_13, a7_1, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 11, 0, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 13, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 5, 9, 11] [1, 3, 4, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 11 (by norm_num) [5, 12] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [9, 0, 4, 0, 11, 0, 0, 0, 0, 2, 0, 0] [0, 3, 0, 10, 0, 6, 13, 1, 0, 0, 5, 0, 0, 1] [0, 2, 4, 9, 11] [1, 3, 5, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_11, a9_2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a5_6, a6_13, a7_1, a10_5, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 1] [0, 2, 5, 9, 12] [1, 3, 4, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 3] [0, 2, 5, 9, 12] [1, 3, 4, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 6, 0, 1] [0, 2, 5, 9, 12] [1, 3, 4, 6, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 4, 10] [0, 2, 5, 9, 12] [1, 3, 4, 7, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a10_4, hw4, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [9, 0, 12, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 13, 0, 1] [0, 2, 5, 9, 12] [1, 3, 4, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a9_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [9, 0, 13, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] [0, 3, 0, 4, 5, 6, 1, 1] [0, 2, 9, 13] [1, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a9_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 13, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] [0, 3, 0, 4, 5, 6, 3, 1] [0, 2, 9, 13] [1, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a9_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 13, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] [0, 3, 0, 4, 5, 6, 5, 1] [0, 2, 9, 13] [1, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a9_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 13, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] [0, 3, 0, 4, 5, 6, 10, 1, 0, 0, 4] [0, 2, 9, 13] [1, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a9_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, a7_1, a10_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      exact fin [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5, 10] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 0] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 4, 0, 0, 11, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 3, 10, 0, 6, 13, 8, 2, 0, 5, 0, 0, 3] [0, 1, 4, 11, 12] [2, 3, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a4_11, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_10, a5_6, a6_13, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 5, 0, 0, 0, 0] [0, 0, 3, 4, 11, 0, 13, 8, 2, 0, 0, 12, 6, 3] [0, 1, 5] [2, 3, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 6, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 5, 11] [1, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 7, 0, 0, 0, 0, 0, 1] [0, 5, 11] [1, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 8, 0, 0, 0, 0, 0, 1, 9, 1] [0, 5, 11] [1, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a7_1, a8_9, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 9, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1, 9] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 3, 4, 11, 0, 13, 8, 2, 0, 0, 12, 6, 3] [0, 1, 5, 10] [2, 3, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1, 11, 12] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1, 12] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 13, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 5, 11] [1, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [11, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 12, 3] [0, 2, 4, 0, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 3, 10, 11, 12] [1, 2, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 3] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 11] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 11] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 1, 9] [0, 5, 11] [1, 2, 3, 7, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a9_1, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [11, 0, 0, 10, 0, 0, 0, 0, 0, 0, 11, 12, 3] [0, 2, 4, 0, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 3, 10, 11, 12] [1, 2, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 12, 0, 3] [0, 5, 11] [1, 2, 3, 7, 10, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 12, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 3] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 11] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 11] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 1, 9] [0, 5, 11] [1, 2, 3, 7, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a9_1, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 12, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 12, 0, 6, 1] [0, 5, 11] [1, 2, 3, 6, 7, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 11] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, a10_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 0] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 4, 0, 0, 11, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 3, 10, 0, 6, 13, 8, 2, 0, 5, 0, 0, 3] [0, 1, 4, 11, 12] [2, 3, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a4_11, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_10, a5_6, a6_13, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 5, 0, 0, 0, 0] [0, 0, 3, 4, 11, 0, 13, 8, 2, 0, 0, 12, 6, 3] [0, 1, 5] [2, 3, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 6, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 5, 12] [1, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 7, 0, 0, 0, 0, 0, 1] [0, 5, 12] [1, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 8, 0, 0, 0, 0, 0, 1, 9, 1] [0, 5, 12] [1, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a7_1, a8_9, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 9, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1, 9] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 3, 4, 11, 0, 13, 8, 2, 0, 0, 12, 6, 3] [0, 1, 5, 10] [2, 3, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1, 11, 12] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 3] [0, 1, 12] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 13, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 5, 12] [1, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [12, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 4, 0, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 3, 10, 12] [1, 2, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 10, 0, 0, 0, 0, 0, 0, 3, 0, 3] [0, 2, 4, 0, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 3, 10, 12] [1, 2, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 12] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 12] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 1, 9] [0, 5, 12] [1, 2, 3, 7, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a9_1, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [12, 0, 0, 10, 0, 0, 0, 0, 0, 0, 11, 12, 3] [0, 2, 4, 0, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 3, 10, 11, 12] [1, 2, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 10, 0, 0, 0, 0, 0, 0, 12, 0, 3] [0, 2, 4, 0, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 3, 10, 12] [1, 2, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 12, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 3] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 12] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 12] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 1, 9] [0, 5, 12] [1, 2, 3, 7, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a9_1, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 12, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 11] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, a10_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, a10_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · simp at hwN
  · clear hwN hne hlt
    exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 0, 12, 6, 4] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [1, 0] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 3, 10, 0, 0, 0, 0, 0, 0, 5] [0, 4, 0, 0, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 3, 5, 10] [1, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 5, 0, 0, 0, 0] [0, 0, 3, 10, 0, 0, 0, 8, 2, 0, 2] [0, 1, 5] [2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_10, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 5, 0, 0, 0, 0] [0, 0, 3, 10, 0, 0, 0, 8, 2, 0, 7] [0, 1, 5] [2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_10, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 5, 0, 0, 0, 0] [0, 0, 3, 10, 0, 0, 0, 8, 2, 0, 8] [0, 1, 5] [2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_10, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 10, 0, 0, 13, 1, 0, 0, 11, 12, 6, 1] [0, 2, 4, 5] [1, 3, 6, 7, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a6_13, a7_1, hw4, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 10, 0, 0, 13, 1, 0, 0, 12, 0, 6, 1] [0, 2, 4, 5] [1, 3, 6, 7, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a6_13, a7_1, hw4, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 2, 4, 5] [1, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 6, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 7, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 8, 0, 0, 0, 0, 0, 1, 9, 1] [0, 2, 3, 4, 5] [1, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, a8_9, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 9] [2, 3, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 3 (by norm_num) [4, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 10, 0, 0, 5, 0, 0, 0, 0, 0, 4] [0, 0, 3, 2, 0, 0, 0, 8, 2] [0, 1, 4, 5, 10] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a4_5, a5_0, a10_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw4, a7_8, a8_2, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 3, 5, 0, 0] [0, 10, 0, 0, 11, 0, 13, 1, 0, 0, 4, 12, 6, 1] [0, 2, 3, 5] [1, 4, 6, 7, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, hw4, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_11, a6_13, a7_1, a10_4, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 6, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 10, 0, 0, 5, 0, 0, 0, 0, 0, 4] [0, 0, 3, 7, 0, 0, 0, 8, 2] [0, 1, 4, 5, 10] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a4_5, a5_0, a10_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 10, 0, 0, 5, 0, 0, 0, 0, 0, 4] [0, 0, 3, 8, 0, 0, 0, 8, 2] [0, 1, 4, 5, 10] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a4_5, a5_0, a10_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 11, 0, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 4, 5] [1, 3, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw4, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 12, 0, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 4, 5] [1, 3, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw4, a6_13, a7_1, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 4, 5] [1, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 11, 0, 0, 0, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 3, 4, 5] [1, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 12, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 3, 4, 5] [1, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 13, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, a13_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 2, 4, 0, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 3, 5, 10] [1, 2, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 4, 5] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 4, 5] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw3, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 4, 5] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 4, 5] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 11, 12, 6, 1] [0, 4, 5] [1, 2, 3, 6, 7, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw3, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 12, 0, 6, 1] [0, 4, 5] [1, 2, 3, 6, 7, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw3, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 4, 5] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw3, a13_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [5, 0, 0, 0, 0, 0] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 1, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 2, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 3, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 4, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 7, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 8, 0, 1, 2] [0, 6] [1, 2, 3, 4, 5, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 9, 0, 1, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 10, 0, 1, 0, 0, 4] [0, 6] [1, 2, 3, 4, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a10_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 11, 0, 1, 0, 0, 0, 5] [0, 6] [1, 2, 3, 4, 5, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a11_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 12, 0, 1, 0, 0, 0, 0, 5] [0, 6] [1, 2, 3, 4, 5, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a12_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 13, 0, 1, 0, 0, 0, 0, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a13_1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 8] [1, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 9, 0] [0, 2, 1, 0, 0, 0, 0, 1] [0, 8, 9] [1, 2, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a7_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 3, 0, 0, 0, 5] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 4, 0, 0, 0, 5] [0, 1, 2] [4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 6, 13, 8, 9, 5, 0, 0, 0, 5] [0, 1, 2] [5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 6, 13, 8, 9, 6, 0, 0, 0, 5] [0, 1, 2] [5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 7] [0, 1, 2] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 8] [0, 1, 2] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 10, 4, 0, 0, 5] [0, 1, 2] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 6, 13, 8, 9, 11, 0, 5, 0, 5] [0, 1, 2] [5, 6, 7, 8, 9, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 6, 13, 8, 9, 12, 0, 0, 5, 5] [0, 1, 2] [5, 6, 7, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 6, 13, 8, 9, 13, 0, 0, 0, 5] [0, 1, 2] [5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 5, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 5, 8] [1, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 0] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 3] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 4] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 1, 0, 12, 9] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 9, 11, 12] [2, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a9_1, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 4, 12, 10] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 10, 11, 12] [2, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a10_4, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 11] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [8, 0, 6, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 12, 13, 1] [0, 2, 6, 8] [1, 3, 4, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a11_12, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 7, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 8, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 9, 0, 0, 0, 0, 8, 2, 2] [0, 1, 3, 4, 5] [2, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, a9_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 10, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 5, 8, 10] [1, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 4 (by norm_num) [5, 11] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 0] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 0, 5, 0, 5] [0, 1, 3, 4] [2, 5, 6, 7, 8, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 1] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 0, 5, 0, 5] [0, 1, 3, 4] [2, 5, 6, 7, 8, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 2, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 3] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 0, 5, 0, 5] [0, 1, 3, 4] [2, 5, 6, 7, 8, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a11_5, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 6, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 5, 8, 11] [1, 3, 4, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 7, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 8, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 9, 0, 0, 0, 0, 1] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 0, 5, 0, 5] [0, 1, 3, 4, 9] [2, 5, 6, 7, 8, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 10, 0, 0, 0, 0, 0, 4] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 0, 5, 0, 5] [0, 1, 3, 4, 10] [2, 5, 6, 7, 8, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, a10_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a11_5, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 12, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 5, 8, 11] [1, 3, 4, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a6_13, a7_1, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 13, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 5, 8, 11] [1, 3, 4, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 11 (by norm_num) [5, 12] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 0] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 0, 0, 5, 5] [0, 1, 3, 4, 11] [2, 5, 6, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 1] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 0, 0, 5, 5] [0, 1, 3, 4, 11] [2, 5, 6, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 3] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 0, 0, 5, 5] [0, 1, 3, 4, 11] [2, 5, 6, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 4] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 0, 0, 5, 5] [0, 1, 3, 4, 11] [2, 5, 6, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a12_5, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 6, 0, 1] [0, 2, 5, 8, 12] [1, 3, 4, 6, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 1, 0, 9] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 0, 0, 5, 5] [0, 1, 3, 4, 9, 11] [2, 5, 6, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 4, 10] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 0, 0, 5, 5] [0, 1, 3, 4, 10, 11] [2, 5, 6, 7, 8, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a10_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a12_5, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 13, 0, 1] [0, 2, 5, 8, 12] [1, 3, 4, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 4, 0, 11, 0, 0, 0, 2, 0, 0, 12, 6] [0, 3, 0, 10, 0, 1, 0, 1, 0, 0, 5] [0, 2, 4, 6, 8, 11, 12] [1, 3, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_11, a6_0, a8_2, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, hw4, a7_1, a10_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 2, 0, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 4, 0, 11, 0, 0, 0, 2, 0, 0, 12, 6] [0, 3, 0, 10, 0, 3, 0, 1, 0, 0, 5] [0, 2, 4, 6, 8, 11, 12] [1, 3, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_11, a6_0, a8_2, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, hw4, a7_1, a10_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 4, 0, 1] [0, 2, 8, 13] [1, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 7, 0, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 8, 0, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 9, 0, 8, 2, 2, 0, 0, 0, 5] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, a9_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 10, 0, 8, 2, 0, 5, 0, 0, 5] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 11, 0, 1, 0, 0, 0, 5] [0, 2, 8, 13] [1, 3, 4, 5, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw4, a7_1, a11_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 12, 0, 1, 0, 0, 0, 0, 5] [0, 2, 8, 13] [1, 3, 4, 5, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw4, a7_1, a12_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 13, 0, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, hw1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 9] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [9, 0, 0, 10, 0, 0, 0, 0, 0, 3, 5] [0, 2, 4, 0, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 3, 5, 9, 10] [1, 2, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, a5_0, hw4, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 10, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 5, 6, 13, 8, 9, 4, 0, 0, 0, 5] [0, 1, 2, 3, 10] [4, 5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 10, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 6, 13, 8, 9, 5, 0, 0, 0, 5] [0, 1, 2, 3, 10] [5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 10, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 6, 13, 8, 9, 6, 0, 0, 0, 5] [0, 1, 2, 3, 10] [5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 4, 5, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 7] [0, 1, 2, 3, 4, 5] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 4, 5, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 8] [0, 1, 2, 3, 4, 5] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 10, 5] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5, 9, 10] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, hw4, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 10, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 6, 13, 8, 9, 11, 0, 5, 0, 5] [0, 1, 2, 3, 10] [5, 6, 7, 8, 9, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 10, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 6, 13, 8, 9, 12, 0, 0, 5, 5] [0, 1, 2, 3, 10] [5, 6, 7, 8, 9, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 10, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 6, 13, 8, 9, 13, 0, 0, 0, 5] [0, 1, 2, 3, 10] [5, 6, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_13, a7_8, a8_9, hw4, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 2, 4, 5, 9] [1, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a6_13, a7_1, hw3, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 10, 0, 0, 0, 1, 0, 0, 7] [0, 2, 4, 5, 9] [1, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a7_1, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 9] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 4, 0, 5, 0] [0, 0, 0, 10, 0, 0, 0, 8, 9, 3, 8] [0, 1, 2, 4, 5] [3, 7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_10, a7_8, a8_9, hw4, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 5, 0, 0, 0, 0, 4] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 4, 5, 9] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5, 9] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 6] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 6, 9] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 4, 5, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 7] [0, 1, 2, 3, 4, 5] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 4, 5, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 8] [0, 1, 2, 3, 4, 5] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 2, 3, 4, 5, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 10, 8] [0, 1, 2, 3, 4, 5] [7, 8, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 9, 11] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, hw4, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 9, 12] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, hw4, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 9, 13] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 10, 0, 0, 13, 1, 0, 0, 11, 12, 6, 1] [0, 2, 4, 5, 9] [1, 3, 6, 7, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a6_13, a7_1, hw3, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 10, 0, 0, 13, 1, 0, 0, 12, 0, 6, 1] [0, 2, 4, 5, 9] [1, 3, 6, 7, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a6_13, a7_1, hw3, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 2, 4, 5, 9] [1, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, a7_1, hw3, a13_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5, 10] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 11] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 11] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 11, 12, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 11, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 12, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 11] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 11] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 11, 12, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 11, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 12, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 12, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 11] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 11] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 11, 12, 10] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 11, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 12, 0, 10] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 11] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, a10_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 12] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 12] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 11, 12, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 11, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 12, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 12] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 12] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 11, 12, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 11, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 12, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 12, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 12] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 12] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 1, 9] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 9, 10] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 11, 12, 10] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 11, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 12, 0, 10] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 0, 0, 0, 5] [0, 1, 3, 10, 12] [2, 4, 5, 6, 7, 8, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 11] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, a10_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, a10_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · simp at hwN
  · clear hwN hne hlt
    exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 0, 12, 6, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
  · clear hwN hne hlt
    exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 0, 12, 6, 7] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
  · clear hwN hne hlt
    exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 0, 12, 6, 8] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
  · clear hwN hne hlt
    exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 13, 8, 2, 2, 0, 12, 6, 9] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a9_2, a11_12, a12_6, hw1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [1, 7] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [1, 0] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1] [2, 3, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 3, 10, 0, 0, 0, 0, 0, 0, 5] [0, 4, 0, 0, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 3, 5, 10] [1, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 5, 0, 0, 0, 0] [0, 0, 3, 4, 11, 0, 13, 8, 2, 0, 4, 12, 6, 10] [0, 1, 5] [2, 3, 4, 6, 7, 8, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_11, a6_13, a7_8, a8_2, a10_4, a11_12, a12_6, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 6, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 7, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 8, 0, 0, 0, 0, 0, 1, 9, 1] [0, 2, 3, 4, 5] [1, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, a8_9, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 9, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 3, 4, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 9] [2, 3, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 3 (by norm_num) [4, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 10, 0, 0, 5, 0, 0, 0, 0, 0, 4] [0, 0, 3, 2, 0, 0, 0, 8, 2] [0, 1, 4, 5, 10] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a4_5, a5_0, a10_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw4, a7_8, a8_2, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 5, 0, 0] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 4, 12, 6, 10] [0, 1, 3, 5] [2, 4, 6, 7, 8, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a10_4, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 6, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 10, 0, 0, 5, 0, 0, 0, 0, 0, 4] [0, 0, 3, 7, 0, 0, 0, 8, 2] [0, 1, 4, 5, 10] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a4_5, a5_0, a10_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 10, 0, 0, 5, 0, 0, 0, 0, 0, 4] [0, 0, 3, 8, 0, 0, 0, 8, 2] [0, 1, 4, 5, 10] [2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, hw3, a4_5, a5_0, a10_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 9] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 11, 0, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 4, 5] [1, 3, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw4, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 12, 0, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 4, 5] [1, 3, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw4, a6_13, a7_1, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 4, 0, 5, 0] [0, 3, 0, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 4, 5] [1, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 11, 0, 0, 0, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 3, 4, 5] [1, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 12, 0, 0, 0, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 3, 4, 5] [1, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_13, a7_1, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 4, 5, 0] [0, 13, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5] [1, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_1, a13_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 2, 4, 0, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 3, 5, 10] [1, 2, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [1, 3, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 2, 0, 0, 0, 1] [0, 4, 5] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 5, 0, 0] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 4, 12, 6, 10] [0, 1, 3, 5] [2, 4, 6, 7, 8, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw3, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a10_4, a11_12, a12_6, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 6, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 4, 5] [1, 2, 3, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 7, 0, 0, 0, 1] [0, 4, 5] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 4, 5] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 9] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw3, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 11, 0, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 4, 5] [1, 2, 3, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 12, 0, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 4, 5] [1, 2, 3, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a6_13, a7_1, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 0] [0, 2, 3, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 4, 5] [1, 2, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, a13_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [5, 0, 0, 0, 0, 0] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 1, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 2, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 3, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 4, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 7, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 8, 0, 1, 2] [0, 6] [1, 2, 3, 4, 5, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 9, 0, 1, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 10, 0, 1, 0, 0, 4] [0, 6] [1, 2, 3, 4, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a10_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 11, 0, 1, 0, 0, 0, 5] [0, 6] [1, 2, 3, 4, 5, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a11_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 12, 0, 1, 0, 0, 0, 0, 5] [0, 6] [1, 2, 3, 4, 5, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a12_5, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 13, 0, 1, 0, 0, 0, 0, 0, 1] [0, 6] [1, 2, 3, 4, 5, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, hw3, a7_1, a13_1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 8] [1, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [8, 0, 0, 0, 0, 0, 0, 0, 9, 0] [0, 2, 1, 0, 0, 0, 0, 1] [0, 8, 9] [1, 2, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a7_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 4, 5, 6, 13, 8, 9, 3, 4, 0, 0, 10] [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 4, 4, 0, 0, 10] [0, 1, 2] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 5, 4, 0, 0, 10] [0, 1, 2] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 6, 4, 0, 0, 10] [0, 1, 2] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 7] [0, 1, 2] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 8] [0, 1, 2] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 10, 4, 0, 0, 10] [0, 1, 2] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 11, 4, 5, 0, 10] [0, 1, 2] [4, 5, 6, 7, 8, 9, 10, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 12, 4, 0, 5, 10] [0, 1, 2] [4, 5, 6, 7, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 1] [0, 0, 0, 0, 5, 6, 13, 8, 9, 13, 4, 0, 0, 10] [0, 1, 2] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 5, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 5, 8] [1, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 0] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 3] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 4] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 1, 0, 12, 9] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 9, 11, 12] [2, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a9_1, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 6, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 4, 12, 10] [0, 2, 6, 8] [1, 3, 4, 7, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a10_4, a11_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 11] [0, 0, 6, 0, 0, 6, 13, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 11, 12] [2, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a11_12, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [8, 0, 6, 0, 0, 0, 0, 0, 2] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 12, 13, 1] [0, 2, 6, 8] [1, 3, 4, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a6_0, a8_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a11_12, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 7, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 8, 0, 0, 0, 0, 8, 2] [0, 1, 3, 4, 5] [2, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 4, 5, 0] [0, 0, 9, 0, 0, 0, 0, 8, 2, 2] [0, 1, 3, 4, 5] [2, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_2, a9_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 10, 0, 0, 0, 0, 0, 2, 0, 5] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 5, 8, 10] [1, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 4 (by norm_num) [5, 11] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 0] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 5, 5, 0, 10] [0, 1, 3, 4] [2, 5, 6, 7, 8, 10, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 1] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 5, 5, 0, 10] [0, 1, 3, 4] [2, 5, 6, 7, 8, 10, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 2, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 3] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 5, 5, 0, 10] [0, 1, 3, 4] [2, 5, 6, 7, 8, 10, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a11_5, hw1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 6, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 5, 8, 11] [1, 3, 4, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 7, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 8, 0, 0, 8, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, hw4, a7_8, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 9, 0, 0, 0, 0, 1] [0, 0, 11, 0, 0, 6, 13, 8, 2, 0, 5, 5, 0, 10] [0, 1, 3, 4, 9] [2, 5, 6, 7, 8, 10, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 10, 0, 0, 1, 0, 0, 4] [0, 2, 5, 8, 11] [1, 3, 4, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, a10_4, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 12, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 5, 8, 11] [1, 3, 4, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a6_13, a7_1, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 5] [0, 3, 0, 4, 13, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 5, 8, 11] [1, 3, 4, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 11 (by norm_num) [5, 12] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 0] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 5, 0, 5, 10] [0, 1, 3, 4, 11] [2, 5, 6, 7, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 1] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 5, 0, 5, 10] [0, 1, 3, 4, 11] [2, 5, 6, 7, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 3] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 5, 0, 5, 10] [0, 1, 3, 4, 11] [2, 5, 6, 7, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 4] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 5, 0, 5, 10] [0, 1, 3, 4, 11] [2, 5, 6, 7, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a12_5, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 13, 1, 0, 0, 0, 6, 0, 1] [0, 2, 5, 8, 12] [1, 3, 4, 6, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 1, 0, 9] [0, 0, 12, 0, 0, 6, 13, 8, 2, 0, 5, 0, 5, 10] [0, 1, 3, 4, 9, 11] [2, 5, 6, 7, 8, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a9_1, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_6, a6_13, a7_8, a8_2, a10_5, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 4, 10] [0, 2, 5, 8, 12] [1, 3, 4, 7, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, a10_4, hw4, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 12, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5] [0, 3, 0, 4, 11, 0, 0, 1, 0, 0, 0, 13, 0, 1] [0, 2, 5, 8, 12] [1, 3, 4, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a5_0, a8_2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_11, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [8, 0, 4, 0, 11, 0, 0, 0, 2, 0, 0, 12, 6] [0, 3, 0, 10, 0, 1, 0, 1, 0, 0, 5] [0, 2, 4, 6, 8, 11, 12] [1, 3, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_11, a6_0, a8_2, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, hw4, a7_1, a10_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 2, 0, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 4, 0, 11, 0, 0, 0, 2, 0, 0, 12, 6] [0, 3, 0, 10, 0, 3, 0, 1, 0, 0, 5] [0, 2, 4, 6, 8, 11, 12] [1, 3, 5, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_11, a6_0, a8_2, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_10, hw4, a7_1, a10_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 4, 0, 1] [0, 2, 8, 13] [1, 3, 4, 5, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 7, 0, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 8, 0, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 9, 0, 8, 2, 2, 5, 0, 0, 10] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, a9_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 10, 0, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, a10_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 11, 0, 1, 0, 0, 0, 5] [0, 2, 8, 13] [1, 3, 4, 5, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw4, a7_1, a11_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [8, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] [0, 3, 0, 4, 5, 12, 0, 1, 0, 0, 0, 0, 5] [0, 2, 8, 13] [1, 3, 4, 5, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a8_2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw4, a7_1, a12_5, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 4, 11, 0, 0, 0, 0, 0, 0, 12, 6] [0, 0, 13, 0, 0, 13, 0, 8, 2, 0, 5, 0, 0, 10] [0, 1, 3, 4, 6, 11, 12] [2, 5, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_4, a4_11, a6_0, a11_12, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, hw4, a7_8, a8_2, a10_5, hw1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [1, 3, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 2, 0, 0, 0, 1] [0, 9] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [9, 0, 0, 10, 0, 0, 0, 0, 0, 3, 5] [0, 2, 4, 0, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 3, 5, 9, 10] [1, 2, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_10, a5_0, hw4, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 5, 6, 13, 8, 9, 4, 4, 0, 0, 10] [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 5, 6, 13, 8, 9, 5, 4, 0, 0, 10] [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 5, 6, 13, 8, 9, 6, 4, 0, 0, 10] [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 0, 0, 0, 8, 9, 7] [0, 1, 2, 3] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 0, 0, 0, 8, 9, 8] [0, 1, 2, 3] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 5, 6, 13, 8, 9, 10, 4, 0, 0, 10] [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 5, 6, 13, 8, 9, 11, 4, 5, 0, 10] [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, a11_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 5, 6, 13, 8, 9, 12, 4, 0, 5, 10] [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, a12_5, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 2] [0, 0, 0, 0, 5, 6, 13, 8, 9, 13, 4, 0, 0, 10] [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_13, a7_8, a8_9, hw4, a10_4, hw1, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 5, 0, 0] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 4, 12, 6, 10] [0, 1, 3, 5] [2, 4, 6, 7, 8, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw3, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a10_4, a11_12, a12_6, hw1, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 6, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 2, 4, 5, 9] [1, 3, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw3, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 7, 0, 0, 0, 1] [0, 2, 4, 5, 9] [1, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 9 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 9] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 4, 0, 5, 0] [0, 0, 0, 8, 0, 0, 0, 8, 9, 3] [0, 1, 2, 4, 5] [3, 7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 5, 0, 0, 0, 0, 4] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 4, 5, 9] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5, 9] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 6] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 6, 9] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a6_0, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 4, 5, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 7] [0, 1, 2, 3, 4, 5] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 4, 5, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 8] [0, 1, 2, 3, 4, 5] [7, 8, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_2, a2_3, a3_4, a4_5, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 5, 0, 0, 0, 0, 10, 4] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 4, 5, 9, 10] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_0, hw4, a10_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 5] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 5, 9, 11] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, hw4, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 5] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 5, 9, 12] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, hw4, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 9, 13] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a7_1, a8_2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 9] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw3, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 11, 0, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 2, 4, 5, 9] [1, 3, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw3, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 12, 0, 0, 13, 1, 0, 0, 0, 0, 6, 1] [0, 2, 4, 5, 9] [1, 3, 6, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw3, a6_13, a7_1, a12_6, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 4, 0, 5, 0, 0, 0, 0, 2] [0, 3, 0, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 2, 4, 5, 9] [1, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a2_4, a4_5, a5_0, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw3, a7_1, a13_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 4, 11, 0, 13, 1, 0, 0, 0, 12, 6, 1] [0, 5, 10] [1, 2, 3, 4, 6, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_11, a6_13, a7_1, a11_12, a12_6, a13_1, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 3 (by norm_num) [4, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 2, 0, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 5, 0, 0] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 4, 12, 6, 10] [0, 1, 3, 5] [2, 4, 6, 7, 8, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a10_4, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 6, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 5, 11] [1, 2, 3, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 7, 0, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 5, 11] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 9] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 11, 12] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 12] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 3 (by norm_num) [4, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 2, 0, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 5, 0, 0] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 4, 12, 6, 10] [0, 1, 3, 5] [2, 4, 6, 7, 8, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a10_4, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 6, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 5, 11] [1, 2, 3, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 7, 0, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 5, 11] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 9] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 12, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 11, 12] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 12] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 12, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 3] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 11] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 11] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 11] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 1, 9] [0, 5, 11] [1, 2, 3, 7, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a9_1, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 12, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 12, 0, 6, 1] [0, 5, 11] [1, 2, 3, 6, 7, 10, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a12_6, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 11] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a11_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 11] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 11, 12, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a11_12, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, a10_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 3 (by norm_num) [4, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 2, 0, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 5, 0, 0] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 4, 12, 6, 10] [0, 1, 3, 5] [2, 4, 6, 7, 8, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a10_4, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 6, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 5, 12] [1, 2, 3, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 7, 0, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 5, 12] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 9] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 11, 12] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 12] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 2] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 3 (by norm_num) [4, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 3, 0, 0] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 2, 0, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 5, 0, 0] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 4, 12, 6, 10] [0, 1, 3, 5] [2, 4, 6, 7, 8, 10, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a5_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a10_4, a11_12, a12_6, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 6, 0, 0, 13, 1, 0, 0, 0, 0, 0, 1] [0, 5, 12] [1, 2, 3, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 7, 0, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 8, 0, 0, 0, 1, 2] [0, 5, 12] [1, 2, 3, 7, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, a8_2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 9] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a9_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 12, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 11, 12] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 3] [0, 0, 4, 0, 5, 6, 13, 8, 2, 0, 4, 0, 0, 10] [0, 1, 3, 12] [2, 4, 5, 6, 7, 8, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_5, a5_6, a6_13, a7_8, a8_2, a10_4, hw1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 13, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw4, a7_1, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 4] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 7] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 8] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 2, 0, 12, 9] [0, 1, 3, 5, 10] [2, 4, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a9_2, a11_12, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 10 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 2] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 3] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 13, 1, 0, 0, 6, 0, 0, 1] [0, 5, 12] [1, 2, 3, 6, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a6_13, a7_1, hw4, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 7] [0, 5, 12] [1, 2, 3, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 2, 0, 8] [0, 5, 12] [1, 2, 3, 7, 8, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a8_2, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 1, 9] [0, 5, 12] [1, 2, 3, 7, 9, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, a9_1, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 12, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 11, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, a11_12, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 10] [0, 2, 3, 4, 5, 6, 13, 1, 0, 0, 0, 0, 0, 1] [0, 10, 12] [1, 2, 3, 4, 5, 6, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_13, a7_1, a13_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 2, 3, 10, 0, 0, 0, 1, 0, 0, 13, 0, 0, 1] [0, 5, 12] [1, 2, 3, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_0, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_10, a7_1, hw4, a13_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 0, 8, 2, 0, 0, 12, 11] [0, 1, 3, 5, 10] [2, 4, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a7_8, a8_2, a11_12, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 12, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, hw3, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw4, a7_1, a10_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw4, a7_8, a8_2, a11_12, a12_6, by simp⟩)
        · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 1, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 2, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 3, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 4, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 5, 1] [0, 13] [1, 2, 3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 7, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 8, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 9, 8, 2, 2, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a9_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 5, 6, 10, 1, 0, 0, 4] [0, 13] [1, 2, 3, 4, 5, 6, 7, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a13_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a7_1, a10_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 11, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 12, 8, 2, 0, 0, 12, 6] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, hw3, a7_8, a8_2, a11_12, a12_6, by simp⟩)
      · simp at hwN
  · clear hwN hne hlt
    exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 0, 12, 6, 11] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
  · clear hwN hne hlt
    exact fin [1, 3, 0, 10, 0, 0, 0, 0, 0, 0, 5] [0, 0, 4, 0, 11, 0, 13, 8, 2, 0, 0, 12, 6, 12] [0, 1, 3, 5, 10] [2, 4, 6, 7, 8, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_1, a1_3, a3_10, a5_0, a10_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_11, a6_13, a7_8, a8_2, a11_12, a12_6, hw1, by simp⟩)
  · exact absurd rfl hne
