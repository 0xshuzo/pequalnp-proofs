import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29205 : (
  let N : List (List ℕ) := [[7, 8], [3, 11], [9, 10], [4, 5], [5, 12], [0, 6], [0, 2], [1, 2, 8], [1, 2], [1, 3, 10], [1, 3], [3, 4], [5, 6]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 13 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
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
      (0 ∈ A ∧ 1 ∈ B ∧ (∀ v ∈ A, S.getD v 0 ∈ A) ∧ (∀ v ∈ B, T.getD v 0 ∈ B) ∧ (∀ x ∈ A, x ∉ B)) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B hc hmA hmB
    obtain ⟨h3, h5, hA, hB, hd⟩ := hc
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 0 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 1 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 0, fun i => (fun x => T.getD x 0)^[i] 1, rfl, rfl, ?_, ?_⟩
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
  have a1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by simp [N])
  have a1_11 : 11 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 11 (by simp [N])
  have a2_9 : 9 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 9 (by simp [N])
  have a2_10 : 10 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 10 (by simp [N])
  have a3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have a3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 5 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_12 : 12 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 12 (by simp [N])
  have a5_0 : 0 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 0 (by simp [N])
  have a5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have a6_0 : 0 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 0 (by simp [N])
  have a6_2 : 2 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 2 (by simp [N])
  have a7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 1 (by simp [N])
  have a7_2 : 2 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 2 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a8_1 : 1 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 1 (by simp [N])
  have a8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 2 (by simp [N])
  have a9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by simp [N])
  have a9_3 : 3 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 3 (by simp [N])
  have a9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by simp [N])
  have a10_1 : 1 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 1 (by simp [N])
  have a10_3 : 3 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 3 (by simp [N])
  have a11_3 : 3 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 3 (by simp [N])
  have a11_4 : 4 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 4 (by simp [N])
  have a12_5 : 5 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 5 (by simp [N])
  have a12_6 : 6 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 6 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 3 (by norm_num) [4, 5] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw1
  interval_cases w
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw2
    interval_cases w
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a11_4, a12_6, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 1, 0, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 12, 0, 0, 8, 4, 0, 0, 0, 6] [0, 3, 9, 5, 0, 2, 0, 0, 0, 1] [0, 4, 6, 7, 8, 12] [1, 2, 3, 5, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a6_0, a7_8, hw4, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_5, hw3, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 9, 4, 5, 2, 0, 0, 0, 1] [0, 6, 7, 8] [1, 2, 3, 4, 5, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, hw3, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 12, 0, 0, 8, 11, 0, 0, 4, 6] [0, 3, 9, 5, 0, 2, 0, 0, 0, 1] [0, 4, 6, 7, 8, 11, 12] [1, 2, 3, 5, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a6_0, a7_8, hw4, a11_4, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_5, hw3, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 6] [0, 3, 9, 4, 5, 2, 0, 0, 0, 1] [0, 6, 7, 8, 12] [1, 2, 3, 4, 5, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw4, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, hw3, a9_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 12, 0, 0, 8, 4, 0, 0, 0, 6] [0, 3, 0, 5, 0, 3] [0, 4, 6, 7, 8, 12] [1, 3, 5] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a6_0, a7_8, hw4, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 4, 5, 3] [0, 6, 7, 8] [1, 3, 4, 5] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 12, 0, 0, 8, 11, 0, 0, 4, 6] [0, 3, 0, 5, 0, 3] [0, 4, 6, 7, 8, 11, 12] [1, 3, 5] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a6_0, a7_8, hw4, a11_4, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_5, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 6] [0, 3, 0, 4, 5, 3] [0, 6, 7, 8, 12] [1, 3, 4, 5] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw4, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 4, 0, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 9, 0, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 5, 7, 0, 1, 0, 0, 0, 4] [0, 2, 3, 8, 9] [1, 4, 5, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, hw1, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a7_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 8, 0, 0, 1, 0, 0, 4] [0, 2, 3, 7, 9] [1, 4, 5, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a8_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 0, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 5, 9, 0, 0, 0, 1, 0, 4] [0, 2, 3, 7, 10] [1, 4, 5, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, hw1, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a9_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 10, 0, 0, 0, 0, 1, 4] [0, 2, 3, 7, 9] [1, 4, 5, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a10_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 11, 0, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 12, 0, 0, 0, 0, 0, 4, 5] [0, 2, 3, 7, 9] [1, 4, 5, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, a12_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw2, a11_4, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a7_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a8_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a10_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a11_4, a12_6, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 0, 1] [0, 4, 5, 7, 8] [1, 3] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 1] [0, 6, 7, 8] [1, 3] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 11, 0, 0, 4] [0, 3, 0, 1] [0, 4, 5, 7, 8, 11] [1, 3] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 0, 1] [0, 5, 7, 8, 12] [1, 3] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 9, 2, 0, 0, 0, 0, 0, 1] [0, 4, 5, 7, 8] [1, 2, 3, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a9_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 9, 2, 0, 0, 0, 0, 0, 1] [0, 6, 7, 8] [1, 2, 3, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a9_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 11, 0, 0, 4] [0, 3, 9, 2, 0, 0, 0, 0, 0, 1] [0, 4, 5, 7, 8, 11] [1, 2, 3, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a9_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 9, 2, 0, 0, 0, 0, 0, 1] [0, 5, 7, 8, 12] [1, 2, 3, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a9_1, by simp⟩)
  · exact absurd rfl hne
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 9, 6, 0, 0, 2, 0, 0, 1] [0, 4, 5, 7, 8] [1, 2, 3, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a6_2, a9_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 6, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 1, 0, 0, 0, 0, 0, 4] [0, 2, 3, 6, 7, 9] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 9, 4, 5, 2, 0, 0, 0, 1] [0, 6, 7, 8] [1, 2, 3, 4, 5, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, hw3, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 4, 5, 3] [0, 6, 7, 8] [1, 3, 4, 5] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 6, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 4, 0, 0, 0, 0, 0, 4] [0, 2, 3, 6, 7, 9] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 9, 6, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 5, 7, 0, 1, 0, 0, 0, 4] [0, 2, 3, 6, 8, 9] [1, 4, 5, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, hw1, a6_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a7_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 6, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 8, 0, 0, 1, 0, 0, 4] [0, 2, 3, 6, 7, 9] [1, 4, 5, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a8_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 6, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 5, 9, 0, 0, 0, 1, 0, 4] [0, 2, 3, 6, 7, 10] [1, 4, 5, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, hw1, a6_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a9_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 6, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 10, 0, 0, 0, 0, 1, 4] [0, 2, 3, 6, 7, 9] [1, 4, 5, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a10_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 6, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 11, 0, 0, 0, 0, 0, 4] [0, 2, 3, 6, 7, 9] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 6, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 5, 12, 0, 0, 0, 0, 0, 4, 5] [0, 2, 3, 6, 7, 9] [1, 4, 5, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, a12_5, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 11, 0, 0, 4] [0, 3, 9, 6, 0, 0, 2, 0, 0, 1] [0, 4, 5, 7, 8, 11] [1, 2, 3, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a6_2, a9_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 9, 6, 0, 0, 2, 0, 0, 1] [0, 5, 7, 8, 12] [1, 2, 3, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a6_2, a9_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 5, 0, 0, 0, 4] [0, 3, 0, 7, 0, 0, 0, 1] [0, 4, 5, 8] [1, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a4_5, a5_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a7_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 0, 0, 0, 0, 6] [0, 3, 0, 7, 0, 0, 0, 1] [0, 6, 8] [1, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a6_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a7_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 4] [0, 3, 0, 7, 0, 0, 0, 1] [0, 4, 5, 8, 11] [1, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a4_5, a5_0, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a7_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 5] [0, 3, 0, 7, 0, 0, 0, 1] [0, 5, 8, 12] [1, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a5_0, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a7_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw2
    interval_cases w
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a11_4, a12_6, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 10 (by norm_num) [1, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 0] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw2, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 2] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw2, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 5, 0, 0, 2, 0, 10, 4] [0, 3, 0, 8, 0, 0, 0, 0, 1] [0, 2, 4, 5, 7, 9, 10] [1, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a4_5, a5_0, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 5] [0, 3, 0, 4, 12, 0, 3, 0, 0, 0, 0, 0, 6] [0, 2, 5, 7, 9, 10] [1, 3, 4, 6, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a5_0, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_12, hw2, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 6] [0, 3, 0, 8, 0, 0, 0, 0, 1] [0, 2, 6, 7, 9, 10] [1, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a6_0, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 7] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 2, 10, 8] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 8, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a8_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 9] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw2, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 5, 0, 0, 2, 0, 10, 11, 4] [0, 3, 0, 8, 0, 0, 0, 0, 1] [0, 2, 4, 5, 7, 9, 10, 11] [1, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a4_5, a5_0, a7_2, a9_10, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a8_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 12, 0, 5] [0, 3, 0, 8, 0, 0, 0, 0, 1] [0, 2, 5, 7, 9, 10, 12] [1, 3, 8] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a5_0, a7_2, a9_10, hw3, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a8_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 8, 0, 0, 0, 2, 2, 3] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 8, 9] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw2, a11_4, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a7_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a8_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a10_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw2, a11_4, a12_6, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 4, 5, 7, 8] [1, 3, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a9_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 6, 7, 8] [1, 3, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a9_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 11, 0, 0, 4] [0, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 4, 5, 7, 8, 11] [1, 3, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a9_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 0, 9, 0, 0, 0, 0, 0, 1] [0, 5, 7, 8, 12] [1, 3, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a9_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 4, 5, 7, 8] [1, 3, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a10_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 6, 7, 8] [1, 3, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a10_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 5, 0, 0, 8, 11, 0, 0, 4] [0, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 4, 5, 7, 8, 11] [1, 3, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a10_1, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 0, 10, 0, 0, 0, 0, 0, 0, 1] [0, 5, 7, 8, 12] [1, 3, 10] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a10_1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 4, 5, 7, 8] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 6, 7, 8] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw3, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw3, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8, 11] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 5, 7, 8, 12] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 4, 5, 0, 0, 2, 0, 3] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 7, 9] [1, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_4, a4_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw2, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 10 (by norm_num) [1, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 0] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 7, 9, 10] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 2] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 7, 9, 10] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 5, 0, 0, 2, 0, 10, 4] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 4, 5, 7, 9, 10] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a4_5, a5_0, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 5] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 5, 7, 9, 10] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a5_0, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 6] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 6, 7, 9, 10] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a6_0, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 7] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 7, 9, 10] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 2, 10, 8] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 7, 8, 9, 10] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a8_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 9] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 7, 9, 10] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 11, 2] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10, 11] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 11, 2] [0, 3, 0, 4, 5, 6, 5] [0, 2, 7, 9, 10, 11] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw3, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a7_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a8_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a10_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 12, 0, 5] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 2, 5, 7, 9, 10, 12] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a5_0, a7_2, a9_10, hw3, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 4, 5, 7, 8] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 6, 7, 8] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw3, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw3, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8, 11] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 5, 7, 8, 12] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 0, 0, 8, 3] [0, 11, 9, 0, 0, 0, 2, 0, 0, 1, 0, 6] [0, 3, 4, 5, 7, 8] [1, 2, 6, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a6_2, a9_1, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 4, 5, 7, 8] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 6, 7, 8] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 0, 0, 8, 9, 3] [0, 11, 10, 0, 0, 0, 2, 0, 0, 0, 1, 6] [0, 3, 4, 5, 7, 8, 9] [1, 2, 6, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_0, a7_8, hw3, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a6_2, a10_1, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 0, 0, 2, 0, 0, 1, 0, 6] [0, 3, 4, 5, 7, 8, 10] [1, 2, 6, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_0, a7_8, hw3, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a6_2, a9_1, hw2, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 12, 0, 0, 8, 11, 0, 0, 4, 0] [0, 3, 9, 5, 0, 6, 2, 0, 0, 1] [0, 4, 7, 8, 11, 12] [1, 2, 3, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a7_8, hw3, a11_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_5, a5_6, a6_2, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 1] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 6] [0, 3, 9, 4, 12, 0, 0, 0, 0, 1, 0, 0, 2] [0, 6, 7, 8, 11] [1, 2, 3, 4, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw3, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a9_1, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 6] [0, 3, 0, 4, 12, 0, 0, 0, 0, 0, 0, 0, 3] [0, 6, 7, 8, 11] [1, 3, 4, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw3, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_12, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 4] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 12, 0, 0, 8, 11, 0, 0, 4, 7] [0, 3, 9, 5, 0, 6, 2, 0, 0, 1] [0, 4, 7, 8, 11, 12] [1, 2, 3, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_12, a7_8, hw3, a11_4, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_5, a5_6, a6_2, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 1, 0, 0, 4, 8] [0, 2, 3, 5, 7, 9] [1, 4, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a8_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 1, 0, 4, 9] [0, 2, 3, 5, 7, 10] [1, 4, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a9_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 1, 4, 10] [0, 2, 3, 5, 7, 9] [1, 4, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a10_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 11] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 5, 7, 8, 12] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 9, 4, 5, 0, 0, 0, 2, 3] [0, 11, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7] [0, 2, 3, 4, 5, 8, 9] [1, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_4, a4_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a7_1, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 4, 5, 0, 0, 2, 0, 3] [0, 11, 0, 0, 0, 0, 0, 0, 1, 0, 0, 8] [0, 2, 3, 4, 5, 7, 9] [1, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_4, a4_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a8_1, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 10, 4, 5, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 0, 0, 0, 0, 0, 1, 0, 9] [0, 2, 3, 4, 5, 7, 10] [1, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_4, a4_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a9_1, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [7, 0, 9, 4, 5, 0, 0, 2, 0, 3] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10] [0, 2, 3, 4, 5, 7, 9] [1, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_4, a4_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a10_1, hw2, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 0, 0, 8, 3] [0, 11, 9, 0, 0, 0, 2, 0, 0, 1, 0, 12, 6] [0, 3, 4, 5, 7, 8] [1, 2, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a6_2, a9_1, hw2, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 4, 5, 7, 8] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 6, 7, 8] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 0, 0, 8, 9, 3] [0, 11, 10, 0, 0, 0, 2, 0, 0, 0, 1, 12, 6] [0, 3, 4, 5, 7, 8, 9] [1, 2, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_0, a7_8, hw3, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a6_2, a10_1, hw2, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 4, 5, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 0, 0, 2, 0, 0, 1, 0, 12, 6] [0, 3, 4, 5, 7, 8, 10] [1, 2, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_4, a4_5, a5_0, a7_8, hw3, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a6_2, a9_1, hw2, a12_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 4 (by norm_num) [5, 12] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 4] [0, 3, 9, 5, 0, 6, 2, 0, 0, 1] [0, 4, 7, 8, 11] [1, 2, 3, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw4, a7_8, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_5, a5_6, a6_2, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4] [0, 2, 3, 5, 7, 9] [1, 4, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw4, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 12, 5] [0, 3, 9, 4, 2, 0, 0, 0, 0, 1] [0, 5, 7, 8, 11, 12] [1, 2, 3, 4, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, hw4, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 12, 5] [0, 3, 0, 4, 3] [0, 5, 7, 8, 11, 12] [1, 3, 4] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, hw4, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 12, 5] [0, 3, 9, 4, 6, 0, 2, 0, 0, 1] [0, 5, 7, 8, 11, 12] [1, 2, 3, 4, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, hw2, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, hw4, a6_2, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 7, 0, 0, 8, 11, 0, 0, 4] [0, 3, 9, 5, 0, 6, 2, 0, 0, 1] [0, 4, 7, 8, 11] [1, 2, 3, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw4, a7_8, hw3, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_5, a5_6, a6_2, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 8, 0, 0, 0, 1, 0, 0, 4] [0, 2, 3, 5, 7, 9] [1, 4, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw4, a8_1, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 9, 0, 0, 0, 0, 1, 0, 4] [0, 2, 3, 5, 7, 10] [1, 4, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw4, a9_1, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 10, 0, 0, 0, 0, 0, 1, 4] [0, 2, 3, 5, 7, 9] [1, 4, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw4, a10_1, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 11, 0, 0, 0, 0, 0, 0, 4] [0, 2, 3, 5, 7, 9] [1, 4, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, hw4, a11_4, by simp⟩)
        · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 5] [0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 3] [0, 5, 7, 8, 12] [1, 3, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw3, a12_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, a11_3, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 10 (by norm_num) [1, 3] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 0] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 0] [0, 3, 0, 4, 5, 6, 5] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a7_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a8_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 2] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 2] [0, 3, 0, 4, 5, 6, 5] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a7_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a8_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 5, 0, 0, 2, 0, 10, 4] [0, 3, 0, 12, 0, 0, 3, 0, 0, 0, 0, 0, 6] [0, 2, 4, 5, 7, 9, 10] [1, 3, 6, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a4_5, a5_0, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, hw3, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 0] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 1] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 2] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 3] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 4] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 7] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 1, 0, 0, 4, 8] [0, 2, 3, 5, 7, 9] [1, 4, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a8_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 9] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 1, 4, 10] [0, 2, 3, 5, 7, 9] [1, 4, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a10_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 11] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · exact absurd rfl hne
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a7_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a8_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 5] [0, 3, 0, 4, 12, 0, 3, 0, 0, 0, 0, 0, 6] [0, 2, 5, 7, 9, 10] [1, 3, 4, 6, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a5_0, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_12, hw3, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 0] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 1] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 2] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 3] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 4] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 7] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 1, 0, 0, 4, 8] [0, 2, 3, 5, 7, 9] [1, 4, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a8_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 9] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 1, 4, 10] [0, 2, 3, 5, 7, 9] [1, 4, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a10_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 11] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · exact absurd rfl hne
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a7_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a8_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 5 (by norm_num) [0, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 5 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 6] [0, 11, 0, 0, 5, 1, 0, 0, 0, 0, 0, 4] [0, 2, 3, 6, 7, 9, 12] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 9, 12, 0, 0, 2, 0, 0, 1, 0, 0, 6] [0, 4, 5, 7, 8] [1, 2, 3, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a6_2, a9_1, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 9, 4, 5, 2, 0, 0, 0, 1] [0, 6, 7, 8] [1, 2, 3, 4, 5, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, hw3, a9_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 0, 0, 8, 11, 0, 0, 4] [0, 3, 9, 12, 0, 0, 2, 0, 0, 1, 0, 0, 6] [0, 4, 5, 7, 8, 11] [1, 2, 3, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw4, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a6_2, a9_1, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 12, 0, 0, 0, 6] [0, 3, 9, 4, 5, 2, 0, 0, 0, 1] [0, 6, 7, 8, 12] [1, 2, 3, 4, 5, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw4, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, hw3, a9_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 6] [0, 3, 0, 4, 5, 3] [0, 2, 6, 7, 9, 10] [1, 3, 4, 5] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a6_0, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 6] [0, 11, 0, 0, 5, 4, 0, 0, 0, 0, 0, 4] [0, 2, 3, 6, 7, 9, 12] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 9, 12, 0, 0, 0, 0, 2, 3, 0, 0, 6] [0, 11, 0, 0, 5, 7, 0, 1, 0, 0, 0, 4] [0, 2, 3, 6, 8, 9, 12] [1, 4, 5, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, hw1, a6_0, a8_2, a9_3, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a7_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 6] [0, 11, 0, 0, 5, 8, 0, 0, 1, 0, 0, 4] [0, 2, 3, 6, 7, 9, 12] [1, 4, 5, 8, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a8_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 12, 0, 0, 0, 2, 0, 0, 3, 0, 6] [0, 11, 0, 0, 5, 9, 0, 0, 0, 1, 0, 4] [0, 2, 3, 6, 7, 10, 12] [1, 4, 5, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, hw1, a6_0, a7_2, a10_3, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a9_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 6] [0, 11, 0, 0, 5, 10, 0, 0, 0, 0, 1, 4] [0, 2, 3, 6, 7, 9, 12] [1, 4, 5, 10, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a10_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 6] [0, 11, 0, 0, 5, 11, 0, 0, 0, 0, 0, 4] [0, 2, 3, 6, 7, 9, 12] [1, 4, 5, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a6_0, a7_2, a9_3, a12_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, hw3, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 6] [0, 3, 0, 4, 5, 12, 0, 0, 0, 0, 0, 0, 5] [0, 2, 6, 7, 9, 10] [1, 3, 4, 5, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a6_0, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, hw3, a12_5, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 7] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 7] [0, 3, 0, 4, 5, 6, 5] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a7_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a8_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 2, 10, 8] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 8, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a8_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 2, 10, 8] [0, 3, 0, 4, 5, 6, 5] [0, 2, 7, 8, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a8_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a7_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a8_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 9] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 9] [0, 3, 0, 4, 5, 6, 5] [0, 2, 7, 9, 10] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a7_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a8_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [7, 0, 9, 0, 5, 0, 0, 2, 0, 10, 11, 4] [0, 3, 0, 12, 0, 0, 3, 0, 0, 0, 0, 0, 6] [0, 2, 4, 5, 7, 9, 10, 11] [1, 3, 6, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a4_5, a5_0, a7_2, a9_10, hw2, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, hw1, hw3, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 0] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 1] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 2] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 3] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 4] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 7] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 1, 0, 0, 4, 8] [0, 2, 3, 5, 7, 9] [1, 4, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a8_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 9] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw3, a11_4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 1, 4, 10] [0, 2, 3, 5, 7, 9] [1, 4, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a10_1, a11_4, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 11] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw4, by simp⟩)
        · exact absurd rfl hne
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a7_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a8_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a9_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a10_1, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw3, a11_4, a12_6, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 12 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 12, 0, 0] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10, 12] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 0] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw4, a11_4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a7_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a8_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a10_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 1] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 6 (by norm_num) [0, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 1, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 9, 0, 0, 0, 0, 2, 0, 10, 12, 0, 2] [0, 3, 0, 4, 5, 6, 3] [0, 2, 7, 9, 10, 12] [1, 3, 4, 5, 6] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a7_2, a9_10, hw2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_5, a5_6, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 4, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 12, 0, 0, 0, 2, 0, 3, 0, 0, 2] [0, 11, 0, 0, 5, 6, 5, 0, 0, 0, 0, 4] [0, 2, 3, 7, 9, 12] [1, 4, 5, 6, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, hw1, a7_2, a9_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_5, a5_6, hw4, a11_4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 7, 1, 0, 0, 0, 4, 6] [0, 2, 3, 5, 8, 9] [1, 4, 6, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a7_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 8, 0, 1, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a8_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 9, 0, 0, 1, 0, 4, 6] [0, 2, 3, 5, 7, 10] [1, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 10, 0, 0, 0, 1, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a10_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 11, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 12, 0, 0, 0, 0, 4, 6] [0, 2, 3, 5, 7, 9] [1, 4, 6, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, hw4, a11_4, a12_6, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [1, 2] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 0] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 0, 0, 8, 4] [0, 3, 9, 12, 0, 0, 2, 0, 0, 1, 0, 0, 6] [0, 4, 5, 7, 8] [1, 2, 3, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a6_2, a9_1, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 5] [0, 3, 9, 4, 12, 0, 2, 0, 0, 1, 0, 0, 6] [0, 5, 7, 8] [1, 2, 3, 4, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a5_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_12, a6_2, a9_1, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 6] [0, 3, 0, 4, 12, 0, 0, 0, 0, 0, 0, 0, 3] [0, 6, 7, 8] [1, 3, 4, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a6_0, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a3_4, a4_12, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 0, 0, 0, 8, 7] [0, 3, 9, 4, 5, 6, 2, 0, 0, 1] [0, 7, 8] [1, 2, 3, 4, 5, 6, 9] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a7_8, hw4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, a3_4, a4_5, a5_6, a6_2, a9_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 9, 3] [0, 11, 10, 0, 12, 0, 2, 0, 0, 0, 1, 4, 6] [0, 3, 5, 7, 8, 9] [1, 2, 4, 6, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_10, a4_12, a6_2, a10_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 5, 0, 0, 0, 8, 10, 0, 3] [0, 11, 9, 0, 12, 0, 2, 0, 0, 1, 0, 4, 6] [0, 3, 5, 7, 8, 10] [1, 2, 4, 6, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a3_5, a5_0, a7_8, hw4, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_12, a6_2, a9_1, a11_4, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 0, 5, 0, 0, 8, 11, 0, 0, 4] [0, 3, 9, 12, 0, 0, 2, 0, 0, 1, 0, 0, 6] [0, 4, 5, 7, 8, 11] [1, 2, 3, 6, 9, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a4_5, a5_0, a7_8, hw4, a11_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_3, a2_9, hw1, a6_2, a9_1, a12_6, by simp⟩)
        · clear hwN hne hlt
          exact fin [7, 0, 0, 12, 0, 0, 0, 8, 12, 0, 0, 0, 3] [0, 11, 9, 0, 5, 6, 2, 0, 0, 1, 0, 4] [0, 3, 7, 8, 12] [1, 2, 4, 5, 6, 9, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, hw1, a7_8, hw4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a2_9, a4_5, a5_6, a6_2, a9_1, a11_4, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 4] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [8, 0, 9, 5, 0, 0, 0, 0, 2, 3] [0, 11, 0, 0, 12, 0, 0, 1, 0, 0, 0, 4, 7] [0, 2, 3, 5, 8, 9] [1, 4, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_8, a2_9, a3_5, a5_0, a8_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a7_1, a11_4, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 1, 0, 0, 4, 8] [0, 2, 3, 5, 7, 9] [1, 4, 8, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a8_1, a11_4, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 10, 5, 0, 0, 0, 2, 0, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 1, 0, 4, 9] [0, 2, 3, 5, 7, 10] [1, 4, 9, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_10, a3_5, a5_0, a7_2, a10_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a9_1, a11_4, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 1, 4, 10] [0, 2, 3, 5, 7, 9] [1, 4, 10, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a10_1, a11_4, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 9, 5, 0, 0, 0, 2, 0, 3] [0, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 11] [0, 2, 3, 5, 7, 9] [1, 4, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_7, a2_9, a3_5, a5_0, a7_2, a9_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_11, a4_12, a11_4, hw3, by simp⟩)
      · exact absurd rfl hne
