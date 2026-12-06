import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29359 : (
  let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [6, 16], [7, 8], [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7], [9, 10], [0, 10, 19], [0, 10]]
  ∀ M : List (List ℕ), M.length = 20 →
    (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 19 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 20 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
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
      (5 ∈ A ∧ 19 ∈ B ∧ (∀ v ∈ A, S.getD v 0 ∈ A) ∧ (∀ v ∈ B, T.getD v 0 ∈ B) ∧ (∀ x ∈ A, x ∉ B)) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 19 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B hc hmA hmB
    obtain ⟨h3, h5, hA, hB, hd⟩ := hc
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 5 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 19 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 5, fun i => (fun x => T.getD x 0)^[i] 19, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨hmA _ (iA i), hmB _ (iB i)⟩
    · intro i j h
      apply hd _ (iA i)
      simp only at h
      rw [h]
      exact iB j
  have a0_11 : 11 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 11 (by simp [N])
  have a0_12 : 12 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 12 (by simp [N])
  have a1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have a1_13 : 13 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 13 (by simp [N])
  have a2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have a2_14 : 14 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 14 (by simp [N])
  have a3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have a3_15 : 15 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 15 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 6 (by simp [N])
  have a5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have a5_16 : 16 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 16 (by simp [N])
  have a6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 7 (by simp [N])
  have a6_8 : 8 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 8 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 9 (by simp [N])
  have a8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by simp [N])
  have a8_17 : 17 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 17 (by simp [N])
  have a9_18 : 18 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 18 (by simp [N])
  have a9_19 : 19 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 19 (by simp [N])
  have a10_0 : 0 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 0 (by simp [N])
  have a10_1 : 1 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 1 (by simp [N])
  have a11_1 : 1 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 1 (by simp [N])
  have a11_2 : 2 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 2 (by simp [N])
  have a11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 12 (by simp [N])
  have a12_1 : 1 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 1 (by simp [N])
  have a12_2 : 2 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 2 (by simp [N])
  have a13_2 : 2 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 2 (by simp [N])
  have a13_3 : 3 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 3 (by simp [N])
  have a14_3 : 3 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 3 (by simp [N])
  have a14_4 : 4 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 4 (by simp [N])
  have a15_4 : 4 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 4 (by simp [N])
  have a15_5 : 5 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 5 (by simp [N])
  have a16_6 : 6 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 6 (by simp [N])
  have a16_7 : 7 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 7 (by simp [N])
  have a17_9 : 9 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 9 (by simp [N])
  have a17_10 : 10 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 10 (by simp [N])
  have a18_0 : 0 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 0 (by simp [N])
  have a18_10 : 10 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 10 (by simp [N])
  have a18_19 : 19 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 19 (by simp [N])
  have a19_0 : 0 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 0 (by simp [N])
  have a19_10 : 10 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 10 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 10 (by norm_num) [0, 1] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw1
  interval_cases w
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    exact fin [11, 13, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 3, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 2, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 13, 15, 16, 18] [2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_16, a7_9, a9_18, a11_1, a13_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a14_4, a17_10, a19_10, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [11, 12] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 9, 18, 3, 0, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 1, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 4, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 5, 0, 0, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 13, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_16, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 13, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 6, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 10, 17] [0, 1, 7, 9, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 8, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 9, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 17] [0, 1, 9, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 10, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 11, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a11_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 12, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a12_1, hw3, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 14, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_8, a8_17, a10_1, hw3, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 15, 0, 5, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 13, 15, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_16, a7_9, a9_18, a11_1, hw3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 16, 0, 0, 7, 0, 0, 0] [3, 4, 5, 6, 8, 10, 17] [0, 1, 7, 9, 11, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 17, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 18, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 17] [0, 1, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 19, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 9, 18, 3, 0, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 1, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 4, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 5, 0, 0, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 13, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_16, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 13, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 6, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 10, 17] [0, 1, 7, 9, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 8, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 9, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 17] [0, 1, 9, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 10, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 11, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a11_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 12, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a12_1, hw3, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 14, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_8, a8_17, a10_1, hw3, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 15, 0, 5, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 13, 15, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_16, a7_9, a9_18, a11_1, hw3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 16, 0, 0, 7, 0, 0, 0] [3, 4, 5, 6, 8, 10, 17] [0, 1, 7, 9, 11, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 17, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 18, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 17] [0, 1, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 19, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 9, 18, 3, 0, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 1, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 4, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 5, 0, 0, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 13, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_16, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 13, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 6, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 10, 17] [0, 1, 7, 9, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 8, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 9, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 17] [0, 1, 9, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 10, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 11, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a11_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 12, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a12_1, hw3, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 14, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_8, a8_17, a10_1, hw3, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 15, 0, 5, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 13, 15, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_16, a7_9, a9_18, a11_1, hw3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 16, 0, 0, 7, 0, 0, 0] [3, 4, 5, 6, 8, 10, 17] [0, 1, 7, 9, 11, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 17, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 18, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 17] [0, 1, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 19, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [5, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 7, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a7_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 8, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 6, 7, 9, 18] [1, 2, 3, 4, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 9, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 11, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a12_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 13, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a13_2, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 14, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a14_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 15, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a15_4, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 16, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 17, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 19, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [7, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 8, 9, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, hw3, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 2] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 3] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 4] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 5] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 8, 17, 0, 1, 0, 0, 3, 0, 5, 7, 10] [11, 0, 14, 0, 6, 0, 9, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 13, 15, 16, 17] [0, 2, 4, 6, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_8, a8_17, a10_1, a13_3, a15_5, a16_7, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, hw3, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 10, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 10] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 11, 0, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 11] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 12, 0, 0, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 12] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 13, 0, 0, 0, 0, 0, 0, 2] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 13] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 14, 0, 0, 0, 0, 0, 0, 0, 3] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 14] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 4] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 15] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 16] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 17, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 10, 17] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 18, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10] [8, 0, 0, 0, 0, 0, 0, 0, 9, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 10, 18] [0, 8, 9, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_19, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 16, 0, 8, 9, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 3, 4, 6, 0, 19, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 7, 8, 9, 16, 18] [1, 2, 3, 4, 6, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_8, a8_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [9, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 9, 18, 3, 0, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 1, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 4, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 5, 0, 0, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 13, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_16, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 13, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 6, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 10, 17] [0, 1, 7, 9, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 8, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 9, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 17] [0, 1, 9, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 10, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 11, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a11_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 12, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a12_1, hw3, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 14, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_8, a8_17, a10_1, hw3, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 15, 0, 5, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 13, 15, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_16, a7_9, a9_18, a11_1, hw3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 16, 0, 0, 7, 0, 0, 0] [3, 4, 5, 6, 8, 10, 17] [0, 1, 7, 9, 11, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 17, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10] [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 18, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 17] [0, 1, 11, 13, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 19, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, hw3, a19_10, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [13, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 3, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 13, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a13_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 2, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_2, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [14, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 3, 5, 7, 0, 0] [0, 2, 4, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 14, 15, 16, 18] [1, 2, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a14_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 2, 5, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 2, 5, 7, 9, 11, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 16, 0, 9, 0, 18, 0, 0, 0, 0, 3, 0, 7, 0, 0] [0, 2, 6, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 7, 9, 14, 16, 18] [1, 2, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_16, a7_9, a9_18, a14_3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 7, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 9, 0, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 8, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 6, 7, 9, 14, 18] [1, 2, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 9, 0, 0, 0, 0, 0, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 12, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a12_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 13, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a13_2, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 15, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 0, 4, 6, 0, 8, 0, 17, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 2, 5, 7, 9, 11, 15, 16, 18] [3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 16, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_2, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 17, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 19, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [15, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 15, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [16, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a16_7, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [9, 17] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, hw3, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 2] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 3] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 4] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 10, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 11, 0, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 11] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 12, 0, 0, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 12] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 13, 0, 0, 0, 0, 2] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 8, 13] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 14, 0, 0, 0, 0, 0, 3] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 8, 14] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 4] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 7, 8, 15] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw3, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 16] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10] [17, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 18] [0, 9, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_19, a17_9, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [17, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 9, 0] [0, 2, 3, 4, 6, 0, 8, 0, 19, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 7, 9, 16, 17, 18] [1, 2, 3, 4, 6, 8, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a16_7, a17_9, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 0, 0, 0, 0, 0, 10] [19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a19_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 2, 3, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 15, 16, 18] [4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [11, 12] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 15, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 6, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_8, a8_17, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 8, 0, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0] [5, 6, 8, 10, 17] [0, 1, 2, 3, 7, 9, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a7_9, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 8, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_17, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 9, 0, 0, 0, 0] [5, 6, 7, 8, 10, 17] [0, 1, 2, 3, 9, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a11_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a12_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 14, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 14, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, a14_3, hw3, a19_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 8, 0, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 16, 7, 0, 0, 0] [5, 6, 8, 10, 17] [0, 1, 2, 3, 7, 9, 11, 15, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 17, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 18, 0, 0, 0, 0] [5, 6, 7, 8, 10, 17] [0, 1, 2, 3, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 15, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 6, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_8, a8_17, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 8, 0, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0] [5, 6, 8, 10, 17] [0, 1, 2, 3, 7, 9, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a7_9, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 8, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_17, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 9, 0, 0, 0, 0] [5, 6, 7, 8, 10, 17] [0, 1, 2, 3, 9, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a11_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a12_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 14, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 14, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, a14_3, hw3, a19_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 8, 0, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 16, 7, 0, 0, 0] [5, 6, 8, 10, 17] [0, 1, 2, 3, 7, 9, 11, 15, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 17, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 18, 0, 0, 0, 0] [5, 6, 7, 8, 10, 17] [0, 1, 2, 3, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 14 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 14 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 2, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a11_2, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 5, 0, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 14, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a5_16, a7_9, a9_18, a11_2, hw3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 14, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 6, 0, 0, 10, 0, 10] [0, 4, 5, 7, 9, 16, 18] [1, 2, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_16, a7_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 7, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a7_9, a9_18, a11_2, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 8, 0, 0, 10, 0, 10] [0, 4, 5, 6, 7, 9, 18] [1, 2, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 18, 0, 2, 0, 0, 9, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a9_18, a11_2, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 10, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 11, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, a11_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 12, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 12, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, a12_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 13, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 13, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, a13_2, hw3, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 15, 5, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 14, 15, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a5_16, a7_9, a9_18, a11_2, hw3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 16, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 14, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a7_9, a9_18, a11_2, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 17, 0, 0, 10, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 18, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a11_2, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 19, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [5, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 7, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a7_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 8, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 6, 7, 9, 18] [1, 2, 3, 4, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 9, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 11, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a12_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 13, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a13_2, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 14, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a14_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 15, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a15_4, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 16, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 17, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 19, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [7, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 8, 9, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, hw3, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 2] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 3] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 4] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 5] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 8, 17, 0, 1, 0, 0, 3, 0, 5, 7, 10] [11, 0, 14, 0, 6, 0, 9, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 13, 15, 16, 17] [0, 2, 4, 6, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_8, a8_17, a10_1, a13_3, a15_5, a16_7, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, hw3, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 10, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 10] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 11, 0, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 11] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 12, 0, 0, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 12] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 13, 0, 0, 0, 0, 0, 0, 2] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 13] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 14, 0, 0, 0, 0, 0, 0, 0, 3] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 14] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 4] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 15] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 16] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 17, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 10, 17] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 18, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10] [8, 0, 0, 0, 0, 0, 0, 0, 9, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 10, 18] [0, 8, 9, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_19, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 16, 0, 8, 9, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 3, 4, 6, 0, 19, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 7, 8, 9, 16, 18] [1, 2, 3, 4, 6, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_8, a8_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [9, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 15, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 6, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_8, a8_17, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 8, 0, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0] [5, 6, 8, 10, 17] [0, 1, 2, 3, 7, 9, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a7_9, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 8, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_17, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 9, 0, 0, 0, 0] [5, 6, 7, 8, 10, 17] [0, 1, 2, 3, 9, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a9_18, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a11_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a12_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 5, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 14, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 11, 14, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, a14_3, hw3, a19_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 8, 0, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 16, 7, 0, 0, 0] [5, 6, 8, 10, 17] [0, 1, 2, 3, 7, 9, 11, 15, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a7_9, a9_18, a11_1, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 17, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 5, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 15, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 18, 0, 0, 0, 0] [5, 6, 7, 8, 10, 17] [0, 1, 2, 3, 11, 15, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a11_1, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a10_1, a13_3, hw3, a19_10, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [13, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 3, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 13, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a13_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 2, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_2, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [14, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 3, 5, 7, 0, 0] [0, 2, 4, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 14, 15, 16, 18] [1, 2, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a14_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 5, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 16, 0, 9, 0, 18, 0, 0, 0, 0, 3, 0, 7, 0, 0] [0, 2, 6, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 7, 9, 14, 16, 18] [1, 2, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_16, a7_9, a9_18, a14_3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 7, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 9, 0, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 8, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 6, 7, 9, 14, 18] [1, 2, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 9, 0, 0, 0, 0, 0, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 12, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a12_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 13, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a13_2, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 15, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 16, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_2, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 17, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 19, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [15, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 15, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [16, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a16_7, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [9, 17] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, hw3, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 2] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 3] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 4] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 10, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 11, 0, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 11] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 12, 0, 0, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 12] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 13, 0, 0, 0, 0, 2] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 8, 13] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 14, 0, 0, 0, 0, 0, 3] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 8, 14] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 4] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 7, 8, 15] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw3, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 16] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10] [17, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 18] [0, 9, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_19, a17_9, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [17, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 9, 0] [0, 2, 3, 4, 6, 0, 8, 0, 19, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 7, 9, 16, 17, 18] [1, 2, 3, 4, 6, 8, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a16_7, a17_9, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 0, 0, 0, 0, 0, 10] [19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a19_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 2, 3, 4, 5, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 0, 0, 8, 0, 17, 0, 6, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 2, 3, 4, 5, 7, 9, 11, 16, 18] [6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a11_1, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 4, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a11_1, a19_0, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 7, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a7_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 11] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 2] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 3] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 4] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 5] [11, 2, 3, 4, 8, 0, 0, 0, 9, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6] [0, 1, 2, 3, 4, 8, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a8_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 9, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 17, 0, 7, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 18] [7, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a9_18, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_17, hw1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 10, 0, 0, 0, 1, 0, 0, 3, 0, 5] [11, 0, 14, 0, 8, 0, 0, 0, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 13, 15] [0, 2, 4, 8, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, hw3, a10_1, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a8_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 11, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 11] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 12, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 12] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 13, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 13] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 14, 0, 0, 0, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 14] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 15] [7, 8, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 2, 3, 4, 8, 0, 0, 0, 9, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 16] [0, 1, 2, 3, 4, 8, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a8_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 17, 0, 0, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 8, 0, 0, 0, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 13, 15, 17] [0, 2, 4, 8, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, hw3, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a8_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 18, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 19, 7, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 11, 18] [7, 8, 9, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_19, hw1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 8, 9, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 19, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, hw3, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 9, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 17 (by norm_num) [9, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 8, 0, 17, 0, 0, 1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 8, 11, 17] [7, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 0, 0, 0, 3, 0, 5, 0, 1] [11, 0, 14, 0, 10, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 13, 15, 17] [0, 2, 4, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a13_3, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a10_0, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 8, 17] [7, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 15, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 5, 0, 3] [11, 2, 14, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 15, 17] [0, 1, 2, 4, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_15, a5_6, a6_7, a7_8, a8_17, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_14, hw2, a10_0, a11_1, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 8, 17] [7, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 5] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 8] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 0, 1, 0, 3, 0, 5, 0, 11] [12, 0, 14, 0, 10, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 11, 13, 15, 17] [0, 2, 4, 10, 12, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a11_1, a13_3, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, hw2, a10_0, a12_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 0, 0, 1, 3, 0, 5, 0, 12] [11, 0, 14, 0, 10, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 13, 15, 17] [0, 2, 4, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a12_1, a13_3, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a10_0, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 15, 0, 6, 7, 8, 17, 0, 0, 0, 0, 3, 0, 5, 0, 13] [11, 2, 14, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 13, 15, 17] [0, 1, 2, 4, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_15, a5_6, a6_7, a7_8, a8_17, a13_3, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_14, hw2, a10_0, a11_1, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 0, 0, 0, 0, 3, 0, 0, 14] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 8, 14, 17] [7, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, a14_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 5, 0, 15] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 15, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 6, 16] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, a16_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 8, 0, 17, 0, 0, 1, 0, 0, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 19, 7, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 8, 11, 17, 18] [7, 9, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a11_1, hw3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_19, hw1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 17, 0, 0, 2, 0, 0, 4, 0, 0, 19, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, a8_17, a11_2, a14_4, hw3, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 11, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 12, 0, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 12, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a12_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 4, 13, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a11_1, a13_2, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 14, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10] [11, 2, 3, 4, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 18] [0, 1, 2, 3, 4, 11, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a11_1, a15_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 16, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [9, 17] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 8, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 8, 11] [7, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 1, 0, 0, 0, 0, 3, 0, 5] [11, 0, 14, 0, 17, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 13, 15] [0, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_18, a11_2, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 2] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 8] [7, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 15, 0, 6, 7, 8, 3, 0, 0, 0, 0, 0, 0, 5] [11, 2, 14, 0, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 4, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 15] [0, 1, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_15, a5_6, a6_7, a7_8, hw3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_14, hw2, a9_18, a11_1, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 4] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 8] [7, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 10, 0, 1, 0, 0, 3, 0, 5] [11, 0, 14, 0, 17, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15] [0, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a10_1, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_18, a11_2, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 11, 0, 0, 1, 0, 3, 0, 5] [12, 0, 14, 0, 17, 0, 0, 0, 0, 18, 0, 0, 2, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 11, 13, 15] [0, 2, 4, 9, 12, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a11_1, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, hw2, a9_18, a12_2, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 12, 0, 0, 0, 1, 3, 0, 5] [11, 0, 14, 0, 17, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12, 13, 15] [0, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a12_1, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_18, a11_2, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 15, 0, 6, 7, 8, 13, 0, 0, 0, 0, 3, 0, 5] [11, 2, 14, 0, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 4, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 13, 15] [0, 1, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_15, a5_6, a6_7, a7_8, hw3, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_14, hw2, a9_18, a11_1, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 14, 0, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 7, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 8, 14] [7, 9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 5] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 15] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 18, 0, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 17, 0, 0, 0, 0, 19, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 18] [0, 2, 4, 9, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_19, a11_2, a14_4, a17_9, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 19, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, hw3, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 2, 3, 4, 5, 6, 7, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 8, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 18] [8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a8_17, hw1, a17_10, a19_10, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [11, 12] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 17 (by norm_num) [9, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 8] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 11] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 11, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 1, 0, 0, 0, 0, 12] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 12, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a12_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 2, 0, 0, 0, 13] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 7, 8, 13, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a13_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 3, 0, 0, 14] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 7, 8, 14, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a14_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 4, 0, 15] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 7, 8, 15, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, a15_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 6, 16] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 16, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, a16_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 9, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17, 18] [9, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_19, hw1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 17, 0, 0, 2, 0, 0, 4, 0, 0, 19, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, a8_17, a11_2, a14_4, hw3, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 17 (by norm_num) [9, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 8] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 11] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 11, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 1, 0, 0, 0, 0, 12] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 12, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a12_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 2, 0, 0, 0, 13] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 7, 8, 13, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a13_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 3, 0, 0, 14] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 7, 8, 14, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a14_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 4, 0, 15] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 7, 8, 15, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, a15_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 6, 16] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 16, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, a16_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 9, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17, 18] [9, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_19, hw1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 17, 0, 0, 2, 0, 0, 4, 0, 0, 19, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, a8_17, a11_2, a14_4, hw3, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 14 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 14 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 2, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a11_2, hw3, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 5, 0, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 14, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a5_16, a7_9, a9_18, a11_2, hw3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 14, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 6, 0, 0, 10, 0, 10] [0, 4, 5, 7, 9, 16, 18] [1, 2, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_16, a7_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a6_8, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 7, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a7_9, a9_18, a11_2, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 8, 0, 0, 10, 0, 10] [0, 4, 5, 6, 7, 9, 18] [1, 2, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a8_17, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 18, 0, 2, 0, 0, 9, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a9_18, a11_2, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 10, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 11, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, a11_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 12, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 12, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, a12_1, hw3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 13, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 13, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, a13_2, hw3, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 15, 5, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 14, 15, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a5_16, a7_9, a9_18, a11_2, hw3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 16, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 14, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a7_9, a9_18, a11_2, hw3, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 17, 0, 0, 10, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 18, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a11_2, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 19, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a10_1, hw3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [5, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 7, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a7_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 8, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 6, 7, 9, 18] [1, 2, 3, 4, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 9, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 11, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 12, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a12_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 13, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a13_2, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 14, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a14_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 15, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a15_4, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 16, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 17, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw3, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 4, 19, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 4, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [7, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 11] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 2] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 3] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 4] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 5] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 8, 17, 0, 1, 0, 0, 3, 0, 5, 7, 10] [11, 0, 14, 0, 6, 0, 9, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 13, 15, 16, 17] [0, 2, 4, 6, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_8, a8_17, a10_1, a13_3, a15_5, a16_7, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, hw3, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 10, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 10] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 11, 0, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 11] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 12, 0, 0, 0, 0, 0, 1] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 12] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 13, 0, 0, 0, 0, 0, 0, 2] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 13] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 14, 0, 0, 0, 0, 0, 0, 0, 3] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 14] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 4] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 15] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 16] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 17, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10] [8, 0, 0, 0, 0, 0, 0, 0, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 10, 17] [0, 8, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a8_9, a9_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 18, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 9, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 11, 18] [9, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_19, hw1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 16, 0, 8, 9, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 3, 4, 6, 0, 19, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 7, 8, 9, 16, 18] [1, 2, 3, 4, 6, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_8, a8_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [9, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 17 (by norm_num) [9, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 3] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 4] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 5] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 8] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 11] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 11, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 1, 0, 0, 0, 0, 12] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 12, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a12_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 2, 0, 0, 0, 13] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 13, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a13_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 3, 0, 0, 14] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 14, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a14_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 4, 0, 15] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 15, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, a15_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 6, 16] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 17] [0, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, a16_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a10_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 9, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17, 18] [9, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_19, hw1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 17, 0, 0, 2, 0, 0, 4, 0, 0, 19, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, a8_17, a11_2, a14_4, hw3, a19_0, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [13, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 3, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 13, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a13_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 2, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_2, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [14, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 3, 5, 7, 0, 0] [0, 2, 4, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 14, 15, 16, 18] [1, 2, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a14_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 5, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 16, 0, 9, 0, 18, 0, 0, 0, 0, 3, 0, 7, 0, 0] [0, 2, 6, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 7, 9, 14, 16, 18] [1, 2, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_16, a7_9, a9_18, a14_3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 7, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 9, 0, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 8, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 6, 7, 9, 14, 18] [1, 2, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 9, 0, 0, 0, 0, 0, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 12, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a12_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 13, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a13_2, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 15, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 16, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_2, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 17, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 19, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [15, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 15, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [16, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a16_7, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [9, 17] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 9, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11] [9, 10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_18, hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 2] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 3] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 4] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 10, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a10_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 11, 0, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 11] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 12, 0, 0, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 12] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 13, 0, 0, 0, 0, 2] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 8, 13] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 14, 0, 0, 0, 0, 0, 3] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 8, 14] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 4] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 7, 8, 15] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw3, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [17, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 16] [0, 9, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a17_9, a18_0, a19_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 18, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 9, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 18] [9, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, hw3, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a9_19, hw1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [17, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 9, 0] [0, 2, 3, 4, 6, 0, 8, 0, 19, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 7, 9, 16, 17, 18] [1, 2, 3, 4, 6, 8, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a16_7, a17_9, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 0, 0, 0, 0, 0, 10] [19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a19_0, by simp⟩)
  · exact absurd rfl hne
  · clear hwN hne hlt
    exact fin [12, 13, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 1, 3, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 11, 2, 0, 0, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 12, 13, 15, 16, 18] [2, 4, 6, 8, 10, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a1_13, a3_15, a5_16, a7_9, a9_18, a12_1, a13_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a11_2, a14_4, a17_10, a19_10, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 3, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 12, 0, 2, 0, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 13, 15, 16, 18] [2, 4, 6, 8, 10, 12, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_16, a7_9, a9_18, a11_1, a13_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a12_2, a14_4, a17_10, a19_10, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [11, 12] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 18, 13, 0, 0, 2, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 1, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a13_2, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 3, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 15, 16, 18] [2, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a13_2, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 4, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 5, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 6, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 7, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 9, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a12_1, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 14, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 15, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 15, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 16, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 18, 13, 0, 0, 2, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 1, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a13_2, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 3, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 15, 16, 18] [2, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a13_2, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 4, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 5, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 6, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 7, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 9, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a12_1, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 14, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 15, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 15, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 16, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 18, 13, 0, 0, 2, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 1, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a13_2, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 3, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 15, 16, 18] [2, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a13_2, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 4, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 5, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 6, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 7, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 9, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a12_1, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 14, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 15, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 15, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 16, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [5, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 18, 13, 0, 0, 2, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 1, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a13_2, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 3, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 15, 16, 18] [2, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a13_2, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 4, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 5, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 6, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 7, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 9, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a12_1, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 14, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 15, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 15, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 16, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [7, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 18, 13, 0, 0, 2, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 1, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a13_2, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 3, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 15, 16, 18] [2, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a13_2, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 4, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 5, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 6, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 7, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 9, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a12_1, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 14, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 15, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 15, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 16, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [9, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 18, 13, 0, 0, 2, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 1, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a13_2, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 3, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 15, 16, 18] [2, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a13_2, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 4, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 5, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 6, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 7, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 9, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a12_1, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 14, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 15, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 15, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 16, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [13, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 3, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 13, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a13_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 18, 13, 0, 0, 2, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 1, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a13_2, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 3, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 15, 16, 18] [2, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a13_2, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 4, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 5, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 6, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 7, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 9, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a12_1, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 14, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 15, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 15, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 16, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [15, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 15, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [16, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a16_7, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 13] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 18, 13, 0, 0, 2, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 1, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a13_2, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 3, 0, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 14, 0, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 4, 0, 0, 10, 0, 10] [0, 1, 3, 5, 7, 9, 11, 15, 16, 18] [2, 4, 6, 8, 10, 13, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_14, a4_6, a6_8, a8_17, hw1, a13_2, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 4, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 5, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0] [0, 6, 0, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_16, a7_9, a9_18, a11_2, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 7, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 9, 11, 18] [1, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 9, 0, 0, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0] [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18] [1, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a12_1, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 3, 15, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 14, 0, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 2, 3, 5, 7, 9, 11, 15, 16, 18] [1, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_15, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 15, 0, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 3, 4, 6, 0, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10, 0, 10] [0, 1, 5, 7, 9, 11, 15, 16, 18] [2, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_6, a6_8, a8_17, hw1, a13_2, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 16, 0, 0, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 13, 17] [0, 1, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 13, 0, 0, 2, 0, 0, 0, 10] [11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 1, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a13_2, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 4, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [1, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 0, 0, 0, 0, 0, 10] [19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a19_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 2, 3, 15, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 5, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 14, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 15, 16, 18] [4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_15, a5_16, a7_9, a9_18, a11_1, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a14_4, a17_10, a19_10, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [11, 12] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 5, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 16, 18] [4, 6, 8, 10, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a15_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 6, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 7, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 9, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a11_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a12_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a14_3, a19_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 16, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 17, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 5, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 16, 18] [4, 6, 8, 10, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a15_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 6, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 7, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 9, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a11_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a12_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a14_3, a19_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 16, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 17, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [3, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 3, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 5, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 16, 18] [4, 6, 8, 10, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a15_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 6, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 7, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 9, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a11_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a12_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 14, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 8, 9, 18] [1, 2, 3, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a10_1, a14_3, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 16, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 17, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [5, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 5, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 16, 18] [4, 6, 8, 10, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a15_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 6, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 7, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 9, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a11_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a12_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 14, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a10_1, a14_3, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 16, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 17, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [7, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 5, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 16, 18] [4, 6, 8, 10, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a15_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 6, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 7, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 9, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a11_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a12_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 3, 14, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 18] [1, 2, 3, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a10_1, a14_3, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 16, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 17, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [9, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 9, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a9_18, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 5, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 16, 18] [4, 6, 8, 10, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a15_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 6, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 7, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 9, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a11_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a12_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 14, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a14_3, a19_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 16, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 17, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [13, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 3, 0, 5, 7, 0, 0] [0, 2, 14, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 4, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 13, 15, 16, 18] [1, 2, 4, 6, 8, 10, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a13_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_14, a4_6, a6_8, a8_17, a10_1, a14_4, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 14] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18] [0, 2, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_2, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [14, 0, 0, 15, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 3, 5, 7, 0, 0] [0, 2, 4, 0, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 5, 7, 9, 14, 15, 16, 18] [1, 2, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_15, a5_16, a7_9, a9_18, a14_3, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 2, 5, 0, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10, 0, 10] [0, 1, 2, 5, 7, 9, 11, 16, 18] [4, 6, 8, 10, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a15_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 16, 0, 9, 0, 18, 0, 0, 0, 0, 3, 0, 7, 0, 0] [0, 2, 6, 0, 0, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 7, 9, 14, 16, 18] [1, 2, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_16, a7_9, a9_18, a14_3, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 7, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 9, 0, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 8, 0, 0, 0, 0, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 6, 7, 9, 14, 18] [1, 2, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a8_17, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 9, 0, 0, 0, 0, 0, 0, 18, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a9_18, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 11, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a11_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 12, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 12, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a12_1, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 13, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a13_2, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 0, 16, 0, 9, 0, 18, 0, 2, 0, 0, 0, 5, 7, 0, 0] [0, 13, 0, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 5, 7, 9, 11, 15, 16, 18] [1, 3, 4, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_16, a7_9, a9_18, a11_2, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_6, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 16, 0, 0, 0, 0, 9, 0, 18, 0, 2, 0, 0, 0, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 13, 17] [0, 2, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_9, a9_18, a11_2, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 17, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10] [11, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 13, 17] [0, 2, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a11_2, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 4, 5, 6, 7, 8, 9, 18, 0, 0, 0, 0, 3, 0, 0, 0, 0] [0, 2, 19, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 8, 9, 14, 18] [1, 2, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a14_3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, hw3, a10_1, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [15, 0, 0, 0, 0, 16, 0, 9, 0, 18, 0, 0, 0, 0, 0, 5, 7, 0, 0] [0, 2, 3, 4, 6, 0, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 5, 7, 9, 15, 16, 18] [1, 2, 3, 4, 6, 8, 10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_16, a7_9, a9_18, a15_5, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_6, a6_8, a8_17, a10_1, a17_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 8, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [16, 0, 0, 0, 0, 0, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 17] [0, 7, 9, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a7_9, a9_18, a16_7, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 18, 15, 0, 0, 0, 0, 4, 0, 0, 10] [11, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 9, 10, 15, 18] [0, 1, 2, 3, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a15_4, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [17, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0] [0, 2, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 17, 18] [1, 2, 3, 10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a17_9, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a10_1, a19_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 5, 0, 16, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0] [0, 0, 0, 0, 6, 0, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10, 0, 10] [0, 1, 2, 3, 5, 7, 9, 11, 16, 18] [4, 6, 8, 10, 15, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a5_16, a7_9, a9_18, a11_1, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a4_6, a6_8, a8_17, hw1, a15_4, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 16, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0] [0, 13, 0, 6, 0, 0, 8, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 7, 9, 11, 14, 16, 18] [1, 3, 6, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_16, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_8, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 7, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 17, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 14, 18] [1, 3, 8, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_17, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 9, 0, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 0, 2, 0, 4, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 18] [1, 3, 10, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a12_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a11_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 12, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a12_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [17, 0, 0, 0, 0, 6, 7, 8, 9, 18, 0, 0, 0, 0, 0, 0, 0, 9, 0] [0, 2, 3, 14, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 10] [0, 5, 6, 7, 8, 9, 17, 18] [1, 2, 3, 10, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a5_6, a6_7, a7_8, a8_9, a9_18, a17_9, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, hw3, a10_1, a14_3, a19_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 16, 0, 0, 0, 9, 0, 18, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 17] [0, 1, 2, 3, 7, 9, 11, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a7_9, a9_18, a11_1, a16_7, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 17, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 10, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 15, 0, 0, 0, 0, 4, 0, 10] [11, 2, 3, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 8, 10, 15, 17] [0, 1, 2, 3, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw1, a15_4, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, hw3, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 14, 0, 5, 6, 7, 8, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 14, 18] [1, 3, 10, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_2, a14_4, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a10_1, a13_3, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 1, 0, 0, 0, 0, 0, 0, 10] [18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 17] [0, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a10_1, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 9, 18, 1, 0, 0, 0, 0, 0, 0, 0, 10] [19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18] [0, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a19_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 16, 0, 0, 0, 0, 0, 6, 0, 10] [11, 2, 3, 4, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 16, 18] [0, 1, 2, 3, 4, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a16_6, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a11_1, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 16, 0, 0, 0, 0, 0, 6, 0, 10] [11, 2, 3, 4, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 16, 18] [0, 1, 2, 3, 4, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a16_6, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a11_1, a19_0, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 7, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a7_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 6 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 6 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 11] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [1, 2, 3, 4, 5, 6] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 2] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [2, 3, 4, 5, 6] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 3] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [3, 4, 5, 6] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 4] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [4, 5, 6] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 5] [11, 2, 3, 4, 8, 0, 0, 0, 9, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6] [0, 1, 2, 3, 4, 8, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a8_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 9, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 17, 0, 16, 0, 0, 0, 0, 0, 7, 10, 0, 10] [0, 1, 2, 3, 4, 5, 6, 9, 11, 18] [7, 8, 10, 16, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a9_18, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_17, hw1, a16_7, a17_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 10, 0, 0, 0, 1, 0, 0, 3, 0, 5] [11, 0, 14, 0, 8, 0, 0, 0, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 13, 15] [0, 2, 4, 8, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, hw3, a10_1, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a8_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 11, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [1, 2, 3, 4, 5, 6, 11] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 12, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [1, 2, 3, 4, 5, 6, 12] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 13, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [2, 3, 4, 5, 6, 13] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, hw3, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 14, 0, 0, 0, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [3, 4, 5, 6, 14] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 8, 9, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [4, 5, 6, 15] [7, 8, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, hw3, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 2, 3, 4, 8, 0, 0, 0, 9, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 16] [0, 1, 2, 3, 4, 8, 9, 11, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a8_9, a9_18, a11_1, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 17, 0, 0, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 8, 0, 0, 0, 9, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 13, 15, 17] [0, 2, 4, 8, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, hw3, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a8_9, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 18, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 9, 19, 16, 0, 0, 0, 0, 0, 7, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 11, 18] [7, 8, 9, 10, 16, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, hw3, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_19, hw1, a16_7, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 8, 9, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 19, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, hw3, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 9, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 9, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_18, a11_2, a14_4, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 17 (by norm_num) [9, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 8, 0, 17, 0, 0, 1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 8, 11, 17] [7, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 0, 0, 0, 3, 0, 5, 0, 1] [11, 0, 14, 0, 10, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 13, 15, 17] [0, 2, 4, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a13_3, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a10_0, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [2, 3, 4, 5, 6, 8, 17] [7, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 15, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 5, 0, 3] [11, 2, 14, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 15, 17] [0, 1, 2, 4, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_15, a5_6, a6_7, a7_8, a8_17, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_14, hw2, a10_0, a11_1, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [4, 5, 6, 8, 17] [7, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 5] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 8] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 0, 1, 0, 3, 0, 5, 0, 11] [12, 0, 14, 0, 10, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 11, 13, 15, 17] [0, 2, 4, 10, 12, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a11_1, a13_3, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, hw2, a10_0, a12_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 0, 0, 1, 3, 0, 5, 0, 12] [11, 0, 14, 0, 10, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 13, 15, 17] [0, 2, 4, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a12_1, a13_3, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a10_0, a11_2, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 15, 0, 6, 7, 8, 17, 0, 0, 0, 0, 3, 0, 5, 0, 13] [11, 2, 14, 0, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 13, 15, 17] [0, 1, 2, 4, 10, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_15, a5_6, a6_7, a7_8, a8_17, a13_3, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_14, hw2, a10_0, a11_1, a14_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 17, 0, 0, 0, 0, 0, 3, 0, 0, 14] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [3, 4, 5, 6, 8, 14, 17] [7, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, a8_17, a14_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 5, 0, 15] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 15, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, a15_5, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 6, 16] [11, 2, 3, 4, 10, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 17] [0, 1, 2, 3, 4, 10, 11, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, a16_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a10_0, a11_1, a19_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 8, 0, 17, 0, 0, 1, 0, 0, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 19, 16, 0, 0, 0, 0, 0, 7, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 8, 11, 17, 18] [7, 9, 10, 16, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, a8_17, a11_1, hw3, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_19, hw1, a16_7, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 17, 0, 0, 2, 0, 0, 4, 0, 0, 19, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, a8_17, a11_2, a14_4, hw3, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 11, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 12, 0, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 12, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a12_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 16, 0, 0, 0, 0, 0, 6, 0, 10] [11, 2, 3, 4, 13, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 16, 18] [0, 1, 2, 3, 4, 11, 13, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a16_6, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a11_1, a13_2, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 14, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 18, 16, 0, 0, 0, 0, 0, 6, 0, 10] [11, 2, 3, 4, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0] [5, 6, 7, 8, 9, 10, 16, 18] [0, 1, 2, 3, 4, 11, 15, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, a9_18, hw1, a16_6, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a11_1, a15_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 8, 0, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 16, 0, 0, 9, 0, 18, 0, 2, 0, 0, 4, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 13, 15, 17] [0, 2, 4, 7, 9, 11, 14, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a7_9, a9_18, a11_2, a14_4, a16_7, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 8 (by norm_num) [9, 17] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 8, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 8, 11] [7, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_8, hw3, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 1, 0, 0, 0, 0, 3, 0, 5] [11, 0, 14, 0, 17, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 13, 15] [0, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_18, a11_2, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 8, 0, 2] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [2, 3, 4, 5, 6, 8] [7, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 15, 0, 6, 7, 8, 3, 0, 0, 0, 0, 0, 0, 5] [11, 2, 14, 0, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 4, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 15] [0, 1, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_15, a5_6, a6_7, a7_8, hw3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_14, hw2, a9_18, a11_1, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 8, 0, 4] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [4, 5, 6, 8] [7, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 10, 0, 1, 0, 0, 3, 0, 5] [11, 0, 14, 0, 17, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15] [0, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a10_1, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_18, a11_2, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 11, 0, 0, 1, 0, 3, 0, 5] [12, 0, 14, 0, 17, 0, 0, 0, 0, 18, 0, 0, 2, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 11, 13, 15] [0, 2, 4, 9, 12, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a11_1, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_14, hw2, a9_18, a12_2, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 12, 0, 0, 0, 1, 3, 0, 5] [11, 0, 14, 0, 17, 0, 0, 0, 0, 18, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12, 13, 15] [0, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a12_1, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_18, a11_2, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 15, 0, 6, 7, 8, 13, 0, 0, 0, 0, 3, 0, 5] [11, 2, 14, 0, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 4, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 13, 15] [0, 1, 2, 4, 9, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_15, a5_6, a6_7, a7_8, hw3, a13_3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_14, hw2, a9_18, a11_1, a14_4, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 8, 0, 14, 0, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 9, 0, 18, 16, 0, 0, 0, 0, 0, 7, 0, 10, 10] [3, 4, 5, 6, 8, 14] [7, 9, 10, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_8, hw3, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_9, a9_18, hw1, a16_7, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 5] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 15] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, a15_5, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [11, 2, 3, 4, 17, 0, 0, 0, 0, 18, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 11, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, hw2, a9_18, a11_1, a17_9, a18_0, a19_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 6, 7, 8, 18, 0, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 17, 0, 0, 0, 0, 19, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 18] [0, 2, 4, 9, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, hw3, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a9_19, a11_2, a14_4, a17_9, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 19, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, hw3, a11_2, a14_4, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 17, 0, 1, 0, 0, 3, 0, 5, 0, 10] [11, 0, 14, 0, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 15, 17] [0, 2, 4, 11, 14, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_17, a10_1, a13_3, a15_5, a17_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 0, 15, 0, 6, 7, 8, 9, 18, 1, 0, 0, 3, 0, 5, 0, 0, 10] [11, 0, 14, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 9, 10, 13, 15, 18] [0, 2, 4, 11, 14, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_6, a6_7, a7_8, a8_9, a9_18, a10_1, a13_3, a15_5, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, hw2, a11_2, a14_4, a19_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 2, 3, 4, 5, 6, 7, 8, 9, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 10, 0, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [10, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a17_10, a19_10, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 9 (by norm_num) [18, 19] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, hw2, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 9, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 9] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 2] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 7, 8, 9] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 6, 7, 8, 9, 3] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 7, 8, 9] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 7, 8, 9] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 5] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 9] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 9] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 9] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 8] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 9] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 17 (by norm_num) [9, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 7, 8, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 7, 8, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 7, 8, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 8] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 1, 0, 0, 0, 0, 0, 11] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 11, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a11_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 1, 0, 0, 0, 0, 12] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 12, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a12_1, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 2, 0, 0, 0, 13] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 7, 8, 13, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a13_2, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 3, 0, 0, 14] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 7, 8, 14, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_17, a14_3, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 4, 0, 15] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 7, 8, 15, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_17, a15_4, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 17, 0, 0, 0, 0, 0, 0, 0, 6, 16] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 16, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_17, a16_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 10, 1, 0, 0, 3, 0, 5, 7] [11, 0, 14, 0, 6, 0, 8, 0, 17, 0, 0, 2, 0, 0, 4, 0, 0, 18, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16] [0, 2, 4, 6, 8, 11, 14, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, hw2, a10_1, a13_3, a15_5, a16_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, a8_17, a11_2, a14_4, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 15, 0, 16, 0, 9, 0, 18, 1, 0, 0, 3, 0, 5, 7, 0, 10] [11, 0, 14, 0, 6, 0, 8, 0, 17, 0, 0, 2, 0, 0, 4, 0, 0, 19, 0, 0] [1, 3, 5, 7, 9, 10, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 14, 17, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_16, a7_9, a9_18, a10_1, a13_3, a15_5, a16_7, a18_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_14, a4_6, a6_8, a8_17, a11_2, a14_4, hw3, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 9, 11] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, hw2, a11_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [1, 2, 3, 4, 5, 6, 7, 8, 9, 12] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, hw2, a12_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 6, 7, 8, 9, 13, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [2, 3, 4, 5, 6, 7, 8, 9, 13] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, hw2, a13_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 6, 7, 8, 9, 14, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [3, 4, 5, 6, 7, 8, 9, 14] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, hw2, a14_3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 6, 7, 8, 9, 15, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [4, 5, 6, 7, 8, 9, 15] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_9, hw2, a15_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 16, 0, 0, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 9, 16] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, hw2, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 8, 9, 17, 0, 0, 0, 0, 0, 0, 0, 9] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 10] [5, 6, 7, 8, 9, 17] [10, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_6, a6_7, a7_8, a8_9, hw2, a17_9, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a18_10, a19_10, by simp⟩)
    · simp at hwN
    · simp at hwN
  · clear hwN hne hlt
    exact fin [11, 2, 3, 4, 5, 6, 7, 8, 9, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18] [10, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_2, a2_3, a3_4, a4_5, a5_6, a6_7, a7_8, a8_9, a9_18, a11_1, a18_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw1, a19_10, by simp⟩)
