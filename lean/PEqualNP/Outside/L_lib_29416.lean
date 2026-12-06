import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29416 : (
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [18, 19], [20, 21], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7, 19], [6, 7], [7, 8, 21], [7, 8]]
  ∀ M : List (List ℕ), M.length = 22 →
    (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 22 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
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
      (9 ∈ A ∧ 12 ∈ B ∧ (∀ v ∈ A, S.getD v 0 ∈ A) ∧ (∀ v ∈ B, T.getD v 0 ∈ B) ∧ (∀ x ∈ A, x ∉ B)) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B hc hmA hmB
    obtain ⟨h3, h5, hA, hB, hd⟩ := hc
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 9 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 12 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 9, fun i => (fun x => T.getD x 0)^[i] 12, rfl, rfl, ?_, ?_⟩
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
  have a1_13 : 13 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 13 (by simp [N])
  have a1_14 : 14 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 14 (by simp [N])
  have a2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have a2_15 : 15 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 15 (by simp [N])
  have a3_16 : 16 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 16 (by simp [N])
  have a3_17 : 17 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 17 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 6 (by simp [N])
  have a5_18 : 18 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 18 (by simp [N])
  have a5_19 : 19 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 19 (by simp [N])
  have a6_20 : 20 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 20 (by simp [N])
  have a6_21 : 21 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 21 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 9 (by simp [N])
  have a8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by simp [N])
  have a8_10 : 10 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 10 (by simp [N])
  have a9_0 : 0 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 0 (by simp [N])
  have a9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by simp [N])
  have a10_0 : 0 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 0 (by simp [N])
  have a10_1 : 1 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 1 (by simp [N])
  have a11_1 : 1 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 1 (by simp [N])
  have a11_2 : 2 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 2 (by simp [N])
  have a11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 12 (by simp [N])
  have a12_1 : 1 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 1 (by simp [N])
  have a12_2 : 2 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 2 (by simp [N])
  have a13_2 : 2 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 2 (by simp [N])
  have a13_3 : 3 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 3 (by simp [N])
  have a13_14 : 14 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 14 (by simp [N])
  have a14_2 : 2 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 2 (by simp [N])
  have a14_3 : 3 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 3 (by simp [N])
  have a15_3 : 3 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 3 (by simp [N])
  have a15_4 : 4 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 4 (by simp [N])
  have a16_4 : 4 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 4 (by simp [N])
  have a16_5 : 5 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 5 (by simp [N])
  have a16_17 : 17 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 17 (by simp [N])
  have a17_4 : 4 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 4 (by simp [N])
  have a17_5 : 5 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 5 (by simp [N])
  have a18_6 : 6 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 6 (by simp [N])
  have a18_7 : 7 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 7 (by simp [N])
  have a18_19 : 19 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 19 (by simp [N])
  have a19_6 : 6 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 6 (by simp [N])
  have a19_7 : 7 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 7 (by simp [N])
  have a20_7 : 7 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 7 (by simp [N])
  have a20_8 : 8 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 8 (by simp [N])
  have a20_21 : 21 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 21 (by simp [N])
  have a21_7 : 7 ∈ M.getD 21 [] := (hM 21 (by norm_num)).1 7 (by simp [N])
  have a21_8 : 8 ∈ M.getD 21 [] := (hM 21 (by norm_num)).1 8 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 10 (by norm_num) [0, 1] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 10 (by norm_num)).2.1 w hw1
  interval_cases w
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 2, 0, 2, 0, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 14 (by norm_num) [2, 3] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 14 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 0] [0, 0, 3, 16, 5, 18, 20, 8, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a16_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 1] [0, 0, 3, 16, 5, 18, 20, 8, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a16_4, a18_6, a20_7, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 0, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 5, 0, 7] [0, 13, 0, 0, 6, 0, 20, 0, 10, 0, 1, 0, 1, 14, 4, 0, 0, 0, 0, 0, 8] [0, 2, 3, 5, 7, 9, 11, 16, 18] [1, 4, 6, 8, 10, 12, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a5_18, a7_9, a9_0, a11_2, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 18, 0, 9, 0, 0, 0, 1, 0, 14, 5, 0, 0, 0, 7] [0, 0, 3, 16, 6, 0, 20, 0, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 0, 0, 8] [0, 1, 5, 7, 9, 11, 13, 14, 18] [2, 3, 4, 6, 8, 10, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_18, a7_9, a9_0, a11_1, a13_14, hw2, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_6, a6_20, a8_10, hw1, a12_2, a16_4, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 7] [0, 13, 0, 0, 0, 0, 20, 0, 10, 0, 1, 0, 1, 14, 6, 0, 0, 0, 0, 0, 8] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 12, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a7_9, a9_0, a11_2, a16_4, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 9, 0, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 20, 0, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 8] [0, 1, 7, 9, 11, 13, 14] [2, 3, 4, 5, 6, 8, 10, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a8_10, hw1, a12_2, a16_4, a18_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 9, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 10, 0, 1, 0, 1, 14, 8] [0, 2, 3, 4, 5, 6, 7, 9, 11, 16, 18, 20] [1, 8, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a8_10, a10_1, a12_1, a13_14, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 8, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a16_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 14, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 18, 20] [1, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a12_1, a13_14, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 11] [0, 0, 3, 16, 5, 18, 20, 8, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a16_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 12] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 18, 20] [1, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a12_1, a13_14, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 13] [0, 0, 3, 16, 5, 18, 20, 8, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a16_4, a18_6, a20_7, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 0, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 5, 0, 7] [0, 13, 0, 0, 6, 0, 20, 0, 10, 0, 1, 0, 1, 14, 15, 4, 0, 0, 0, 0, 8] [0, 2, 3, 5, 7, 9, 11, 16, 18] [1, 4, 6, 8, 10, 12, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a5_18, a7_9, a9_0, a11_2, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a15_4, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 18, 0, 9, 0, 0, 0, 1, 0, 14, 16, 0, 5, 0, 7] [0, 0, 3, 17, 6, 0, 20, 0, 10, 0, 3, 0, 2, 0, 0, 0, 0, 4, 0, 0, 8] [0, 1, 5, 7, 9, 11, 13, 14, 16, 18] [2, 3, 4, 6, 8, 10, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_18, a7_9, a9_0, a11_1, a13_14, hw2, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_17, a4_6, a6_20, a8_10, hw1, a12_2, a17_4, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 18, 0, 9, 0, 0, 0, 1, 0, 14, 17, 0, 0, 5, 7] [0, 0, 3, 16, 6, 0, 20, 0, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 0, 0, 8] [0, 1, 5, 7, 9, 11, 13, 14, 17, 18] [2, 3, 4, 6, 8, 10, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_18, a7_9, a9_0, a11_1, a13_14, hw2, a17_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_6, a6_20, a8_10, hw1, a12_2, a16_4, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 9, 0, 0, 0, 1, 0, 14, 18, 0, 0, 0, 7] [0, 0, 3, 16, 5, 19, 20, 0, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 0, 6, 8] [0, 1, 7, 9, 11, 13, 14, 18] [2, 3, 4, 5, 6, 8, 10, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_0, a11_1, a13_14, hw2, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_19, a6_20, a8_10, hw1, a12_2, a16_4, a19_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 9, 0, 0, 0, 1, 0, 14, 19, 0, 0, 0, 0, 7] [0, 0, 3, 16, 5, 18, 20, 0, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 8] [0, 1, 7, 9, 11, 13, 14, 19] [2, 3, 4, 5, 6, 8, 10, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_0, a11_1, a13_14, hw2, a19_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a8_10, hw1, a12_2, a16_4, a18_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 9, 0, 0, 0, 1, 0, 14, 20, 0, 0, 0, 0, 0, 7] [0, 0, 3, 16, 5, 18, 21, 0, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 0, 8] [0, 1, 7, 9, 11, 13, 14, 20] [2, 3, 4, 5, 6, 8, 10, 12, 16, 18, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_0, a11_1, a13_14, hw2, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_21, a8_10, hw1, a12_2, a16_4, a18_6, a21_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 0, 0, 0, 0, 9, 0, 0, 0, 1, 0, 14, 21, 0, 0, 0, 0, 0, 0, 7] [0, 0, 3, 16, 5, 18, 20, 0, 10, 0, 3, 0, 2, 0, 0, 0, 4, 0, 6, 0, 8] [0, 1, 7, 9, 11, 13, 14, 21] [2, 3, 4, 5, 6, 8, 10, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_9, a9_0, a11_1, a13_14, hw2, a21_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a8_10, hw1, a12_2, a16_4, a18_6, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 4, 0, 2, 0, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 17 (by norm_num) [4, 5] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 17, 0] [0, 0, 15, 0, 5, 18, 20, 8, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 7] [0, 1, 3, 9, 11, 13, 16, 17] [2, 4, 5, 6, 7, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a9_0, a11_1, a13_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 17, 1] [0, 0, 15, 0, 5, 18, 20, 8, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 7] [0, 1, 3, 9, 11, 13, 16, 17] [2, 4, 5, 6, 7, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a9_0, a11_1, a13_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 18, 20, 8, 9, 10, 5, 0, 0, 0, 0, 0, 0, 0, 6, 0, 7] [0, 13, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 17, 2] [5, 6, 7, 8, 9, 10, 18, 20] [1, 2, 3, 12, 13, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_18, a6_20, a7_8, a8_9, a9_10, hw1, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a12_1, a13_2, a16_17, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 17, 3] [0, 0, 15, 0, 5, 18, 20, 8, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 7] [0, 1, 3, 9, 11, 13, 16, 17] [2, 4, 5, 6, 7, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a9_0, a11_1, a13_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a18_6, a20_7, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 5, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 7] [0, 13, 0, 16, 0, 0, 20, 0, 10, 0, 1, 0, 1, 3, 0, 0, 17, 6, 0, 0, 8] [0, 2, 4, 5, 7, 9, 11, 15, 18] [1, 3, 6, 8, 10, 12, 13, 16, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a7_9, a9_0, a11_2, a15_4, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a6_20, a8_10, a10_1, a12_1, a13_3, a16_17, hw2, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 17, 7] [0, 0, 15, 0, 5, 18, 20, 0, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 8] [0, 1, 3, 7, 9, 11, 13, 16, 17] [2, 4, 5, 6, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a7_9, a9_0, a11_1, a13_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a8_10, hw1, a12_2, a15_4, a18_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 5, 18, 20, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6, 0, 7] [0, 13, 0, 16, 0, 0, 0, 0, 10, 0, 1, 0, 1, 3, 0, 0, 17, 8] [0, 2, 4, 5, 6, 7, 9, 11, 15, 18, 20] [1, 3, 8, 10, 12, 13, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a6_20, a7_9, a9_0, a11_2, a15_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a8_10, a10_1, a12_1, a13_3, a16_17, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 17, 9] [0, 0, 15, 0, 5, 18, 20, 8, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 7] [0, 1, 3, 9, 11, 13, 16, 17] [2, 4, 5, 6, 7, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a9_0, a11_1, a13_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6, 0, 7] [0, 13, 0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 17, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 15, 18, 20] [1, 3, 10, 12, 13, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a10_1, a12_1, a13_3, a16_17, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 17, 11] [0, 0, 15, 0, 5, 18, 20, 8, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 7] [0, 1, 3, 9, 11, 13, 16, 17] [2, 4, 5, 6, 7, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a9_0, a11_1, a13_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6, 0, 7] [0, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 17, 12] [0, 2, 4, 5, 6, 7, 8, 9, 11, 15, 18, 20] [1, 3, 12, 13, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a12_1, a13_3, a16_17, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 17, 13] [0, 0, 15, 0, 5, 18, 20, 8, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 7] [0, 1, 3, 9, 11, 13, 16, 17] [2, 4, 5, 6, 7, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a9_0, a11_1, a13_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 3, 0, 17, 14] [0, 0, 15, 0, 5, 18, 20, 8, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 7] [0, 1, 3, 9, 11, 13, 14, 16, 17] [2, 4, 5, 6, 7, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a9_0, a11_1, a13_3, a14_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 18, 20, 8, 9, 10, 5, 0, 0, 0, 0, 0, 0, 0, 6, 0, 7] [0, 13, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 3, 17, 15] [5, 6, 7, 8, 9, 10, 18, 20] [1, 2, 3, 12, 13, 15, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a5_18, a6_20, a7_8, a8_9, a9_10, hw1, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a12_1, a13_2, a15_3, a16_17, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 17, 16] [0, 0, 15, 0, 5, 18, 20, 8, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 7] [0, 1, 3, 9, 11, 13, 16, 17] [2, 4, 5, 6, 7, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a9_0, a11_1, a13_3, a16_17, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a18_6, a20_7, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 17, 18, 7] [0, 0, 15, 0, 5, 19, 20, 0, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 0, 6, 8] [0, 1, 3, 7, 9, 11, 13, 16, 17, 18] [2, 4, 5, 6, 8, 10, 12, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a7_9, a9_0, a11_1, a13_3, a16_17, hw2, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_19, a6_20, a8_10, hw1, a12_2, a15_4, a19_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 17, 19, 0, 7] [0, 0, 15, 0, 5, 18, 20, 0, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 8] [0, 1, 3, 7, 9, 11, 13, 16, 17, 19] [2, 4, 5, 6, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a7_9, a9_0, a11_1, a13_3, a16_17, hw2, a19_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a8_10, hw1, a12_2, a15_4, a18_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 17, 20, 0, 0, 7] [0, 0, 15, 0, 5, 18, 21, 0, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 0, 8] [0, 1, 3, 7, 9, 11, 13, 16, 17, 20] [2, 4, 5, 6, 8, 10, 12, 15, 18, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a7_9, a9_0, a11_1, a13_3, a16_17, hw2, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_21, a8_10, hw1, a12_2, a15_4, a18_6, a21_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 0, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 17, 21, 0, 0, 0, 7] [0, 0, 15, 0, 5, 18, 20, 0, 10, 0, 5, 0, 2, 0, 0, 4, 0, 0, 6, 0, 8] [0, 1, 3, 7, 9, 11, 13, 16, 17, 21] [2, 4, 5, 6, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a7_9, a9_0, a11_1, a13_3, a16_17, hw2, a21_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_5, a5_18, a6_20, a8_10, hw1, a12_2, a15_4, a18_6, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 6, 0, 2, 0, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [6, 7] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 0] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 1] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 8, 9, 10, 7] [0, 13, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 4, 0, 19, 2] [7, 8, 9, 10] [1, 2, 3, 4, 5, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a12_1, a13_2, a16_4, a18_19, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 3] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 8, 9, 10, 7] [0, 13, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 4, 0, 19, 4] [7, 8, 9, 10] [1, 2, 3, 4, 5, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a12_1, a13_2, a16_4, a18_19, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 5] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 10, 0, 1, 0, 1, 3, 0, 0, 5, 0, 19, 8] [0, 2, 4, 6, 7, 9, 11, 15, 20] [1, 3, 5, 8, 10, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a8_10, a10_1, a12_1, a13_3, a16_5, a18_19, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 9] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 5, 0, 19, 10] [0, 2, 4, 6, 7, 8, 9, 11, 15, 20] [1, 3, 5, 10, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a10_1, a12_1, a13_3, a16_5, a18_19, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 11] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 19, 12] [0, 2, 4, 6, 7, 8, 9, 11, 15, 20] [1, 3, 5, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a12_1, a13_3, a16_5, a18_19, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 13] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 3, 0, 5, 0, 19, 14] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 14, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a14_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 8, 9, 10, 7] [0, 13, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 1, 2, 0, 3, 4, 0, 19, 15] [7, 8, 9, 10] [1, 2, 3, 4, 5, 12, 13, 15, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_9, a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a12_1, a13_2, a15_3, a16_4, a18_19, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 16] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 5, 19, 17] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 17, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a17_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 19, 18] [0, 0, 15, 0, 6, 0, 20, 8, 10, 0, 7, 0, 2, 0, 0, 4, 0, 0, 0, 0, 7] [0, 1, 3, 5, 9, 11, 13, 16, 18, 19] [2, 4, 6, 7, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a9_0, a11_1, a13_3, a16_5, a18_19, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a7_8, a8_10, hw1, a12_2, a15_4, a20_7, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 21, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 10, 0, 1, 0, 1, 3, 0, 0, 5, 0, 19, 20, 8] [0, 2, 4, 6, 7, 9, 11, 15, 21] [1, 3, 5, 8, 10, 12, 13, 16, 18, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_21, a7_9, a9_0, a11_2, a15_4, a21_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a8_10, a10_1, a12_1, a13_3, a16_5, a18_19, hw2, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 10, 0, 1, 0, 1, 3, 0, 0, 5, 0, 19, 21, 0, 8] [0, 2, 4, 6, 7, 9, 11, 15, 20] [1, 3, 5, 8, 10, 12, 13, 16, 18, 19, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a8_10, a10_1, a12_1, a13_3, a16_5, a18_19, hw2, a21_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 8, 0, 2, 0, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 7 (by norm_num) [8, 9] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9] [11, 13, 3, 16, 5, 18, 20, 0, 0, 0, 0, 1, 1, 2, 0, 0, 4, 0, 6, 0, 7] [9, 10] [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_16, a4_5, a5_18, a6_20, hw2, a11_1, a12_1, a13_2, a16_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 1, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9] [0, 13, 3, 16, 5, 18, 20, 2, 0, 0, 0, 0, 1, 2, 0, 0, 4, 0, 6, 0, 7] [9, 10] [1, 2, 3, 4, 5, 6, 7, 12, 13, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a6_20, hw2, a12_1, a13_2, a16_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 3, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9] [0, 13, 3, 16, 5, 18, 20, 4, 0, 0, 0, 0, 1, 2, 0, 0, 4, 0, 6, 0, 7] [9, 10] [1, 2, 3, 4, 5, 6, 7, 12, 13, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a6_20, hw2, a12_1, a13_2, a16_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 5, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9] [0, 13, 3, 16, 5, 18, 20, 6, 0, 0, 0, 0, 1, 2, 0, 0, 4, 0, 6, 0, 7] [9, 10] [1, 2, 3, 4, 5, 6, 7, 12, 13, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a6_20, hw2, a12_1, a13_2, a16_4, a18_6, a20_7, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 10, 0, 0, 1, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 10, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a10_1, a12_1, a13_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9] [0, 13, 3, 16, 5, 18, 20, 11, 0, 0, 0, 1, 1, 2, 0, 0, 4, 0, 6, 0, 7] [9, 10] [1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a6_20, hw2, a11_1, a12_1, a13_2, a16_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 12, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 13, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 14, 0, 0, 0, 0, 1, 3, 3, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 14, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a14_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9] [0, 13, 3, 16, 5, 18, 20, 15, 0, 0, 0, 0, 1, 2, 0, 3, 4, 0, 6, 0, 7] [9, 10] [1, 2, 3, 4, 5, 6, 7, 12, 13, 15, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a9_10, hw1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a6_20, hw2, a12_1, a13_2, a15_3, a16_4, a18_6, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 16, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 17, 0, 0, 0, 0, 1, 3, 0, 0, 5, 5, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 17, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a17_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 18, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 19, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, a19_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 21, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 20, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 21] [1, 3, 5, 7, 12, 13, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_21, a8_9, a9_0, a11_2, a15_4, a21_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, a20_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 21, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7, 0, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw2, a12_1, a13_3, a16_5, a18_7, a21_7, by simp⟩)
  · exact absurd rfl hne
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 14 (by norm_num) [2, 3] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 14 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 3, 16, 5, 18, 20, 8, 9, 10, 11, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [12, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 0] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 20] [0, 1, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_10, hw1, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a1_13, a12_1, a13_14, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 1] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 18, 20] [1, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a12_1, a13_14, hw2, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 0, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 5, 0, 7] [0, 13, 0, 0, 6, 0, 20, 0, 10, 0, 1, 0, 1, 14, 4, 0, 0, 0, 0, 0, 8] [0, 2, 3, 5, 7, 9, 11, 16, 18] [1, 4, 6, 8, 10, 12, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a5_18, a7_9, a9_0, a11_2, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a20_8, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 17 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 17, 0] [0, 13, 0, 0, 0, 18, 20, 8, 10, 0, 1, 0, 1, 14, 5, 0, 0, 0, 6, 0, 7] [0, 2, 3, 9, 11, 16, 17] [1, 5, 6, 7, 8, 10, 12, 13, 14, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a9_0, a11_2, a16_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a5_18, a6_20, a7_8, a8_10, a10_1, a12_1, a13_14, hw2, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6, 0, 7] [0, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 17, 1] [0, 2, 4, 5, 6, 7, 8, 9, 11, 15, 18, 20] [1, 3, 12, 13, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a12_1, a13_3, a16_17, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 18, 20, 8, 9, 0, 0, 1, 0, 14, 5, 0, 0, 0, 6, 0, 7] [0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 17, 2] [0, 1, 5, 6, 7, 8, 9, 11, 13, 14, 18, 20] [2, 3, 12, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_18, a6_20, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a12_2, a16_17, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 18, 20, 8, 9, 0, 0, 1, 0, 14, 5, 0, 0, 0, 6, 0, 7] [0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 17, 3] [0, 1, 5, 6, 7, 8, 9, 11, 13, 14, 18, 20] [2, 3, 12, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_18, a6_20, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a12_2, a16_17, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 5, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 7] [0, 13, 0, 16, 0, 0, 20, 0, 10, 0, 1, 0, 1, 3, 0, 0, 17, 6, 0, 0, 8] [0, 2, 4, 5, 7, 9, 11, 15, 18] [1, 3, 6, 8, 10, 12, 13, 16, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a7_9, a9_0, a11_2, a15_4, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a6_20, a8_10, a10_1, a12_1, a13_3, a16_17, hw3, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 17, 7] [0, 13, 0, 0, 0, 18, 20, 0, 10, 0, 1, 0, 1, 14, 5, 0, 0, 0, 6, 0, 8] [0, 2, 3, 7, 9, 11, 16, 17] [1, 5, 6, 8, 10, 12, 13, 14, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a7_9, a9_0, a11_2, a16_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a5_18, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a18_6, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 5, 18, 20, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6, 0, 7] [0, 13, 0, 16, 0, 0, 0, 0, 10, 0, 1, 0, 1, 3, 0, 0, 17, 8] [0, 2, 4, 5, 6, 7, 9, 11, 15, 18, 20] [1, 3, 8, 10, 12, 13, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a6_20, a7_9, a9_0, a11_2, a15_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a8_10, a10_1, a12_1, a13_3, a16_17, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 17, 9] [0, 13, 0, 0, 0, 18, 20, 8, 10, 0, 1, 0, 1, 14, 5, 0, 0, 0, 6, 0, 7] [0, 2, 3, 9, 11, 16, 17] [1, 5, 6, 7, 8, 10, 12, 13, 14, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a9_0, a11_2, a16_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a5_18, a6_20, a7_8, a8_10, a10_1, a12_1, a13_14, hw2, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6, 0, 7] [0, 13, 0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 17, 10] [0, 2, 4, 5, 6, 7, 8, 9, 11, 15, 18, 20] [1, 3, 10, 12, 13, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a10_1, a12_1, a13_3, a16_17, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 17, 11] [0, 13, 0, 0, 0, 18, 20, 8, 10, 0, 1, 0, 1, 14, 5, 0, 0, 0, 6, 0, 7] [0, 2, 3, 9, 11, 16, 17] [1, 5, 6, 7, 8, 10, 12, 13, 14, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a9_0, a11_2, a16_17, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a5_18, a6_20, a7_8, a8_10, a10_1, a12_1, a13_14, hw2, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 18, 20, 8, 9, 0, 0, 1, 0, 14, 5, 0, 0, 0, 6, 0, 7] [0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 17, 12] [0, 1, 5, 6, 7, 8, 9, 11, 13, 14, 18, 20] [2, 3, 12, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_18, a6_20, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a12_2, a16_17, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 14, 0, 0, 0, 18, 20, 8, 9, 0, 0, 1, 0, 0, 5, 0, 0, 0, 6, 0, 7] [0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 17, 13] [0, 1, 5, 6, 7, 8, 9, 11, 14, 18, 20] [2, 3, 12, 13, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_14, a5_18, a6_20, a7_8, a8_9, a9_0, a11_1, hw2, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a12_2, a13_2, a16_17, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 6, 0, 7] [0, 13, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 0, 17, 14] [0, 2, 4, 5, 6, 7, 8, 9, 11, 15, 18, 20] [1, 3, 12, 13, 14, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a12_1, a13_3, a14_3, a16_17, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 18, 20, 8, 9, 0, 0, 1, 0, 14, 5, 0, 0, 0, 6, 0, 7] [0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 17, 15] [0, 1, 5, 6, 7, 8, 9, 11, 13, 14, 18, 20] [2, 3, 12, 15, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_18, a6_20, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a12_2, a15_3, a16_17, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 18, 20, 8, 9, 0, 0, 1, 0, 14, 5, 0, 0, 0, 6, 0, 7] [0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 17, 16] [0, 1, 5, 6, 7, 8, 9, 11, 13, 14, 18, 20] [2, 3, 12, 16, 17] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a5_18, a6_20, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a12_2, a16_17, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 17, 18, 7] [0, 13, 0, 0, 0, 19, 20, 0, 10, 0, 1, 0, 1, 14, 5, 0, 0, 0, 0, 6, 8] [0, 2, 3, 7, 9, 11, 16, 17, 18] [1, 5, 6, 8, 10, 12, 13, 14, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a7_9, a9_0, a11_2, a16_17, hw3, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a5_19, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a19_6, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 17, 19, 0, 7] [0, 13, 0, 0, 0, 18, 20, 0, 10, 0, 1, 0, 1, 14, 5, 0, 0, 0, 6, 0, 8] [0, 2, 3, 7, 9, 11, 16, 17, 19] [1, 5, 6, 8, 10, 12, 13, 14, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a7_9, a9_0, a11_2, a16_17, hw3, a19_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a5_18, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a18_6, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 17, 20, 0, 0, 7] [0, 13, 0, 0, 0, 18, 21, 0, 10, 0, 1, 0, 1, 14, 5, 0, 0, 0, 6, 0, 0, 8] [0, 2, 3, 7, 9, 11, 16, 17, 20] [1, 5, 6, 8, 10, 12, 13, 14, 18, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a7_9, a9_0, a11_2, a16_17, hw3, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a5_18, a6_21, a8_10, a10_1, a12_1, a13_14, hw2, a18_6, a21_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 17, 21, 0, 0, 0, 7] [0, 13, 0, 0, 0, 18, 20, 0, 10, 0, 1, 0, 1, 14, 5, 0, 0, 0, 6, 0, 8] [0, 2, 3, 7, 9, 11, 16, 17, 21] [1, 5, 6, 8, 10, 12, 13, 14, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a7_9, a9_0, a11_2, a16_17, hw3, a21_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a5_18, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a18_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 7] [0, 13, 0, 0, 0, 0, 20, 0, 10, 0, 1, 0, 1, 14, 6, 0, 0, 0, 0, 0, 8] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 12, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a7_9, a9_0, a11_2, a16_4, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a20_8, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 19 (by norm_num) [6, 7] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 19, 0] [0, 13, 0, 0, 0, 0, 0, 8, 10, 0, 1, 0, 1, 14, 7] [0, 2, 3, 4, 5, 9, 11, 16, 18, 19] [1, 7, 8, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a9_0, a11_2, a16_4, a18_19, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a7_8, a8_10, a10_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 19, 1] [0, 2, 4, 6, 7, 8, 9, 11, 15, 20] [1, 3, 5, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a12_1, a13_3, a16_5, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 19, 2] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a16_4, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 19, 3] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a16_4, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 19, 4] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a16_4, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 19, 5] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a16_4, a18_19, hw3, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 20, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 10, 0, 1, 0, 1, 3, 0, 0, 5, 0, 19, 8] [0, 2, 4, 6, 7, 9, 11, 15, 20] [1, 3, 5, 8, 10, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a8_10, a10_1, a12_1, a13_3, a16_5, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 19, 9] [0, 13, 0, 0, 0, 0, 0, 8, 10, 0, 1, 0, 1, 14, 7] [0, 2, 3, 4, 5, 9, 11, 16, 18, 19] [1, 7, 8, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a9_0, a11_2, a16_4, a18_19, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a7_8, a8_10, a10_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 5, 0, 19, 10] [0, 2, 4, 6, 7, 8, 9, 11, 15, 20] [1, 3, 5, 10, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a10_1, a12_1, a13_3, a16_5, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 19, 11] [0, 13, 0, 0, 0, 0, 0, 8, 10, 0, 1, 0, 1, 14, 7] [0, 2, 3, 4, 5, 9, 11, 16, 18, 19] [1, 7, 8, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a9_0, a11_2, a16_4, a18_19, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a7_8, a8_10, a10_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 19, 12] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a16_4, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 14, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 0, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 0, 19, 13] [0, 1, 7, 8, 9, 11, 14] [2, 3, 4, 5, 12, 13, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_14, a7_8, a8_9, a9_0, a11_1, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a13_2, a16_4, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 20, 8, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 0, 0, 0, 0, 1, 3, 3, 0, 5, 0, 19, 14] [0, 2, 4, 6, 7, 8, 9, 11, 15, 20] [1, 3, 5, 12, 13, 14, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_8, a8_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a12_1, a13_3, a14_3, a16_5, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 4, 0, 19, 15] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 15, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a15_3, a16_4, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 19, 16] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a16_4, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 4, 19, 17] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 16, 17, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a16_4, a17_4, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 8, 9, 0, 0, 1, 0, 14, 7] [0, 0, 3, 16, 5, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 19, 18] [0, 1, 7, 8, 9, 11, 13, 14] [2, 3, 4, 5, 12, 16, 18, 19] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a7_8, a8_9, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a12_2, a16_4, a18_19, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 21, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 10, 0, 1, 0, 1, 3, 0, 0, 5, 0, 19, 20, 8] [0, 2, 4, 6, 7, 9, 11, 15, 21] [1, 3, 5, 8, 10, 12, 13, 16, 18, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_21, a7_9, a9_0, a11_2, a15_4, a21_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a8_10, a10_1, a12_1, a13_3, a16_5, a18_19, hw3, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 20, 9, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 7] [0, 13, 0, 16, 0, 18, 0, 0, 10, 0, 1, 0, 1, 3, 0, 0, 5, 0, 19, 21, 0, 8] [0, 2, 4, 6, 7, 9, 11, 15, 20] [1, 3, 5, 8, 10, 12, 13, 16, 18, 19, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a7_9, a9_0, a11_2, a15_4, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, a8_10, a10_1, a12_1, a13_3, a16_5, a18_19, hw3, a21_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 9, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 10, 0, 1, 0, 1, 14, 8] [0, 2, 3, 4, 5, 6, 7, 9, 11, 16, 18, 20] [1, 8, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a8_10, a10_1, a12_1, a13_14, hw2, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 7 (by norm_num) [8, 9] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 14, 9] [11, 0, 3, 16, 5, 18, 20, 0, 0, 0, 0, 2, 2, 0, 0, 0, 4, 0, 6, 0, 7] [1, 9, 10, 13, 14] [0, 2, 3, 4, 5, 6, 7, 11, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a9_10, a10_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a11_2, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 1, 0, 0, 0, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw3, a12_1, a13_3, a16_5, a18_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 2, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 3, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 4, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 5, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 6, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 10, 0, 0, 1, 0, 1, 3, 0, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 10, 12, 13, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw3, a10_1, a12_1, a13_3, a16_5, a18_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 11, 0, 0, 0, 2, 2, 0, 0, 0, 4, 0, 6, 0, 7] [1, 9, 10, 13, 14] [2, 3, 4, 5, 6, 7, 11, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a9_10, a10_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a11_2, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 12, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 9] [0, 0, 3, 16, 5, 18, 20, 13, 0, 0, 0, 0, 2, 2, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 14] [2, 3, 4, 5, 6, 7, 12, 13, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_14, a9_0, a11_1, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a13_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 15, 0, 6, 0, 20, 0, 9, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 8] [0, 13, 0, 16, 0, 18, 0, 14, 0, 0, 0, 0, 1, 3, 3, 0, 5, 0, 7] [0, 2, 4, 6, 8, 9, 11, 15, 20] [1, 3, 5, 7, 12, 13, 14, 16, 18] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_15, a4_6, a6_20, a8_9, a9_0, a11_2, a15_4, a20_8, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_16, a5_18, hw3, a12_1, a13_3, a14_3, a16_5, a18_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 15, 0, 0, 0, 0, 2, 0, 0, 3, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 15, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a15_3, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 16, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 17, 0, 0, 0, 0, 2, 0, 0, 0, 4, 4, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a17_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 18, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 19, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 6, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a19_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 20, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 14, 9] [0, 0, 3, 16, 5, 18, 20, 21, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 6, 0, 7, 7] [0, 1, 9, 11, 13, 14] [2, 3, 4, 5, 6, 7, 12, 16, 18, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a9_0, a11_1, a13_14, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_16, a4_5, a5_18, a6_20, hw3, a12_2, a16_4, a18_6, a20_7, a21_7, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 14, 10] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 18, 20] [1, 10, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a10_1, a12_1, a13_14, hw2, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 0 (by norm_num) [11, 12] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw3
      interval_cases w
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 0, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 11, 2, 2, 0, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 13, 16, 18] [2, 4, 6, 8, 10, 11, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a1_13, a3_16, a5_18, a7_9, a9_0, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a11_2, a12_2, a15_4, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 16, 5, 18, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 2, 3, 4, 5, 6, 7, 8, 9, 16, 18, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [3, 0, 0, 16, 5, 18, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 3, 4, 5, 6, 7, 8, 9, 16, 18, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [4, 0, 0, 0, 5, 18, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 4, 5, 6, 7, 8, 9, 18, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [5, 0, 0, 0, 0, 18, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 5, 6, 7, 8, 9, 18, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a5_18, a6_20, a7_8, a8_9, a9_0, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [6, 0, 0, 0, 0, 0, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 6, 7, 8, 9, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_20, a7_8, a8_9, a9_0, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [7, 0, 0, 0, 0, 0, 0, 8, 9, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 7, 8, 9] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_9, a9_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [8, 0, 0, 0, 0, 0, 0, 0, 9, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 8, 9] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a8_9, a9_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 13, 3, 16, 5, 18, 20, 8, 10, 0, 1, 0, 1, 2, 0, 0, 4, 0, 6, 0, 7] [0, 9] [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 16, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a9_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_10, a10_1, a12_1, a13_2, a16_4, a18_6, a20_7, by simp⟩)
      · clear hwN hne hlt
        exact fin [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 9, 10] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a9_0, a10_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [13, 0, 3, 16, 5, 18, 20, 8, 9, 0, 0, 0, 0, 2, 0, 0, 4, 0, 6, 0, 7] [0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 11] [0, 2, 3, 4, 5, 6, 7, 8, 9, 13, 16, 18, 20] [1, 11, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a13_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, a11_1, a12_1, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [14, 0, 0, 16, 0, 18, 0, 9, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 7] [0, 13, 15, 0, 6, 0, 20, 0, 10, 0, 1, 0, 1, 2, 0, 4, 0, 0, 0, 0, 8] [0, 3, 5, 7, 9, 14, 16, 18] [1, 2, 4, 6, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_16, a5_18, a7_9, a9_0, a14_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_15, a4_6, a6_20, a8_10, a10_1, a12_1, a13_2, a15_4, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [15, 0, 0, 16, 5, 18, 20, 8, 9, 0, 0, 0, 0, 0, 0, 3, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 3, 4, 5, 6, 7, 8, 9, 15, 16, 18, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a15_3, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [16, 0, 0, 0, 5, 18, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 4, 5, 6, 7, 8, 9, 16, 18, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [17, 0, 0, 0, 5, 18, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 4, 5, 6, 7, 8, 9, 17, 18, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a17_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [18, 0, 0, 0, 0, 0, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 6, 7, 8, 9, 18, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_20, a7_8, a8_9, a9_0, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [19, 0, 0, 0, 0, 0, 20, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 6, 7, 8, 9, 19, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a6_20, a7_8, a8_9, a9_0, a19_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [20, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 7, 8, 9, 20] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_9, a9_0, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [21, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 14, 11] [0, 7, 8, 9, 21] [1, 11, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw3, a7_8, a8_9, a9_0, a21_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a11_1, a12_1, a13_14, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 12] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 18, 20] [1, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a12_1, a13_14, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 8, 9, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 13] [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 18, 20] [1, 12, 13, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_8, a8_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a12_1, a13_14, hw2, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 0, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 5, 0, 7] [0, 13, 0, 0, 6, 0, 20, 0, 10, 0, 1, 0, 1, 14, 15, 4, 0, 0, 0, 0, 8] [0, 2, 3, 5, 7, 9, 11, 16, 18] [1, 4, 6, 8, 10, 12, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a5_18, a7_9, a9_0, a11_2, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a15_4, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 17, 0, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 7] [0, 13, 0, 0, 6, 0, 20, 0, 10, 0, 1, 0, 1, 14, 16, 0, 4, 0, 0, 0, 8] [0, 2, 3, 5, 7, 9, 11, 17, 18] [1, 4, 6, 8, 10, 12, 13, 14, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_17, a5_18, a7_9, a9_0, a11_2, a17_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a16_4, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 0, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 5, 0, 7] [0, 13, 0, 0, 6, 0, 20, 0, 10, 0, 1, 0, 1, 14, 17, 0, 0, 4, 0, 0, 8] [0, 2, 3, 5, 7, 9, 11, 16, 18] [1, 4, 6, 8, 10, 12, 13, 14, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a5_18, a7_9, a9_0, a11_2, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a4_6, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a17_4, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 19, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 0, 7] [0, 13, 0, 0, 0, 0, 20, 0, 10, 0, 1, 0, 1, 14, 18, 0, 0, 0, 6, 0, 8] [0, 2, 3, 4, 5, 7, 9, 11, 16, 19] [1, 6, 8, 10, 12, 13, 14, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_19, a7_9, a9_0, a11_2, a16_4, a19_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a18_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 7] [0, 13, 0, 0, 0, 0, 20, 0, 10, 0, 1, 0, 1, 14, 19, 0, 0, 0, 0, 6, 8] [0, 2, 3, 4, 5, 7, 9, 11, 16, 18] [1, 6, 8, 10, 12, 13, 14, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a7_9, a9_0, a11_2, a16_4, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a6_20, a8_10, a10_1, a12_1, a13_14, hw2, a19_6, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 21, 9, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 10, 0, 1, 0, 1, 14, 20, 0, 0, 0, 0, 0, 8] [0, 2, 3, 4, 5, 6, 7, 9, 11, 16, 18, 21] [1, 8, 10, 12, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_21, a7_9, a9_0, a11_2, a16_4, a18_6, a21_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a8_10, a10_1, a12_1, a13_14, hw2, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 3, 16, 5, 18, 20, 9, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 6, 0, 7] [0, 13, 0, 0, 0, 0, 0, 0, 10, 0, 1, 0, 1, 14, 21, 0, 0, 0, 0, 0, 0, 8] [0, 2, 3, 4, 5, 6, 7, 9, 11, 16, 18, 20] [1, 8, 10, 12, 13, 14, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_3, a3_16, a4_5, a5_18, a6_20, a7_9, a9_0, a11_2, a16_4, a18_6, a20_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a8_10, a10_1, a12_1, a13_14, hw2, a21_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 12, 0, 2, 0, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 14, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 0, 3, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 13, 0, 2, 2, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 14, 16, 18] [2, 4, 6, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_14, a3_16, a5_18, a7_9, a9_0, a11_1, a14_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a13_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 14, 0, 2, 0, 2, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a14_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 15, 0, 2, 0, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 17, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 0, 5, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 16, 0, 2, 0, 0, 4, 4, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 17, 18] [2, 4, 6, 8, 10, 12, 15, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_17, a5_18, a7_9, a9_0, a11_1, a13_3, a17_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a16_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 17, 0, 2, 0, 0, 4, 0, 4, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a17_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 19, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 18, 0, 2, 0, 0, 4, 0, 0, 6, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 19] [2, 4, 6, 8, 10, 12, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_19, a7_9, a9_0, a11_1, a13_3, a16_5, a19_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a18_6, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 19, 0, 2, 0, 0, 4, 0, 0, 0, 6, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a19_6, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 20, 0, 2, 0, 0, 4, 0, 0, 0, 0, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 13, 0, 16, 0, 18, 0, 9, 0, 0, 0, 1, 0, 3, 0, 0, 5, 0, 7] [0, 0, 15, 0, 6, 0, 20, 0, 10, 0, 21, 0, 2, 0, 0, 4, 0, 0, 0, 0, 8, 8] [0, 1, 3, 5, 7, 9, 11, 13, 16, 18] [2, 4, 6, 8, 10, 12, 15, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_16, a5_18, a7_9, a9_0, a11_1, a13_3, a16_5, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_15, a4_6, a6_20, a8_10, hw1, a12_2, a15_4, a20_8, a21_8, by simp⟩)
