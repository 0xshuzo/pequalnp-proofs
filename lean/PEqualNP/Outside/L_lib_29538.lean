import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29538 : (
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [17, 18], [7, 19], [8, 9], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7, 18], [6, 7], [7, 8], [9, 10, 21], [9, 10], [0, 10]]
  ∀ M : List (List ℕ), M.length = 23 →
    (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 23 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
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
  have a0_11 : 11 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 11 (by simp [N])
  have a0_12 : 12 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 12 (by simp [N])
  have a1_13 : 13 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 13 (by simp [N])
  have a1_14 : 14 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 14 (by simp [N])
  have a2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have a2_4 : 4 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 4 (by simp [N])
  have a3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have a3_15 : 15 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 15 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_16 : 16 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 16 (by simp [N])
  have a5_17 : 17 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 17 (by simp [N])
  have a5_18 : 18 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 18 (by simp [N])
  have a6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 7 (by simp [N])
  have a6_19 : 19 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 19 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 9 (by simp [N])
  have a8_20 : 20 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 20 (by simp [N])
  have a8_21 : 21 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 21 (by simp [N])
  have a9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by simp [N])
  have a9_22 : 22 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 22 (by simp [N])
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
  have a15_4 : 4 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 4 (by simp [N])
  have a15_5 : 5 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 5 (by simp [N])
  have a16_5 : 5 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 5 (by simp [N])
  have a16_6 : 6 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 6 (by simp [N])
  have a17_6 : 6 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 6 (by simp [N])
  have a17_7 : 7 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 7 (by simp [N])
  have a17_18 : 18 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 18 (by simp [N])
  have a18_6 : 6 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 6 (by simp [N])
  have a18_7 : 7 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 7 (by simp [N])
  have a19_7 : 7 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 7 (by simp [N])
  have a19_8 : 8 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 8 (by simp [N])
  have a20_9 : 9 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 9 (by simp [N])
  have a20_10 : 10 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 10 (by simp [N])
  have a20_21 : 21 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 21 (by simp [N])
  have a21_9 : 9 ∈ M.getD 21 [] := (hM 21 (by norm_num)).1 9 (by simp [N])
  have a21_10 : 10 ∈ M.getD 21 [] := (hM 21 (by norm_num)).1 10 (by simp [N])
  have a22_0 : 0 ∈ M.getD 22 [] := (hM 22 (by norm_num)).1 0 (by simp [N])
  have a22_10 : 10 ∈ M.getD 22 [] := (hM 22 (by norm_num)).1 10 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 12 (by norm_num) [1, 2] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw1
  interval_cases w
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 8, 9, 10, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a9_10, a10_0, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 12] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 12, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, hw1, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 16, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 18, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 20, 10] [11, 0, 0, 0, 0, 0, 0, 0, 21, 22, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 20] [0, 8, 9, 11, 12, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a9_22, a11_12, hw1, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 21] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 1] [11, 0, 0, 15, 0, 17, 0, 8, 20, 10, 0, 12, 3, 0, 0, 5, 0, 7, 0, 0, 9] [1, 2, 4, 6, 13, 16, 19] [0, 3, 5, 7, 8, 9, 10, 11, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 2] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 0, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 1, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 13, 5, 0, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 1, 2, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 0, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 6, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 8, 10] [0, 3, 4, 5, 7, 9, 11, 12, 17, 22] [1, 2, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 7, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 8, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 9, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 10, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 0, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 11, 0, 0, 0, 0, 0, 20, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 12, 17, 22] [1, 2, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 12, 0, 0, 0, 0, 0, 20, 10, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a12_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 13, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 14, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 13, 15, 0, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 1, 2, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 0, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 16, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 8, 10] [0, 3, 4, 5, 7, 9, 11, 12, 17, 22] [1, 2, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3] [11, 13, 17, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [3, 4, 5, 6, 18, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 18, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 19, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 8, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 20, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 3, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 21, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 22, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 4] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 6, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 7, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 8, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 9, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a11_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a12_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 14, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, a14_3, hw3, a20_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 16, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 17, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 18, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 20, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 21, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 22, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 4, 0, 16, 0, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 10] [11, 0, 0, 15, 0, 17, 0, 8, 20, 22, 0, 12, 3, 0, 0, 5, 0, 7, 0, 0, 9, 0, 0] [1, 2, 4, 6, 10, 13, 16, 19] [0, 3, 5, 7, 8, 9, 11, 12, 15, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_4, a4_16, a6_19, a10_1, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_15, a5_17, a7_8, a8_20, a9_22, a11_12, hw1, a15_5, a17_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 4, 0, 16, 0, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 6, 0, 0, 11] [12, 0, 0, 15, 0, 17, 0, 8, 20, 10, 0, 0, 3, 0, 0, 5, 0, 7, 0, 0, 9] [1, 2, 4, 6, 11, 13, 16, 19] [0, 3, 5, 7, 8, 9, 10, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_4, a4_16, a6_19, a11_1, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, hw1, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 13] [11, 14, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 0, 3, 5, 0, 7, 0, 0, 9] [2, 4, 6, 13, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 14, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_14, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a14_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 0, 14] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 14, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 2, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 15] [11, 13, 3, 5, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 6, 15, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a15_4, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 6, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 7, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 9, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a12_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 14, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a14_3, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 16, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 15] [11, 13, 3, 17, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 15, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a15_4, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 18, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 20, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 21, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 22, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 16] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 17] [11, 13, 3, 15, 0, 18, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 0, 7, 0, 9] [4, 6, 16, 17, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_18, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 18] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 18, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 20, 9, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 21, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a20_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_21, a10_1, a13_3, a15_5, a17_7, a21_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 21, 0, 9, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a21_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9] [1, 3, 4, 5, 6, 13, 17, 19] [0, 2, 8, 9, 10, 11, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a8_20, a9_10, a10_0, a11_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 1, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 0, 0, 1] [11, 0, 5, 0, 0, 17, 0, 8, 20, 10, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 9] [1, 3, 4, 6, 13, 16, 19] [0, 2, 5, 7, 8, 9, 10, 11, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_16, a6_19, a13_3, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 6, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 10] [0, 4, 5, 7, 9, 11, 12, 17, 22] [1, 2, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, hw2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 6, 0, 1] [11, 0, 7, 0, 0, 0, 0, 8, 20, 10, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9] [1, 3, 4, 5, 6, 13, 17, 19] [0, 2, 7, 8, 9, 10, 11, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_8, a8_20, a9_10, a10_0, a11_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 8, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 6, 0, 1] [11, 0, 9, 0, 0, 0, 0, 0, 20, 10, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9] [1, 3, 4, 5, 6, 13, 17, 19] [0, 2, 8, 9, 10, 11, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a8_20, a9_10, a10_0, a11_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 10, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 11, 0, 0, 0, 0, 0, 20, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 12, 17, 22] [1, 2, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a4_5, a5_17, a6_7, a7_9, a9_22, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 6, 0, 1] [11, 0, 12, 0, 0, 0, 0, 0, 20, 10, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 9] [1, 3, 4, 5, 6, 13, 17, 19] [0, 2, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a8_20, a9_10, a10_0, a11_2, a12_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 13, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 14, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 0, 0, 1] [11, 0, 15, 0, 0, 17, 0, 8, 20, 10, 0, 2, 0, 0, 0, 5, 0, 7, 0, 0, 9] [1, 3, 4, 6, 13, 16, 19] [0, 2, 5, 7, 8, 9, 10, 11, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_16, a6_19, a13_3, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_2, a15_5, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 16, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 1, 10] [0, 4, 5, 7, 9, 11, 12, 17, 22] [1, 2, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a16_6, hw2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 6, 1] [11, 0, 17, 0, 0, 0, 0, 8, 20, 10, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 9] [1, 3, 4, 5, 6, 13, 18, 19] [0, 2, 7, 8, 9, 10, 11, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_18, a6_19, a13_3, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_8, a8_20, a9_10, a10_0, a11_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 6, 0, 1] [11, 0, 18, 0, 0, 0, 0, 8, 20, 10, 0, 2, 0, 0, 0, 0, 0, 0, 7, 0, 9] [1, 3, 4, 5, 6, 13, 17, 19] [0, 2, 7, 8, 9, 10, 11, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_8, a8_20, a9_10, a10_0, a11_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 19, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, hw2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 20, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 21, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 6, 0, 1] [11, 0, 22, 0, 0, 0, 0, 0, 20, 10, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 3, 4, 5, 6, 13, 17, 19] [0, 2, 8, 9, 10, 11, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a8_20, a9_10, a10_0, a11_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 2] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 0, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 1, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 13, 5, 0, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 1, 2, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 6, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 8, 10] [0, 4, 5, 7, 9, 11, 12, 17, 22] [1, 2, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 7, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 8, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 9, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 10, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 11, 0, 0, 0, 0, 0, 20, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 12, 17, 22] [1, 2, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a4_5, a5_17, a6_7, a7_9, a9_22, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 12, 0, 0, 0, 0, 0, 20, 10, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a12_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 13, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 14, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 13, 15, 0, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 1, 2, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 16, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 8, 10] [0, 4, 5, 7, 9, 11, 12, 17, 22] [1, 2, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3] [11, 13, 17, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [3, 4, 5, 6, 18, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 18, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 19, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 8, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 20, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 21, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 22, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 4] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 3, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_15, a8_20, a10_1, a13_2, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 6, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 7, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 8, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 9, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a11_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a12_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 14, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, a14_3, hw3, a20_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 16, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 17, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 18, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 20, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 21, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 22, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 3, 4, 5, 6, 10, 13, 17, 19] [0, 2, 8, 9, 11, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a10_1, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a8_20, a9_22, a11_2, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 1, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 16, 0, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 6, 0, 0, 10] [11, 0, 5, 0, 0, 17, 0, 8, 20, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 9, 0, 0] [1, 3, 4, 6, 10, 13, 16, 19] [0, 2, 5, 7, 8, 9, 11, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_16, a6_19, a10_1, a13_3, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_17, a7_8, a8_20, a9_22, a11_2, a17_7, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 6, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 8, 10] [0, 4, 5, 7, 9, 11, 12, 17, 22] [1, 2, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 6, 0, 10] [11, 0, 7, 0, 0, 0, 0, 8, 20, 22, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 3, 4, 5, 6, 10, 13, 17, 19] [0, 2, 7, 8, 9, 11, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a10_1, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_8, a8_20, a9_22, a11_2, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 8, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 6, 0, 10] [11, 0, 9, 0, 0, 0, 0, 0, 20, 22, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 3, 4, 5, 6, 10, 13, 17, 19] [0, 2, 8, 9, 11, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a10_1, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a8_20, a9_22, a11_2, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 10, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 11, 0, 0, 0, 0, 0, 20, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 12, 17, 22] [1, 2, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a4_5, a5_17, a6_7, a7_9, a9_22, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 6, 0, 10] [11, 0, 12, 0, 0, 0, 0, 0, 20, 22, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 3, 4, 5, 6, 10, 13, 17, 19] [0, 2, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a10_1, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a8_20, a9_22, a11_2, a12_2, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 13, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 14, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 16, 0, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 6, 0, 0, 10] [11, 0, 15, 0, 0, 17, 0, 8, 20, 22, 0, 2, 0, 0, 0, 5, 0, 7, 0, 0, 9, 0, 0] [1, 3, 4, 6, 10, 13, 16, 19] [0, 2, 5, 7, 8, 9, 11, 15, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_16, a6_19, a10_1, a13_3, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a5_17, a7_8, a8_20, a9_22, a11_2, a15_5, a17_7, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 16, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 8, 10] [0, 4, 5, 7, 9, 11, 12, 17, 22] [1, 2, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 18, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 6, 10] [11, 0, 17, 0, 0, 0, 0, 8, 20, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 9, 0, 0] [1, 3, 4, 5, 6, 10, 13, 18, 19] [0, 2, 7, 8, 9, 11, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_18, a6_19, a10_1, a13_3, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_8, a8_20, a9_22, a11_2, a17_7, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 6, 0, 10] [11, 0, 18, 0, 0, 0, 0, 8, 20, 22, 0, 2, 0, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0] [1, 3, 4, 5, 6, 10, 13, 17, 19] [0, 2, 7, 8, 9, 11, 18, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a10_1, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a7_8, a8_20, a9_22, a11_2, a18_7, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 19, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 8, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 20, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 21, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 6, 0, 10] [11, 0, 22, 0, 0, 0, 0, 0, 20, 22, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 3, 4, 5, 6, 10, 13, 17, 19] [0, 2, 8, 9, 11, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_4, a4_5, a5_17, a6_19, a10_1, a13_3, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, hw3, a8_20, a9_22, a11_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 11] [12, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 0, 1, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 11, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 12, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a12_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 13] [11, 14, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 0, 3, 5, 0, 7, 0, 0, 9] [2, 4, 6, 13, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 14, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_14, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a14_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 0, 14] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 14, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 3, 2, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 15] [11, 13, 3, 5, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 6, 15, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a15_4, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 6, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 7, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 9, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a12_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 14, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a14_3, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 16, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 15] [11, 13, 3, 17, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 15, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a15_4, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 18, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 20, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 21, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 22, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 16] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 17] [11, 13, 3, 15, 0, 18, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 0, 7, 0, 9] [4, 6, 16, 17, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_18, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 18] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 18, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 20, 9, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 21, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a20_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_21, a10_1, a13_3, a15_5, a17_7, a21_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 21, 0, 9, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a21_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 1] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 5, 0, 0, 0, 0, 7, 0, 0, 9] [1, 2, 3, 4, 6, 13, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 2] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 5, 0, 0, 0, 0, 7, 0, 0, 9] [2, 3, 4, 6, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 5, 0, 0, 0, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 4] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 5, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 3, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 17, 22] [1, 2, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_15, a8_20, a10_1, a13_2, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 6, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 7, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 8, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 9, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a11_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a12_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 14, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, a14_3, hw3, a20_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 16, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 17, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 18, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 20, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 21, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 22, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 16, 0, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 10] [11, 0, 0, 0, 0, 17, 0, 8, 20, 22, 0, 12, 5, 0, 0, 0, 0, 7, 0, 0, 9, 0, 0] [1, 2, 3, 4, 6, 10, 13, 16, 19] [0, 5, 7, 8, 9, 11, 12, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_16, a6_19, a10_1, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_22, a11_12, hw1, a17_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 16, 0, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 6, 0, 0, 11] [12, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 9] [1, 2, 3, 4, 6, 11, 13, 16, 19] [0, 5, 7, 8, 9, 10, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_16, a6_19, a11_1, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a5_17, a7_8, a8_20, a9_10, a10_0, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 13] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 5, 0, 0, 0, 0, 7, 0, 0, 9] [2, 3, 4, 6, 13, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 0, 14] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 5, 0, 0, 0, 0, 7, 0, 0, 9] [2, 3, 4, 6, 14, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_16, a6_19, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 15] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 5, 0, 0, 0, 0, 7, 0, 0, 9] [4, 6, 15, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a15_4, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 16] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 17] [11, 13, 3, 15, 0, 18, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 0, 7, 0, 9] [4, 6, 16, 17, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_18, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 18] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 18, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 20, 9, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 21, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a20_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_21, a10_1, a13_3, a15_5, a17_7, a21_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 21, 0, 9, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a21_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 18 (by norm_num) [6, 7] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 18 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 22 (by norm_num) [0, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 22 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 2, 0, 0, 0, 7, 0, 0, 0, 0, 1] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [1, 2, 3, 4, 5, 7, 9, 13, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a13_2, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 2] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 3] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [3, 4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 4] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 6] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [6, 7, 8, 9, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, a9_22, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [8, 9, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a8_20, a9_22, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 9] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 9, 0, 22, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 0, 0, 11] [12, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 8, 10] [1, 2, 3, 4, 5, 7, 9, 11, 13, 17, 22] [0, 6, 8, 10, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a11_1, a13_2, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a6_19, a8_20, a10_0, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9, 0, 12] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [6, 7, 8, 9, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, a9_22, hw1, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 2, 0, 0, 0, 7, 0, 0, 0, 0, 13] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 13, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a13_2, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 2, 0, 0, 7, 0, 0, 0, 0, 14] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 14, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a14_2, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 4, 0, 7, 0, 0, 0, 0, 15] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 15, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a15_4, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 16] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 16, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a16_5, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 17] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 18] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 18, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, a18_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 0, 19] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [7, 8, 9, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_20, a9_22, a19_7, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 9, 0, 20] [11, 0, 0, 0, 0, 0, 19, 0, 21, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 0, 10] [4, 5, 7, 9, 17, 20, 22] [0, 6, 8, 10, 11, 12, 19, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, a20_9, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_21, a10_0, a11_12, hw1, a19_8, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 9, 21] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 21, 22] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, a21_9, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 18, 1] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 13, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 2] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 3] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 4] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 5] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 0, 3, 0, 5, 0, 18, 8, 0, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a13_3, a15_5, a17_18, hw2, a20_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 7 (by norm_num) [8, 9] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 16, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6] [0, 13, 0, 15, 0, 17, 0, 0, 20, 10, 1, 0, 0, 3, 0, 5, 0, 18, 9, 0, 9] [0, 2, 4, 6, 7, 11, 16] [1, 3, 5, 8, 9, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, hw3, a11_2, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a9_10, a10_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [1, 2, 3, 4, 5, 7, 13, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [2, 3, 4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [3, 4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 2, 0, 5, 0, 18, 9, 0, 9] [4, 6, 7, 16] [0, 1, 2, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_7, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 10, 0, 0, 1, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 22, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0] [1, 2, 3, 4, 5, 7, 10, 13, 17] [0, 6, 8, 9, 11, 12, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a10_1, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_22, a11_12, hw1, a19_8, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 11, 0, 0, 0, 1, 0, 2, 0, 0, 0, 7] [12, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 0, 6, 0, 0, 0, 0, 0, 0, 8, 9] [1, 2, 3, 4, 5, 7, 11, 13, 17] [0, 6, 8, 9, 10, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a11_1, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a6_19, a8_20, a9_10, a10_0, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 0, 16, 0, 7, 12, 0, 0, 0, 0, 2, 0, 0, 0, 6] [11, 13, 0, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 3, 0, 5, 0, 18, 9, 0, 9] [2, 4, 6, 7, 12, 16] [0, 1, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_7, hw3, a12_2, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [2, 3, 4, 5, 7, 13, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, hw3, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 14, 0, 0, 0, 0, 0, 0, 2, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [2, 3, 4, 5, 7, 14, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, hw3, a14_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 7, 15, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a15_4, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 7, 16, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a16_5, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 7, 17, 18] [0, 6, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a17_7, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 7, 19, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 7] [11, 13, 3, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 2, 0, 5, 0, 18, 9, 0, 9] [4, 6, 7, 16, 19] [0, 1, 2, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_7, hw3, a16_6, a19_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 20, 0, 0, 1, 0, 0, 2, 0, 0, 0, 7, 0, 0, 10] [11, 0, 0, 0, 0, 0, 19, 0, 21, 22, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 0, 9, 0] [1, 2, 3, 4, 5, 7, 10, 13, 17, 20] [0, 6, 8, 9, 11, 12, 19, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a10_1, a13_2, a17_7, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_21, a9_22, a11_12, hw1, a19_8, a21_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 21, 0, 0, 1, 0, 0, 2, 0, 0, 0, 7, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 19, 0, 20, 22, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0] [1, 2, 3, 4, 5, 7, 10, 13, 17, 21] [0, 6, 8, 9, 11, 12, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a10_1, a13_2, a17_7, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_22, a11_12, hw1, a19_8, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 16, 0, 7, 22, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 10, 1, 0, 0, 3, 0, 5, 0, 18, 9, 0, 9] [0, 2, 4, 6, 7, 11, 16, 22] [1, 3, 5, 8, 9, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, hw3, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a9_10, a10_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 10] [11, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18] [0, 6, 7, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 11] [12, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 11, 13, 17, 18] [0, 6, 7, 8, 9, 10, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a6_7, a7_8, a8_20, a9_10, a10_0, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 1, 3, 0, 5, 0, 18, 12, 0, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 12, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a12_1, a13_3, a15_5, a17_18, hw2, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 18, 13] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 13, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 18, 14] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 14, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a14_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 18, 15] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 15, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a15_4, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 18, 16] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 16, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a16_5, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 17] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 0, 3, 0, 5, 0, 18, 19, 8, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 13, 15, 17, 18, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a13_3, a15_5, a17_18, hw2, a19_8, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 20, 0, 10] [11, 0, 0, 0, 0, 0, 7, 8, 21, 22, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18, 20] [0, 6, 7, 8, 9, 11, 12, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_21, a9_22, a11_12, hw1, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 21, 0, 0, 10] [11, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18, 21] [0, 6, 7, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 9 (by norm_num) [10, 22] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 7, 8, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 10, 13, 17, 18, 22] [0, 6, 7, 8, 9, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a22_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, hw3, a11_12, hw1, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 9, 0, 1, 0, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [1, 2, 3, 4, 5, 7, 9, 13, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 0, 9, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [3, 4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [6, 7, 8, 9, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 20, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [8, 9, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a8_20, hw3, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 9, 0, 11, 0, 1, 0, 2, 0, 0, 0, 7] [12, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 8, 10] [1, 2, 3, 4, 5, 7, 9, 11, 13, 17] [0, 6, 8, 10, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a11_1, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a6_19, a8_20, a10_0, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 12, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [6, 7, 8, 9, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, hw3, hw1, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 13, 0, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 13, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 14, 0, 0, 0, 0, 2, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 14, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a14_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 15, 0, 0, 0, 0, 0, 4, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 15, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a15_4, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 16, 0, 0, 0, 0, 0, 0, 5, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 16, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a16_5, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 7, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 18] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 20, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [7, 8, 9, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_20, hw3, a19_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 20, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 9] [11, 0, 0, 0, 0, 0, 19, 0, 21, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 0, 10] [4, 5, 7, 9, 17, 20] [0, 6, 8, 10, 11, 12, 19, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, a20_9, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_21, a10_0, a11_12, hw1, a19_8, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 21, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 9] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 7, 9, 17, 21] [0, 6, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, a21_9, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · simp at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 7, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 7, 8, 9, 10, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a7_8, a8_20, a9_10, a10_0, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 16, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 18, 19] [0, 7, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 20, 10] [11, 0, 0, 0, 0, 0, 0, 8, 21, 22, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 20] [0, 7, 8, 9, 11, 12, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_21, a9_22, a11_12, hw1, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 12, 7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 21] [0, 7, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 8, 9, 10, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a9_10, a10_0, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 16, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 18, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 20, 10] [11, 0, 0, 0, 0, 0, 0, 0, 21, 22, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 20] [0, 8, 9, 11, 12, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a9_22, a11_12, hw1, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 8, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 21] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 8, 9, 10, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a9_10, a10_0, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 16, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 18, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 20, 10] [11, 0, 0, 0, 0, 0, 0, 0, 21, 22, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 20] [0, 8, 9, 11, 12, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a9_22, a11_12, hw1, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 9, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 21] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 22 (by norm_num) [0, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 22 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [1, 2, 3, 4, 5, 6, 7, 9, 13, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a13_2, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [2, 3, 4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [3, 4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 10] [0, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8] [0, 1, 2, 3, 4, 5, 6, 10, 11, 13, 17, 19] [8, 9, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_0, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a8_20, a9_22, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 9, 0, 22, 0, 1, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10] [1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17, 22] [0, 8, 10, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_1, a13_2, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a10_0, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 10] [0, 13, 0, 15, 0, 17, 0, 8, 20, 22, 0, 0, 1, 3, 0, 5, 0, 7, 0, 0, 9, 0, 12] [0, 2, 4, 6, 10, 11, 16, 19] [1, 3, 5, 7, 8, 9, 12, 13, 15, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a10_0, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_22, a12_1, a13_3, a15_5, a17_7, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [2, 3, 4, 5, 6, 7, 9, 13, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a13_2, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [2, 3, 4, 5, 6, 7, 9, 14, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a14_2, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 15, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a15_4, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 5, 6, 0, 0, 0, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 16, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a16_5, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 18, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, a18_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 19] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 19, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, a19_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 9, 0, 20] [11, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 20, 22] [0, 8, 10, 11, 12, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, a20_9, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a10_0, a11_12, hw1, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 9, 21] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 10] [4, 5, 6, 7, 9, 17, 21, 22] [0, 8, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, a21_9, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a20_10, by simp⟩)
      · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 8, 9, 10, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a9_10, a10_0, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 16, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 18, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 20, 9, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 21, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a20_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_21, a10_1, a13_3, a15_5, a17_7, a21_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 21, 0, 9, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a21_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 11] [12, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 0, 1, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 11, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 12, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a12_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 16, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 18, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 20, 10] [11, 0, 0, 0, 0, 0, 0, 0, 21, 22, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 20] [0, 8, 9, 11, 12, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a9_22, a11_12, hw1, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 11, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 21] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · exact absurd rfl hne
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 14, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 0, 1] [11, 0, 0, 15, 0, 17, 0, 8, 20, 10, 0, 12, 13, 3, 0, 5, 0, 7, 0, 0, 9] [1, 2, 4, 6, 14, 16, 19] [0, 3, 5, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, a2_4, a4_16, a6_19, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 2] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 0, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 14, 1, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 13, 17, 22] [1, 2, 8, 10, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a13_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a8_20, a10_1, a14_2, a20_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 13, 5, 0, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 1, 2, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 0, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 14, 6, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 8, 10] [0, 3, 4, 5, 7, 9, 11, 12, 13, 17, 22] [1, 2, 6, 8, 10, 14, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a13_3, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a6_19, a8_20, a10_1, a14_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 7, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 14, 8, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 13, 17, 22] [1, 2, 8, 10, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a13_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a8_20, a10_1, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 9, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 14, 10, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 13, 17, 22] [1, 2, 8, 10, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a13_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a8_20, a10_1, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 0, 13, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 14, 11, 0, 0, 0, 0, 0, 20, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 12, 13, 17, 22] [1, 2, 8, 10, 11, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, hw1, a13_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a8_20, a10_1, a11_1, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 12, 0, 0, 0, 0, 0, 20, 10, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a12_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 13, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 14, 14, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 13, 17, 22] [1, 2, 8, 10, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a13_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a8_20, a10_1, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 13, 15, 0, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 1, 2, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 0, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 14, 16, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 0, 2, 0, 6, 0, 0, 8, 10] [0, 3, 4, 5, 7, 9, 11, 12, 13, 17, 22] [1, 2, 6, 8, 10, 14, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a13_3, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a6_19, a8_20, a10_1, a14_2, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3] [11, 13, 17, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [3, 4, 5, 6, 18, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 18, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 14, 19, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 8, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 13, 17, 22] [1, 2, 8, 10, 14, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a13_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a8_20, a10_1, a14_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 14, 20, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 13, 17, 22] [1, 2, 8, 10, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a13_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a8_20, a10_1, a14_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 13, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 14, 21, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 13, 17, 22] [1, 2, 8, 10, 14, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a13_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, hw3, a8_20, a10_1, a14_2, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 22, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 4] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 6, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 7, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 8, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 9, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a11_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a12_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 14, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, a14_3, hw3, a20_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 16, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 17, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 18, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 20, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 21, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 22, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 14, 4, 0, 16, 0, 19, 0, 0, 0, 1, 0, 0, 0, 2, 0, 6, 0, 0, 10] [11, 0, 0, 15, 0, 17, 0, 8, 20, 22, 0, 12, 13, 3, 0, 5, 0, 7, 0, 0, 9, 0, 0] [1, 2, 4, 6, 10, 14, 16, 19] [0, 3, 5, 7, 8, 9, 11, 12, 13, 15, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, a2_4, a4_16, a6_19, a10_1, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_15, a5_17, a7_8, a8_20, a9_22, a11_12, hw1, a13_3, a15_5, a17_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 14, 4, 0, 16, 0, 19, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 0, 0, 11] [12, 0, 0, 15, 0, 17, 0, 8, 20, 10, 0, 0, 13, 3, 0, 5, 0, 7, 0, 0, 9] [1, 2, 4, 6, 11, 14, 16, 19] [0, 3, 5, 7, 8, 9, 10, 12, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_14, a2_4, a4_16, a6_19, a11_1, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, hw1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 13] [11, 14, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 0, 3, 5, 0, 7, 0, 0, 9] [2, 4, 6, 13, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 14, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_14, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a14_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 0, 14] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 14, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 2, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 15] [11, 13, 3, 5, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 6, 15, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a15_4, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 6, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 7, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 9, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a12_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 14, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a14_3, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 16, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 15] [11, 13, 3, 17, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 15, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a15_4, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 18, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 20, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 21, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 22, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 16] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 17] [11, 13, 3, 15, 0, 18, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 0, 7, 0, 9] [4, 6, 16, 17, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_18, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 18] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 18, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 20, 9, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 21, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a20_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_21, a10_1, a13_3, a15_5, a17_7, a21_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 21, 0, 9, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a21_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 1] [11, 0, 0, 15, 0, 17, 0, 8, 20, 10, 0, 12, 14, 0, 3, 5, 0, 7, 0, 0, 9] [1, 2, 4, 6, 13, 16, 19] [0, 3, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a14_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 2] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 0, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 1, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 14, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a14_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 13, 5, 0, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 1, 2, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 0, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 6, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 8, 10] [0, 3, 4, 5, 7, 9, 11, 12, 14, 17, 22] [1, 2, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a14_3, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 7, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 8, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 14, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a14_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 9, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 10, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 14, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a14_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 0, 14, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 11, 0, 0, 0, 0, 0, 20, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 12, 14, 17, 22] [1, 2, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, hw1, a14_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 12, 0, 0, 0, 0, 0, 20, 10, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a12_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 13, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 14, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a14_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 14, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a14_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 13, 15, 0, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 1, 2, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 0, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 16, 0, 0, 0, 19, 0, 20, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 8, 10] [0, 3, 4, 5, 7, 9, 11, 12, 14, 17, 22] [1, 2, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a7_9, a9_22, a11_12, hw1, a14_3, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_2, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3] [11, 13, 17, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [3, 4, 5, 6, 18, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 18, 0, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [3, 4, 5, 6, 17, 19] [0, 1, 2, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 19, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 8, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 14, 17, 22] [1, 2, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a14_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 20, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 14, 17, 22] [1, 2, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a14_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 12, 14, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 21, 0, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12, 14, 17, 22] [1, 2, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a14_3, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_2, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 13, 22, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 17, 19] [0, 1, 2, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 4] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 6, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 7, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 8, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 9, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a11_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a12_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 14, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, a14_3, hw3, a20_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 16, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 17, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 18, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 20, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 21, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 22, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 4, 0, 16, 0, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 10] [11, 0, 0, 15, 0, 17, 0, 8, 20, 22, 0, 12, 14, 0, 3, 5, 0, 7, 0, 0, 9, 0, 0] [1, 2, 4, 6, 10, 13, 16, 19] [0, 3, 5, 7, 8, 9, 11, 12, 14, 15, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_4, a4_16, a6_19, a10_1, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_15, a5_17, a7_8, a8_20, a9_22, a11_12, hw1, a14_3, a15_5, a17_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 4, 0, 16, 0, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 6, 0, 0, 11] [12, 0, 0, 15, 0, 17, 0, 8, 20, 10, 0, 0, 14, 0, 3, 5, 0, 7, 0, 0, 9] [1, 2, 4, 6, 11, 13, 16, 19] [0, 3, 5, 7, 8, 9, 10, 12, 14, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_4, a4_16, a6_19, a11_1, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, hw1, a14_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 13] [11, 14, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 0, 3, 5, 0, 7, 0, 0, 9] [2, 4, 6, 13, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 14, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_14, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a14_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 0, 14] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 14, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 2, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 15] [11, 13, 3, 5, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 6, 15, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a15_4, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 6, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 7, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 9, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a12_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 14, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a14_3, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 16, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 15] [11, 13, 3, 17, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 15, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a15_4, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 18, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 20, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 21, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 22, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 16] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 17] [11, 13, 3, 15, 0, 18, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 0, 7, 0, 9] [4, 6, 16, 17, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_18, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 18] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 18, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 20, 9, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 21, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a20_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_21, a10_1, a13_3, a15_5, a17_7, a21_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 21, 0, 9, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a21_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 1] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 15, 0, 0, 5, 0, 7, 0, 0, 9] [1, 2, 3, 4, 6, 13, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 2] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 15, 0, 0, 5, 0, 7, 0, 0, 9] [2, 3, 4, 6, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 3] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 15, 0, 0, 5, 0, 7, 0, 0, 9] [3, 4, 6, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 4] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 6, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 7, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 8, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 9, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a11_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a12_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 14, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, a14_3, hw3, a20_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 16, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 17, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 18, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 20, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 21, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 22, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 16, 0, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 6, 0, 0, 10] [11, 0, 0, 0, 0, 17, 0, 8, 20, 22, 0, 12, 15, 0, 0, 5, 0, 7, 0, 0, 9, 0, 0] [1, 2, 3, 4, 6, 10, 13, 16, 19] [0, 5, 7, 8, 9, 11, 12, 15, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_16, a6_19, a10_1, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_22, a11_12, hw1, a15_5, a17_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 16, 0, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 6, 0, 0, 11] [12, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 0, 15, 0, 0, 5, 0, 7, 0, 0, 9] [1, 2, 3, 4, 6, 11, 13, 16, 19] [0, 5, 7, 8, 9, 10, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_16, a6_19, a11_1, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a5_17, a7_8, a8_20, a9_10, a10_0, hw1, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 13] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 15, 0, 0, 5, 0, 7, 0, 0, 9] [2, 3, 4, 6, 13, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_16, a6_19, a13_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 0, 14] [11, 0, 0, 0, 0, 17, 0, 8, 20, 10, 0, 12, 15, 0, 0, 5, 0, 7, 0, 0, 9] [2, 3, 4, 6, 14, 16, 19] [0, 5, 7, 8, 9, 10, 11, 12, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_16, a6_19, a14_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a5_17, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 3 (by norm_num) [4, 15] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 3 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 0, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 1, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 15, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0] [0, 13, 3, 2, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 15, 17, 22] [1, 2, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a15_4, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, hw3, a8_20, a10_1, a13_2, a20_10, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 15] [11, 13, 3, 5, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 6, 15, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a15_4, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 6, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 7, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 8, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 9, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 10, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 11, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a11_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 12, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a12_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 13, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 14, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a14_3, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 16, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 0, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a6_19, a8_20, a10_1, a13_3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 15] [11, 13, 3, 17, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 15, 18, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a15_4, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a17_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 18, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a18_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 19, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 20, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 21, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, hw3, a8_20, a10_1, a13_3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 13, 3, 22, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 15, 17, 19] [0, 1, 2, 3, 8, 9, 10, 11, 13, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, hw3, a8_20, a9_10, a10_0, a11_1, a13_2, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 16] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 17] [11, 13, 3, 15, 0, 18, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 0, 7, 0, 9] [4, 6, 16, 17, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_18, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 18] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 18, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 20, 9, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 21, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a20_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_21, a10_1, a13_3, a15_5, a17_7, a21_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 21, 0, 9, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a21_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 18 (by norm_num) [6, 7] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 18 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 22 (by norm_num) [0, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 22 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 2, 0, 0, 0, 7, 0, 0, 0, 0, 1] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [1, 2, 3, 4, 5, 7, 9, 13, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a13_2, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 2] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 3] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [3, 4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 4] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 5] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 6] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [6, 7, 8, 9, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, a9_22, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [8, 9, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a8_20, a9_22, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 9] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 9, 0, 22, 0, 1, 0, 2, 0, 0, 0, 7, 0, 0, 0, 0, 11] [12, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 0, 16, 0, 0, 0, 6, 0, 0, 8, 10] [1, 2, 3, 4, 5, 7, 9, 11, 13, 17, 22] [0, 6, 8, 10, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a11_1, a13_2, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a6_19, a8_20, a10_0, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 0, 16, 0, 0, 0, 6, 0, 0, 0, 9, 0, 12] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [6, 7, 8, 9, 12, 16, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, a9_22, hw1, a16_6, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 2, 0, 0, 0, 7, 0, 0, 0, 0, 13] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 13, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a13_2, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 2, 0, 0, 7, 0, 0, 0, 0, 14] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 14, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, a9_22, a14_2, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 4, 0, 7, 0, 0, 0, 0, 15] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 15, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a15_4, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 9, 0, 16] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [6, 7, 8, 9, 16, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, a9_22, a16_6, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 17] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 18] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 18, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, a18_7, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 0, 19] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [7, 8, 9, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_20, a9_22, a19_7, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 9, 0, 20] [11, 0, 0, 0, 0, 0, 19, 0, 21, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 0, 10] [4, 5, 7, 9, 17, 20, 22] [0, 6, 8, 10, 11, 12, 16, 19, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, a20_9, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_21, a10_0, a11_12, hw1, a16_6, a19_8, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 9, 21] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 21, 22] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, a9_22, a17_7, a21_9, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 18, 1] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [1, 2, 3, 4, 5, 13, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 2] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [2, 3, 4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 3] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [3, 4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 4] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 5] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 0, 3, 0, 5, 0, 18, 8, 0, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a13_3, a15_5, a17_18, hw2, a20_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 7 (by norm_num) [8, 9] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 16, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6] [0, 13, 0, 15, 0, 17, 0, 0, 20, 10, 1, 0, 0, 3, 0, 5, 0, 18, 9, 0, 9] [0, 2, 4, 6, 7, 11, 16] [1, 3, 5, 8, 9, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, hw3, a11_2, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a9_10, a10_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [1, 2, 3, 4, 5, 7, 13, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [2, 3, 4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [3, 4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 2, 0, 5, 0, 18, 9, 0, 9] [4, 6, 7, 16] [0, 1, 2, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_7, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 10, 0, 0, 1, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 22, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9, 0, 0] [1, 2, 3, 4, 5, 7, 10, 13, 17] [0, 6, 8, 9, 11, 12, 16, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a10_1, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_22, a11_12, hw1, a16_6, a19_8, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 11, 0, 0, 0, 1, 0, 2, 0, 0, 0, 7] [12, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 0, 16, 0, 0, 0, 6, 0, 0, 8, 9] [1, 2, 3, 4, 5, 7, 11, 13, 17] [0, 6, 8, 9, 10, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a11_1, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a6_19, a8_20, a9_10, a10_0, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 0, 16, 0, 7, 12, 0, 0, 0, 0, 2, 0, 0, 0, 6] [11, 13, 0, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 3, 0, 5, 0, 18, 9, 0, 9] [2, 4, 6, 7, 12, 16] [0, 1, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_7, hw3, a12_2, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [2, 3, 4, 5, 7, 13, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, hw3, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 14, 0, 0, 0, 0, 0, 0, 2, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [2, 3, 4, 5, 7, 14, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, hw3, a14_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [4, 5, 7, 15, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a15_4, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 7, 16, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 13, 3, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 2, 0, 5, 0, 18, 9, 0, 9] [4, 6, 7, 16] [0, 1, 2, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_7, hw3, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [4, 5, 7, 17] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9] [4, 5, 7, 17, 18] [0, 6, 8, 9, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, hw3, a17_7, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 7, 19, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 7] [11, 13, 3, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 2, 0, 5, 0, 18, 9, 0, 9] [4, 6, 7, 16, 19] [0, 1, 2, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_7, hw3, a16_6, a19_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 20, 0, 0, 1, 0, 0, 2, 0, 0, 0, 7, 0, 0, 10] [11, 0, 0, 0, 0, 0, 19, 0, 21, 22, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 0, 9, 0] [1, 2, 3, 4, 5, 7, 10, 13, 17, 20] [0, 6, 8, 9, 11, 12, 16, 19, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a10_1, a13_2, a17_7, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_21, a9_22, a11_12, hw1, a16_6, a19_8, a21_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 21, 0, 0, 1, 0, 0, 2, 0, 0, 0, 7, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 19, 0, 20, 22, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 9, 0, 0] [1, 2, 3, 4, 5, 7, 10, 13, 17, 21] [0, 6, 8, 9, 11, 12, 16, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, hw3, a10_1, a13_2, a17_7, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a9_22, a11_12, hw1, a16_6, a19_8, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 16, 0, 7, 22, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 10, 1, 0, 0, 3, 0, 5, 0, 18, 9, 0, 9] [0, 2, 4, 6, 7, 11, 16, 22] [1, 3, 5, 8, 9, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, hw3, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a9_10, a10_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 10] [11, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18] [0, 6, 7, 8, 9, 11, 12, 16, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_22, a11_12, hw1, a16_6, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 11] [12, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 0, 16, 0, 0, 0, 6, 0, 0, 0, 9] [1, 2, 3, 4, 5, 11, 13, 17, 18] [0, 6, 7, 8, 9, 10, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a6_7, a7_8, a8_20, a9_10, a10_0, hw1, a16_6, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 1, 3, 0, 5, 0, 18, 12, 0, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 12, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a12_1, a13_3, a15_5, a17_18, hw2, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 18, 13] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [2, 3, 4, 5, 13, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 18, 14] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [2, 3, 4, 5, 14, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a14_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 18, 15] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [4, 5, 15, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a15_4, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 18, 16] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 9] [4, 5, 16, 17, 18] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a16_5, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 12, 16, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0] [0, 13, 3, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 10] [0, 4, 5, 6, 7, 9, 11, 12, 16, 17, 22] [1, 2, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a4_5, a5_17, a6_7, a7_9, a9_22, a11_12, hw1, a16_5, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_15, a8_20, a10_1, a13_2, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 6, 0, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 18, 16] [11, 13, 3, 15, 0, 0, 0, 8, 20, 10, 0, 1, 0, 2, 0, 7, 0, 0, 0, 0, 9] [4, 5, 16, 17, 18] [0, 1, 2, 3, 7, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a16_5, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 8, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 18, 16] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 9, 0, 0, 0, 0, 9] [4, 5, 16, 17, 18] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a16_5, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 10, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 1, 0, 3, 0, 11, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 12, 17, 22] [1, 3, 8, 10, 11, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a12_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a11_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 1, 3, 0, 12, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 12, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a12_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 13, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 3, 14, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 14, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, a14_3, hw3, a20_10, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 16, 6, 0, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 18, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 17, 0, 6, 0, 8, 10] [0, 2, 4, 5, 7, 9, 11, 18, 22] [1, 3, 6, 8, 10, 13, 15, 17, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_18, a7_9, a9_22, a11_2, a18_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a17_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 0, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 19, 0, 20, 0, 1, 0, 0, 3, 0, 18, 0, 0, 6, 8, 10] [0, 2, 4, 5, 7, 9, 11, 17, 22] [1, 3, 6, 8, 10, 13, 15, 18, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a7_9, a9_22, a11_2, a17_7, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a6_19, a8_20, a10_1, a13_3, hw3, a18_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 19, 0, 0, 0, 8, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 20, 0, 0, 0, 0, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 5, 17, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 0, 0, 0, 20, 0, 1, 0, 0, 3, 0, 21, 0, 0, 0, 0, 10, 10] [0, 2, 4, 5, 6, 7, 9, 11, 17, 22] [1, 3, 8, 10, 13, 15, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_2, a17_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a8_20, a10_1, a13_3, hw3, a20_10, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 18, 16] [11, 13, 3, 15, 0, 0, 0, 0, 20, 10, 0, 1, 0, 2, 0, 22, 0, 0, 0, 0, 9, 0, 0] [4, 5, 16, 17, 18] [0, 1, 2, 3, 8, 9, 10, 11, 13, 15, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a16_5, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a8_20, a9_10, a10_0, a11_1, a13_2, hw3, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 17] [11, 0, 0, 0, 0, 0, 7, 8, 20, 10, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [4, 5, 17, 18] [0, 6, 7, 8, 9, 10, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a16_6, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 0, 3, 0, 5, 0, 18, 19, 8, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 13, 15, 17, 18, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a13_3, a15_5, a17_18, hw2, a19_8, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 20, 0, 10] [11, 0, 0, 0, 0, 0, 7, 8, 21, 22, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18, 20] [0, 6, 7, 8, 9, 11, 12, 16, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_21, a9_22, a11_12, hw1, a16_6, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 21, 0, 0, 10] [11, 0, 0, 0, 0, 0, 7, 8, 20, 22, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18, 21] [0, 6, 7, 8, 9, 11, 12, 16, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, a9_22, a11_12, hw1, a16_6, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 9 (by norm_num) [10, 22] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 7, 8, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 0, 9] [1, 2, 3, 4, 5, 10, 13, 17, 18, 22] [0, 6, 7, 8, 9, 11, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a22_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_7, a7_8, a8_20, hw3, a11_12, hw1, a16_6, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 9, 0, 1, 0, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [1, 2, 3, 4, 5, 7, 9, 13, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 0, 9, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [3, 4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [6, 7, 8, 9, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, hw3, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 20, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [8, 9, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a8_20, hw3, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 9, 0, 11, 0, 1, 0, 2, 0, 0, 0, 7] [12, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 0, 16, 0, 0, 0, 6, 0, 0, 8, 10] [1, 2, 3, 4, 5, 7, 9, 11, 13, 17] [0, 6, 8, 10, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a11_1, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a6_19, a8_20, a10_0, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 12, 0, 0, 16, 0, 0, 0, 6, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [6, 7, 8, 9, 12, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, hw3, hw1, a16_6, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 13, 0, 0, 0, 2, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 13, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a13_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 0, 9, 0, 14, 0, 0, 0, 0, 2, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [2, 3, 4, 5, 7, 9, 14, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a7_9, hw3, a14_2, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 15, 0, 0, 0, 0, 0, 4, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 15, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a15_4, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 7, 8, 20, 16, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [6, 7, 8, 9, 16, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a6_7, a7_8, a8_20, hw3, a16_6, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 7, 7] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 18] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, a18_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 20, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [7, 8, 9, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_20, hw3, a19_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 20, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 9] [11, 0, 0, 0, 0, 0, 19, 0, 21, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 0, 10] [4, 5, 7, 9, 17, 20] [0, 6, 8, 10, 11, 12, 16, 19, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, a20_9, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_21, a10_0, a11_12, hw1, a16_6, a19_8, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 0, 9, 0, 21, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 9] [11, 0, 0, 0, 0, 0, 19, 0, 20, 0, 0, 12, 16, 0, 0, 0, 6, 0, 0, 8, 10] [4, 5, 7, 9, 17, 21] [0, 6, 8, 10, 11, 12, 16, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a7_9, hw3, a17_7, a21_9, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a6_19, a8_20, a10_0, a11_12, hw1, a16_6, a19_8, a20_10, by simp⟩)
      · simp at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 1] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [1, 2, 3, 4, 5, 6, 13, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_18, a6_19, a13_2, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 2] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [2, 3, 4, 5, 6, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [3, 4, 5, 6, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 18, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 6, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 18, 19] [0, 7, 8, 9, 11, 12, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_18, a6_19, a10_1, a13_2, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_22, a11_12, hw1, a17_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 18, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 6, 11] [12, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 0, 17, 0, 0, 0, 0, 7, 0, 0, 9] [1, 2, 3, 4, 5, 6, 11, 13, 18, 19] [0, 7, 8, 9, 10, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_18, a6_19, a11_1, a13_2, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a7_8, a8_20, a9_10, a10_0, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 13] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [2, 3, 4, 5, 6, 13, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_18, a6_19, a13_2, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 14] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [2, 3, 4, 5, 6, 14, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_18, a6_19, a14_2, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 15] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 15, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a15_4, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 6, 16] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 16, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a16_5, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 17] [11, 13, 3, 15, 0, 18, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 0, 7, 0, 9] [4, 6, 16, 17, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_18, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 18] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9] [4, 5, 6, 18, 19] [0, 7, 8, 9, 10, 11, 12, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_18, a6_19, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a17_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 18, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 6, 20, 10] [11, 0, 0, 0, 0, 0, 0, 8, 21, 22, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 18, 19, 20] [0, 7, 8, 9, 11, 12, 17, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_18, a6_19, a10_1, a13_2, a18_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_21, a9_22, a11_12, hw1, a17_7, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 18, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 6, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 12, 17, 0, 0, 0, 0, 7, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 18, 19, 21] [0, 7, 8, 9, 11, 12, 17, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_18, a6_19, a10_1, a13_2, a18_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_22, a11_12, hw1, a17_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [2, 3, 4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [3, 4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 7, 8, 9, 11, 12, 18, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_22, a11_12, hw1, a18_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 0, 18, 0, 0, 0, 0, 0, 7, 0, 9] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 7, 8, 9, 10, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a7_8, a8_20, a9_10, a10_0, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 15, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 16, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9] [4, 5, 6, 17, 19] [0, 7, 8, 9, 10, 11, 12, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a18_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 18] [11, 13, 3, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 2, 0, 5, 0, 7, 0, 0, 9] [4, 6, 16, 18, 19] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_19, a16_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 20, 10] [11, 0, 0, 0, 0, 0, 0, 8, 21, 22, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 20] [0, 7, 8, 9, 11, 12, 18, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_21, a9_22, a11_12, hw1, a18_7, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 12, 18, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 21] [0, 7, 8, 9, 11, 12, 18, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_22, a11_12, hw1, a18_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 18 (by norm_num) [6, 7] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 18 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 22 (by norm_num) [0, 10] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 22 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [1, 2, 3, 4, 5, 6, 7, 9, 13, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a13_2, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [3, 4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [8, 9, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a8_20, a9_22, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 9, 0, 22, 0, 1, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 8, 10] [1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17, 22] [0, 8, 10, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a11_1, a13_2, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a10_0, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 0, 19, 0, 0, 0, 0, 0, 0, 7, 9, 0, 12] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [7, 8, 9, 12, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_20, a9_22, hw1, a19_7, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 6, 7, 9, 13, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a13_2, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 6, 7, 9, 14, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, a9_22, a14_2, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 15, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a15_4, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 5, 6, 0, 0, 0, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 16, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a16_5, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 18, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, a18_6, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 0] [0, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 0, 19] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18] [7, 8, 9, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_20, a9_22, a19_7, a20_9, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 9, 0, 20] [11, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 0, 10] [4, 5, 6, 7, 9, 17, 20, 22] [0, 8, 10, 11, 12, 19, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, a20_9, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a10_0, a11_12, hw1, a19_8, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 9, 21] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 21, 22] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, a9_22, a17_6, a21_9, hw3, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 18, 1] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [1, 2, 3, 4, 5, 13, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 2] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [2, 3, 4, 5, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 3] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [3, 4, 5, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 4] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [4, 5, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 5] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [4, 5, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 0, 3, 0, 5, 0, 18, 8, 0, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a13_3, a15_5, a17_18, hw2, a20_10, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 7 (by norm_num) [8, 9] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 16, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6] [0, 13, 0, 15, 0, 17, 0, 0, 20, 10, 1, 0, 0, 3, 0, 5, 0, 18, 9, 0, 9] [0, 2, 4, 6, 7, 11, 16] [1, 3, 5, 8, 9, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, hw3, a11_2, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a9_10, a10_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [1, 2, 3, 4, 5, 6, 7, 13, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, hw3, a13_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [2, 3, 4, 5, 6, 7, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [3, 4, 5, 6, 7, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_7, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 6, 7, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 6, 7, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 6, 7, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 10, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 10, 13, 17] [0, 8, 9, 11, 12, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, hw3, a10_1, a13_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a19_8, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 11, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6] [12, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 0, 19, 0, 0, 0, 0, 0, 0, 8, 9] [1, 2, 3, 4, 5, 6, 7, 11, 13, 17] [0, 8, 9, 10, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, hw3, a11_1, a13_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a9_10, a10_0, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 4, 0, 16, 0, 7, 12, 0, 0, 0, 0, 2, 0, 0, 0, 6] [11, 13, 0, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 3, 0, 5, 0, 18, 9, 0, 9] [2, 4, 6, 7, 12, 16] [0, 1, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_7, hw3, a12_2, a16_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [2, 3, 4, 5, 6, 7, 13, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, hw3, a13_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 14, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [2, 3, 4, 5, 6, 7, 14, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, hw3, a14_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 15, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 6, 7, 15, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, hw3, a15_4, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 16, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 6, 7, 16, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, hw3, a16_5, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 6, 7, 17] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9] [4, 5, 6, 7, 17, 18] [0, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, hw3, a17_6, a18_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a19_8, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 16, 0, 7, 19, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 7] [11, 13, 3, 15, 0, 17, 0, 0, 20, 10, 0, 1, 0, 2, 0, 5, 0, 18, 9, 0, 9] [4, 6, 7, 16, 19] [0, 1, 2, 3, 5, 8, 9, 10, 11, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_16, a6_7, hw3, a16_6, a19_7, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_15, a5_17, a8_20, a9_10, a10_0, a11_1, a13_2, a15_5, a17_18, hw2, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 20, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 21, 22, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 0, 9, 0] [1, 2, 3, 4, 5, 6, 7, 10, 13, 17, 20] [0, 8, 9, 11, 12, 19, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, hw3, a10_1, a13_2, a17_6, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a9_22, a11_12, hw1, a19_8, a21_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 21, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0] [1, 2, 3, 4, 5, 6, 7, 10, 13, 17, 21] [0, 8, 9, 11, 12, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, hw3, a10_1, a13_2, a17_6, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a19_8, a20_9, a22_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 0, 4, 0, 16, 0, 7, 22, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 10, 1, 0, 0, 3, 0, 5, 0, 18, 9, 0, 9] [0, 2, 4, 6, 7, 11, 16, 22] [1, 3, 5, 8, 9, 10, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, hw3, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a9_10, a10_1, a13_3, a15_5, a17_18, hw2, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9, 0, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18] [0, 7, 8, 9, 11, 12, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_22, a11_12, hw1, a19_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 11] [12, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 0, 19, 0, 0, 0, 0, 0, 0, 7, 9] [1, 2, 3, 4, 5, 11, 13, 17, 18] [0, 7, 8, 9, 10, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a7_8, a8_20, a9_10, a10_0, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 1, 3, 0, 5, 0, 18, 12, 0, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 12, 13, 15, 17, 18, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a12_1, a13_3, a15_5, a17_18, hw2, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 18, 13] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [2, 3, 4, 5, 13, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a13_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 18, 14] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [2, 3, 4, 5, 14, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a14_2, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 18, 15] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [4, 5, 15, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a15_4, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 18, 16] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [4, 5, 16, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a16_5, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 17] [11, 0, 0, 0, 0, 0, 0, 8, 20, 10, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [4, 5, 17, 18] [0, 7, 8, 9, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a17_18, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_10, a10_0, a11_12, hw1, a19_7, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 7, 9, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 0, 20, 0, 1, 0, 0, 3, 0, 5, 0, 18, 19, 8, 10] [0, 2, 4, 6, 7, 9, 11, 16, 22] [1, 3, 5, 8, 10, 13, 15, 17, 18, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_7, a7_9, a9_22, a11_2, a16_6, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a8_20, a10_1, a13_3, a15_5, a17_18, hw2, a19_8, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 20, 0, 10] [11, 0, 0, 0, 0, 0, 0, 8, 21, 22, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 0, 9, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18, 20] [0, 7, 8, 9, 11, 12, 19, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_21, a9_22, a11_12, hw1, a19_7, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 21, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 22, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9, 0, 0] [1, 2, 3, 4, 5, 10, 13, 17, 18, 21] [0, 7, 8, 9, 11, 12, 19, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, a9_22, a11_12, hw1, a19_7, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 9 (by norm_num) [10, 22] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 9 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 10] [11, 0, 0, 0, 0, 0, 0, 8, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 7, 9] [1, 2, 3, 4, 5, 10, 13, 17, 18, 22] [0, 7, 8, 9, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a10_1, a13_2, a17_18, hw2, a22_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a7_8, a8_20, hw3, a11_12, hw1, a19_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 9, 0, 1, 0, 0, 0, 2, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [1, 2, 3, 4, 5, 6, 7, 9, 13, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, hw3, a13_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 6, 7, 9, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 4, 5, 17, 7, 9, 0, 3, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [3, 4, 5, 6, 7, 9, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_7, a7_9, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 5, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 7, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 20, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [8, 9, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a8_20, hw3, a20_9, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 13, 3, 4, 5, 17, 7, 9, 0, 11, 0, 1, 0, 2, 0, 0, 0, 6] [12, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 8, 10] [1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17] [0, 8, 10, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, hw3, a11_1, a13_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a10_0, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 20, 12, 0, 0, 19, 0, 0, 0, 0, 0, 0, 7, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [7, 8, 9, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_20, hw3, hw1, a19_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 13, 0, 0, 0, 2, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 6, 7, 9, 13, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, hw3, a13_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 4, 5, 17, 7, 9, 0, 14, 0, 0, 0, 0, 2, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [2, 3, 4, 5, 6, 7, 9, 14, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_7, a7_9, hw3, a14_2, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 15, 0, 0, 0, 0, 0, 4, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 15, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a15_4, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 16, 0, 0, 0, 0, 0, 0, 5, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 16, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a16_5, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a17_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 18, 0, 0, 0, 0, 0, 0, 0, 6, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 18] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a17_6, a18_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [11, 13, 3, 4, 5, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 18, 22, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 20, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9] [0, 1, 2, 3, 4, 5, 11, 13, 17, 18, 22] [7, 8, 9, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a2_3, a3_4, a4_5, a5_17, a11_1, a13_2, a17_18, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a7_8, a8_20, hw3, a19_7, a20_9, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 20, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 9] [11, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 0, 10] [4, 5, 6, 7, 9, 17, 20] [0, 8, 10, 11, 12, 19, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a17_6, a20_9, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a10_0, a11_12, hw1, a19_8, a21_10, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 17, 7, 9, 0, 21, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 9] [11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 12, 19, 0, 0, 0, 0, 0, 0, 8, 10] [4, 5, 6, 7, 9, 17, 21] [0, 8, 10, 11, 12, 19, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_7, a7_9, hw3, a17_6, a21_9, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a10_0, a11_12, hw1, a19_8, a20_10, by simp⟩)
      · simp at hwN
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 9] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 8, 9, 10, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a9_10, a10_0, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 15, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 16, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9] [4, 5, 6, 17, 18, 19] [0, 8, 9, 10, 11, 12, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 20, 9, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 21, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a20_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_21, a10_1, a13_3, a15_5, a17_7, a21_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 20, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 21] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [2, 3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 8, 9, 11, 12, 20, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 8, 9, 10, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a9_10, a10_0, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [2, 3, 4, 5, 6, 14, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [4, 5, 6, 15, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [4, 5, 6, 16, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 9, 9] [4, 5, 6, 17, 18, 19] [0, 8, 9, 10, 11, 12, 20, 21] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a21_9, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 20, 10] [11, 0, 0, 0, 0, 0, 0, 0, 21, 22, 0, 12, 21, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 20] [0, 8, 9, 11, 12, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a9_22, a11_12, hw1, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 21, 0, 9, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a21_9, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 19 (by norm_num) [7, 8] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 1] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a3_4, a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 22, 0, 2, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 0, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 10] [0, 2, 4, 6, 9, 11, 16, 19, 22] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a9_22, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a10_1, a13_3, a15_5, a17_7, a20_10, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 6, 0, 11] [12, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 11, 13, 17, 19] [0, 8, 9, 10, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a11_1, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_12, a8_20, a9_10, a10_0, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 12] [11, 13, 0, 15, 0, 17, 0, 8, 20, 10, 0, 1, 0, 3, 0, 5, 0, 7, 0, 0, 9] [2, 4, 6, 12, 16, 19] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a4_16, a6_19, a12_2, a16_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_0, a11_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 13] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 13, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a13_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 3, 4, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 14] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 14, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a2_3, a3_4, a4_5, a5_17, a6_19, a14_2, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 15] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 15, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a15_4, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 16] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 16, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a16_5, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 17] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 5, 17, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 18] [11, 0, 0, 0, 0, 0, 0, 0, 20, 10, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 17, 18, 19] [0, 8, 9, 10, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a4_5, a5_17, a6_19, a17_6, a18_6, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_10, a10_0, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 20, 10] [11, 0, 0, 0, 0, 0, 0, 0, 21, 22, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 20] [0, 8, 9, 11, 12, 21, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a20_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_21, a9_22, a11_12, hw1, a21_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 13, 3, 4, 5, 17, 19, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 6, 0, 21, 0, 10] [11, 0, 0, 0, 0, 0, 0, 0, 20, 22, 0, 12, 22, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0] [1, 2, 3, 4, 5, 6, 10, 13, 17, 19, 21] [0, 8, 9, 11, 12, 20, 22] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a2_3, a3_4, a4_5, a5_17, a6_19, a10_1, a13_2, a17_6, hw2, a21_10, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a8_20, a9_22, a11_12, hw1, a20_9, a22_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 4, 0, 16, 0, 19, 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 22, 0, 0, 0] [0, 13, 0, 15, 0, 17, 0, 8, 20, 10, 1, 0, 0, 3, 0, 5, 0, 7, 0, 0, 9] [0, 2, 4, 6, 11, 16, 19, 22] [1, 3, 5, 7, 8, 9, 10, 13, 15, 17, 20] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a2_4, a4_16, a6_19, a11_2, a16_6, hw2, a22_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a1_13, a3_15, a5_17, a7_8, a8_20, a9_10, a10_1, a13_3, a15_5, a17_7, a20_9, by simp⟩)
