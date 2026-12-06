import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30207 : (
  let N : List (List ℕ) := [[2, 11], [0, 8], [4, 5], [7, 14], [5, 6], [6, 13], [1, 7], [0, 1], [0, 9], [2, 10], [0, 2], [2, 12], [2, 4], [3, 6], [6, 7]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 15 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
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
      (1 ∈ A ∧ 3 ∈ B ∧ (∀ v ∈ A, S.getD v 0 ∈ A) ∧ (∀ v ∈ B, T.getD v 0 ∈ B) ∧ (∀ x ∈ A, x ∉ B)) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B hc hmA hmB
    obtain ⟨h3, h5, hA, hB, hd⟩ := hc
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 1 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 3 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 1, fun i => (fun x => T.getD x 0)^[i] 3, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨hmA _ (iA i), hmB _ (iB i)⟩
    · intro i j h
      apply hd _ (iA i)
      simp only at h
      rw [h]
      exact iB j
  have a0_2 : 2 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 2 (by simp [N])
  have a0_11 : 11 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 11 (by simp [N])
  have a1_0 : 0 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 0 (by simp [N])
  have a1_8 : 8 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 8 (by simp [N])
  have a2_4 : 4 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 4 (by simp [N])
  have a2_5 : 5 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 5 (by simp [N])
  have a3_7 : 7 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 7 (by simp [N])
  have a3_14 : 14 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 14 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 6 (by simp [N])
  have a5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have a5_13 : 13 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 13 (by simp [N])
  have a6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by simp [N])
  have a6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 7 (by simp [N])
  have a7_0 : 0 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 0 (by simp [N])
  have a7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 1 (by simp [N])
  have a8_0 : 0 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 0 (by simp [N])
  have a8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by simp [N])
  have a9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 2 (by simp [N])
  have a9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by simp [N])
  have a10_0 : 0 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 0 (by simp [N])
  have a10_2 : 2 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 2 (by simp [N])
  have a11_2 : 2 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 2 (by simp [N])
  have a11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 12 (by simp [N])
  have a12_2 : 2 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 2 (by simp [N])
  have a12_4 : 4 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 4 (by simp [N])
  have a13_3 : 3 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 3 (by simp [N])
  have a13_6 : 6 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 6 (by simp [N])
  have a14_6 : 6 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 6 (by simp [N])
  have a14_7 : 7 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 7 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 7 (by norm_num) [0, 1] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw1
  interval_cases w
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    exact fin [11, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 12, 4] [0, 0, 5, 7, 0, 13, 0, 2, 0, 0, 0, 0, 0, 3] [0, 1, 4, 6, 11, 12] [2, 3, 5, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a4_6, a6_1, a11_12, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_5, a3_7, a5_13, hw1, a13_3, by simp⟩)
  · clear hwN hne hlt
    exact fin [2, 0, 4, 0, 5, 6, 1] [0, 0, 0, 7, 0, 0, 0, 3] [0, 1, 2, 4, 5, 6] [3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, a4_5, a5_6, a6_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, hw1, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 12 (by norm_num) [2, 4] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 12 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0] [0, 0, 0, 7, 5, 6, 7, 4] [0, 1, 11, 12] [3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a11_12, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a4_5, a5_6, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1] [0, 0, 0, 7, 5, 6, 7, 4] [0, 1, 11, 12] [3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a11_12, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a4_5, a5_6, a6_7, hw1, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [11, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 12, 3] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, a7_0, a11_12, hw2, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 6, 0, 1, 0, 9, 2] [11, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 12, 5, 3] [1, 2, 4, 6, 8, 9] [0, 3, 5, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, a5_13, a7_0, a11_12, hw2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 12, 6] [0, 0, 0, 7, 5, 13, 0, 4, 0, 0, 0, 0, 0, 3] [0, 1, 6, 11, 12] [3, 4, 5, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a6_1, a11_12, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a4_5, a5_13, hw1, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [11, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 12, 7] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, a7_0, a11_12, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 8] [0, 0, 0, 7, 5, 6, 7, 4] [0, 1, 8, 11, 12] [3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a8_0, a11_12, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a4_5, a5_6, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 12, 9] [0, 0, 0, 7, 5, 6, 7, 4] [0, 1, 9, 10, 11, 12] [3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a9_10, a10_0, a11_12, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a4_5, a5_6, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 10] [0, 0, 0, 7, 5, 6, 7, 4] [0, 1, 10, 11, 12] [3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a10_0, a11_12, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a4_5, a5_6, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 11] [0, 0, 0, 7, 5, 6, 7, 4] [0, 1, 11, 12] [3, 4, 5, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a11_12, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a4_5, a5_6, a6_7, hw1, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [11, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 12, 13, 3] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, a7_0, a11_12, hw2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 12, 14, 0, 6] [0, 0, 0, 7, 5, 13, 0, 4, 0, 0, 0, 0, 0, 3] [0, 1, 6, 11, 12, 14] [3, 4, 5, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a6_1, a11_12, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a4_5, a5_13, hw1, a13_3, by simp⟩)
  · clear hwN hne hlt
    exact fin [2, 0, 4, 0, 6, 0, 1] [0, 0, 0, 7, 0, 13, 0, 5, 0, 0, 0, 0, 0, 3] [0, 1, 2, 4, 6] [3, 5, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, a4_6, a6_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a5_13, hw1, a13_3, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [2, 0, 4, 0, 0] [0, 0, 0, 7, 0, 0, 7, 6] [0, 1, 2, 4] [3, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [2, 0, 4, 0, 1] [0, 0, 0, 7, 0, 0, 7, 6] [0, 1, 2, 4] [3, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [2, 0, 4, 0, 2] [0, 0, 0, 7, 0, 0, 7, 6] [0, 1, 2, 4] [3, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 5, 0, 0, 6, 1, 0, 9, 2] [11, 0, 0, 7, 3, 0, 0, 0, 0, 0, 0, 12, 4] [1, 2, 5, 6, 8, 9] [0, 3, 4, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, hw2, a7_0, a11_12, a12_4, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 8, 5, 0, 0, 6, 1, 0, 9, 2] [11, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 12, 4] [1, 2, 5, 6, 8, 9] [0, 3, 4, 7, 11, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, hw2, a7_0, a11_12, a12_4, by simp⟩)
    · clear hwN hne hlt
      exact fin [2, 0, 4, 0, 8, 0, 0, 0, 0] [0, 0, 0, 7, 0, 0, 7, 6] [0, 1, 2, 4, 8] [3, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, hw2, a8_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [2, 0, 4, 0, 9, 0, 0, 0, 0, 2] [0, 0, 0, 7, 0, 0, 7, 6] [0, 1, 2, 4, 9] [3, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, hw2, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [2, 0, 4, 0, 10, 0, 0, 0, 0, 0, 0] [0, 0, 0, 7, 0, 0, 7, 6] [0, 1, 2, 4, 10] [3, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, hw2, a10_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [2, 0, 4, 0, 11, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 7, 0, 0, 7, 6] [0, 1, 2, 4, 11] [3, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, hw2, a11_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [2, 0, 4, 0, 12, 0, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 7, 0, 0, 7, 6] [0, 1, 2, 4, 12] [3, 6, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, hw2, a12_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, a6_7, hw1, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 5, 0, 0, 6, 1, 0, 9, 2] [11, 0, 0, 7, 13, 0, 0, 0, 0, 0, 0, 12, 4, 3] [1, 2, 5, 6, 8, 9] [0, 3, 4, 7, 11, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, hw2, a7_0, a11_12, a12_4, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 5, 0, 0, 6, 1, 0, 9, 2] [11, 0, 0, 7, 14, 0, 0, 0, 0, 0, 0, 12, 4, 0, 7] [1, 2, 5, 6, 8, 9] [0, 3, 4, 7, 11, 12, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, hw2, a7_0, a11_12, a12_4, a14_7, by simp⟩)
  · exact absurd rfl hne
  · clear hwN hne hlt
    exact fin [11, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 12, 4] [0, 0, 5, 7, 0, 13, 0, 8, 9, 2, 0, 0, 0, 3] [0, 1, 4, 6, 11, 12] [2, 3, 5, 7, 8, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a4_6, a6_1, a11_12, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_5, a3_7, a5_13, hw1, a8_9, a9_2, a13_3, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 12, 4] [0, 0, 5, 7, 0, 13, 0, 9, 0, 2, 0, 0, 0, 3] [0, 1, 4, 6, 11, 12] [2, 3, 5, 7, 9, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a4_6, a6_1, a11_12, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_5, a3_7, a5_13, hw1, a9_2, a13_3, by simp⟩)
  · clear hwN hne hlt
    exact fin [11, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 12, 4] [0, 0, 5, 7, 0, 13, 0, 10, 0, 0, 2, 0, 0, 3] [0, 1, 4, 6, 11, 12] [2, 3, 5, 7, 10, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a4_6, a6_1, a11_12, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_5, a3_7, a5_13, hw1, a10_2, a13_3, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 0 (by norm_num) [2, 11] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw2
    interval_cases w
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [1, 0] [0, 0, 4, 7, 5, 6, 7, 11, 0, 0, 0, 2] [0, 1] [2, 3, 4, 5, 6, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a11_2, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [3, 0, 0, 7, 0, 0, 0, 0] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_7, a7_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [4, 0, 0, 0, 6, 0, 1] [0, 0, 5, 7, 0, 13, 0, 11, 0, 0, 0, 2, 0, 3] [0, 1, 4, 6] [2, 3, 5, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_0, a4_6, a6_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_5, a3_7, a5_13, hw1, a11_2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 6, 0, 1, 0, 9, 2] [5, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 4, 6, 8, 9] [0, 3, 5, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_7, a5_13, a7_0, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [6, 0, 0, 0, 0, 0, 1] [0, 0, 4, 7, 5, 13, 0, 11, 0, 0, 0, 2, 0, 3] [0, 1, 6] [2, 3, 4, 5, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_0, a6_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_13, hw1, a11_2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [7, 0, 0, 7, 0, 0, 0, 0] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_7, a7_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [8, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 7, 5, 6, 7, 11, 0, 0, 0, 2] [0, 1, 8] [2, 3, 4, 5, 6, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_0, a8_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a11_2, by simp⟩)
    · clear hwN hne hlt
      exact fin [9, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0] [0, 0, 4, 7, 5, 6, 7, 11, 0, 0, 0, 2] [0, 1, 9, 10] [2, 3, 4, 5, 6, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_0, a9_10, a10_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a11_2, by simp⟩)
    · clear hwN hne hlt
      exact fin [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 7, 5, 6, 7, 11, 0, 0, 0, 2] [0, 1, 10] [2, 3, 4, 5, 6, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_0, a10_0, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a11_2, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [12, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 4] [0, 0, 5, 7, 0, 13, 0, 11, 0, 0, 0, 2, 0, 3] [0, 1, 4, 6, 12] [2, 3, 5, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_0, a4_6, a6_1, a12_4, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_5, a3_7, a5_13, hw1, a11_2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [13, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a3_7, a7_0, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [14, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6] [0, 0, 4, 7, 5, 13, 0, 11, 0, 0, 0, 2, 0, 3] [0, 1, 6, 14] [2, 3, 4, 5, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨hw2, a1_0, a6_1, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_13, hw1, a11_2, a13_3, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 11 (by norm_num) [2, 12] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4, 7, 5, 6, 7, 12, 0, 0, 0, 0, 2] [0, 1, 11] [2, 3, 4, 5, 6, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a12_2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 4, 7, 5, 6, 7, 12, 0, 0, 0, 0, 2] [0, 1, 11] [2, 3, 4, 5, 6, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a12_2, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [11, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 3] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, a7_0, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 4] [0, 0, 5, 7, 0, 13, 0, 12, 0, 0, 0, 0, 2, 3] [0, 1, 4, 6, 11] [2, 3, 5, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a4_6, a6_1, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_5, a3_7, a5_13, hw1, a12_2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 6, 0, 1, 0, 9, 2] [11, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 5, 0, 3] [1, 2, 4, 6, 8, 9] [0, 3, 5, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, a5_13, a7_0, hw2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 6] [0, 0, 4, 7, 5, 13, 0, 12, 0, 0, 0, 0, 2, 3] [0, 1, 6, 11] [2, 3, 4, 5, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a6_1, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_13, hw1, a12_2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [11, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7, 11] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, a7_0, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [0, 0, 4, 7, 5, 6, 7, 12, 0, 0, 0, 0, 2] [0, 1, 8, 11] [2, 3, 4, 5, 6, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a8_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a12_2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 9] [0, 0, 4, 7, 5, 6, 7, 12, 0, 0, 0, 0, 2] [0, 1, 9, 10, 11] [2, 3, 4, 5, 6, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a9_10, a10_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a12_2, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10] [0, 0, 4, 7, 5, 6, 7, 12, 0, 0, 0, 0, 2] [0, 1, 10, 11] [2, 3, 4, 5, 6, 7, 12] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a10_0, hw2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_6, a6_7, hw1, a12_2, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 8, 4, 0, 5, 6, 1, 0, 9, 2] [11, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 13, 0, 3] [1, 2, 4, 5, 6, 8, 9] [0, 3, 7, 11, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a1_8, a2_4, a4_5, a5_6, a6_1, a8_9, a9_2, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a3_7, a7_0, hw2, a13_3, by simp⟩)
    · clear hwN hne hlt
      exact fin [11, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 14, 0, 0, 6] [0, 0, 4, 7, 5, 13, 0, 12, 0, 0, 0, 0, 2, 3] [0, 1, 6, 11, 14] [2, 3, 4, 5, 7, 12, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_11, a1_0, a6_1, hw2, a14_6, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a2_4, a3_7, a4_5, a5_13, hw1, a12_2, a13_3, by simp⟩)
  · clear hwN hne hlt
    exact fin [2, 0, 4, 0, 5, 6, 1] [0, 0, 0, 7, 0, 0, 0, 13, 0, 0, 0, 0, 0, 3] [0, 1, 2, 4, 5, 6] [3, 7, 13] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, a4_5, a5_6, a6_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, hw1, a13_3, by simp⟩)
  · clear hwN hne hlt
    exact fin [2, 0, 4, 0, 5, 6, 1] [0, 0, 0, 7, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 7] [0, 1, 2, 4, 5, 6] [3, 7, 14] (by decide) (by simp only [List.forall_mem_cons]; exact ⟨a0_2, a1_0, a2_4, a4_5, a5_6, a6_1, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨a3_7, hw1, a14_7, by simp⟩)
