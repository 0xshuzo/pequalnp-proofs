import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30790

theorem fmc {α : Type} {p : α → Prop} {a : α} {l : List α} :
    (∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x := List.forall_mem_cons

end PEqualNP.Outside.L_lib_30790

open PEqualNP.Outside.L_lib_30790

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30790 : (
  let N : List (List ℕ) := [[1, 2], [2, 3], [3, 11], [12, 13], [5, 6], [6, 14], [7, 15, 20], [8, 9], [9, 16], [10, 17], [18, 19], [3, 4], [4, 5, 13], [4, 5], [6, 7], [7, 8], [9, 10], [0, 10], [0, 1, 19], [0, 1], [7, 8]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have ex : ∀ v, v < 21 → ∀ K : List ℕ, K.length ≤ 2 → ∃ w ∈ M.getD v [], w ∉ K := by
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
      (5 ∈ A ∧ 9 ∈ B ∧ (∀ v ∈ A, S.getD v 0 ∈ A) ∧ (∀ v ∈ B, T.getD v 0 ∈ B) ∧ (∀ x ∈ A, x ∉ B)) →
      (∀ v ∈ A, S.getD v 0 ∈ M.getD v []) → (∀ v ∈ B, T.getD v 0 ∈ M.getD v []) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T A B hc hmA hmB
    obtain ⟨h3, h5, hA, hB, hd⟩ := hc
    have iA : ∀ i, (fun x => S.getD x 0)^[i] 5 ∈ A := by
      intro i; induction i with
      | zero => exact h3
      | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
    have iB : ∀ i, (fun x => T.getD x 0)^[i] 9 ∈ B := by
      intro i; induction i with
      | zero => exact h5
      | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
    refine ⟨fun i => (fun x => S.getD x 0)^[i] 5, fun i => (fun x => T.getD x 0)^[i] 9, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨hmA _ (iA i), hmB _ (iB i)⟩
    · intro i j h
      apply hd _ (iA i)
      simp only at h
      rw [h]
      exact iB j
  have a0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 1 (by simp [N])
  have a0_2 : 2 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 2 (by simp [N])
  have a1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have a1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by simp [N])
  have a2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have a2_11 : 11 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 11 (by simp [N])
  have a3_12 : 12 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 12 (by simp [N])
  have a3_13 : 13 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 13 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have a4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 6 (by simp [N])
  have a5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have a5_14 : 14 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 14 (by simp [N])
  have a6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 7 (by simp [N])
  have a6_15 : 15 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 15 (by simp [N])
  have a6_20 : 20 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 20 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have a7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 9 (by simp [N])
  have a8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by simp [N])
  have a8_16 : 16 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 16 (by simp [N])
  have a9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by simp [N])
  have a9_17 : 17 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 17 (by simp [N])
  have a10_18 : 18 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 18 (by simp [N])
  have a10_19 : 19 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 19 (by simp [N])
  have a11_3 : 3 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 3 (by simp [N])
  have a11_4 : 4 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 4 (by simp [N])
  have a12_4 : 4 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 4 (by simp [N])
  have a12_5 : 5 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 5 (by simp [N])
  have a12_13 : 13 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 13 (by simp [N])
  have a13_4 : 4 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 4 (by simp [N])
  have a13_5 : 5 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 5 (by simp [N])
  have a14_6 : 6 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 6 (by simp [N])
  have a14_7 : 7 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 7 (by simp [N])
  have a15_7 : 7 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 7 (by simp [N])
  have a15_8 : 8 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 8 (by simp [N])
  have a16_9 : 9 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 9 (by simp [N])
  have a16_10 : 10 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 10 (by simp [N])
  have a17_0 : 0 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 0 (by simp [N])
  have a17_10 : 10 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 10 (by simp [N])
  have a18_0 : 0 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 0 (by simp [N])
  have a18_1 : 1 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 1 (by simp [N])
  have a18_19 : 19 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 19 (by simp [N])
  have a19_0 : 0 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 0 (by simp [N])
  have a19_1 : 1 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 1 (by simp [N])
  have a20_7 : 7 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 7 (by simp [N])
  have a20_8 : 8 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 8 (by simp [N])
  obtain ⟨w, hw1, hwN⟩ := ex 7 (by norm_num) [8, 9] (by decide)
  obtain ⟨hlt, hne⟩ := (hM 7 (by norm_num)).2.1 w hw1
  interval_cases w
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 12, 0, 14, 0, 0, 0, 0, 0, 0, 5, 0, 7] [0, 0, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 19, 2] [0, 1, 3, 5, 7, 12, 14] [2, 4, 6, 8, 9, 10, 11, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 3] [1, 2, 11, 0, 1, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 0, 14, 0, 0, 0, 0, 0, 0, 5, 0, 7] [0, 0, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 4] [0, 1, 2, 3, 5, 7, 12, 14] [4, 6, 8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 6] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 7] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 1, 6, 7, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [0, 1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 1, 6, 7, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [0, 1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 1, 6, 7, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [0, 1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 0, 14, 0, 0, 0, 0, 0, 0, 5, 0, 7] [0, 0, 0, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 19, 11] [0, 1, 2, 3, 5, 7, 12, 14] [4, 6, 8, 9, 10, 11, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 12] [1, 2, 3, 13, 1, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 19, 13] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 13, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 19, 14] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 14, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 1, 6, 7, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [0, 1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 1, 6, 7, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [0, 1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 1, 6, 7, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [0, 1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 1, 6, 7, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [0, 1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 1, 6, 7, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [0, 1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw3, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 2, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 3, 12, 3, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 19, 2] [0, 1, 5, 6, 7] [2, 3, 4, 9, 10, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 3, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 19, 3] [0, 1, 5, 6, 7] [3, 4, 9, 10, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 3, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 19, 4] [0, 1, 5, 6, 7] [3, 4, 9, 10, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 6] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 7] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [0, 1, 5, 6, 7] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 3, 0, 0, 0, 0, 10, 18, 3, 4, 0, 0, 0, 0, 0, 19, 11] [0, 1, 5, 6, 7] [3, 4, 9, 10, 11, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a11_3, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 3, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 19, 12] [0, 1, 5, 6, 7] [3, 4, 9, 10, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 3, 0, 0, 0, 0, 10, 18, 0, 4, 4, 0, 0, 0, 0, 19, 13] [0, 1, 5, 6, 7] [3, 4, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a12_4, a13_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 19, 14] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 14, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [0, 1, 5, 6, 7] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [0, 1, 5, 6, 7] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [0, 1, 5, 6, 7] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [0, 1, 5, 6, 7] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, a20_8, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 0, 14, 0, 0, 0, 0, 0, 0, 5, 0, 7] [0, 4, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 5, 7, 12, 14] [1, 4, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 6, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 7, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 0, 14, 0, 0, 0, 0, 0, 0, 5, 0, 7] [0, 11, 0, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 5, 7, 12, 14] [1, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 12, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 3, 13, 3, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 13, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 14, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 14, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a16_9, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a17_10, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, a19_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 3, 6, 7, 0, 0, 0, 0, 0, 4] [0, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a18_1, a20_8, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 7, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 2, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 3] [1, 2, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 12, 15] [0, 1, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 4, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 9, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 18] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 11, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 12] [1, 2, 3, 13, 8, 0, 0, 0, 9, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 12, 15] [0, 1, 2, 3, 4, 8, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a8_9, a9_10, a10_18, a13_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 5, 0, 13] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 13, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a13_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 14] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 14, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 16, 10, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 16, 18] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 17, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 18, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 18] [0, 2, 4, 8, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_19, a11_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 19, 0, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 19] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 20 (by norm_num) [7, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 20 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 20] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 2] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 3] [1, 2, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 12, 15, 20] [0, 1, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 4] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 5] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 9] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 20, 0, 0, 1, 0, 10] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 18, 20] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 11] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 12] [1, 2, 3, 13, 8, 0, 0, 0, 9, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 12, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a8_9, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 5, 0, 20, 0, 0, 0, 0, 13] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 13, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a13_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 20, 0, 0, 0, 0, 14] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 14, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 15] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 20, 10, 0, 1, 0, 16] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 16, 18, 20] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a16_10, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 17] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 1, 0, 18] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 18, 20] [0, 2, 4, 8, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 1, 19] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 19, 20] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a19_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 9, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 19, 2] [0, 1, 5, 6, 7] [2, 3, 4, 9, 10, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 19, 3] [0, 1, 5, 6, 7] [3, 4, 9, 10, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 4] [0, 1, 5, 6, 7] [4, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨hw2, a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 6] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 7] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [0, 1, 5, 6, 7] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 10, 0, 0, 0, 0, 10, 18, 3, 4, 0, 0, 0, 0, 0, 19, 11] [0, 1, 5, 6, 7] [3, 4, 9, 10, 11, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a11_3, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 19, 12] [0, 1, 5, 6, 7] [4, 9, 10, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨hw2, a9_10, a10_18, a12_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 19, 13] [0, 1, 5, 6, 7] [4, 9, 10, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨hw2, a9_10, a10_18, a13_4, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 19, 14] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 14, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [0, 1, 5, 6, 7] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [0, 1, 5, 6, 7] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [0, 1, 5, 6, 7] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [0, 1, 5, 6, 7] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, a20_8, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 0, 6, 7, 0, 0, 0, 0, 0, 5] [0, 4, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 5, 6, 7, 12] [1, 4, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨hw3, hw2, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 2, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 14, 0, 0, 0, 0, 0, 4, 0, 0, 7] [0, 3, 0, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 1] [0, 2, 4, 5, 7, 11, 14] [1, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_14, hw1, a11_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 3, 13, 11, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 11, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a11_3, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a16_9, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 10, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a17_10, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 1, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, a19_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 1, 0, 8] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_1, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 14, 0, 0, 0, 0, 0, 0, 4, 0, 7] [0, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 4, 5, 7, 12, 14] [1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_14, hw1, a12_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 16 (by norm_num) [9, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 0] [0, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 16] [1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 2] [1, 7, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 15, 16] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 3] [1, 2, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 12, 16] [0, 1, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 0, 0, 0, 0, 0, 8, 4] [1, 7, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 15, 16] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 16, 0, 0, 3, 4, 0, 0, 8, 11] [1, 7, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 11, 12, 15, 16] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a8_16, a11_3, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 12] [1, 2, 3, 13, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 12, 16] [0, 1, 2, 3, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 5, 0, 0, 13] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 13, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a13_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 6, 0, 14] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 14, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a14_6, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 7, 15] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 15, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a15_7, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 17, 0] [0, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 16, 17] [1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 18, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 18] [0, 2, 4, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 19, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 19] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 20] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 0, 6, 7, 0, 0, 0, 0, 0, 5] [0, 11, 0, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 5, 6, 7, 12] [1, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨hw3, hw2, a9_10, a10_18, a11_4, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 13, 0, 6, 7, 0, 0, 0, 0, 0, 0, 5] [0, 12, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 1] [0, 2, 3, 5, 6, 7, 13] [1, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_13, a5_6, a6_7, hw1, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨hw3, hw2, a9_10, a10_18, a12_4, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 0, 6, 7, 0, 0, 0, 0, 0, 5] [0, 13, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 1] [0, 2, 3, 5, 6, 7, 12] [1, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨hw3, hw2, a9_10, a10_18, a13_4, a18_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 16 (by norm_num) [9, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 0] [0, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 16] [1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 2] [1, 14, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 15, 16] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 3] [1, 2, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 12, 16] [0, 1, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 0, 0, 0, 0, 0, 8, 4] [1, 14, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [4, 5, 6, 8, 15, 16] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 16, 0, 0, 3, 4, 0, 0, 8, 11] [1, 14, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [3, 4, 5, 6, 8, 11, 12, 15, 16] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a8_16, a11_3, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 12] [1, 2, 3, 13, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 12, 16] [0, 1, 2, 3, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 5, 0, 0, 13] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 13, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a13_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 6, 0, 14] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 14, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a14_6, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 7, 15] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 15, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a15_7, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 17, 0] [0, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 16, 17] [1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 18, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 18] [0, 2, 4, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 19, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 19] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 20] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a16_9, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a17_10, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, a19_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a18_1, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 11, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 13, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 1] [2, 0, 11, 0, 12, 0, 0, 0, 0, 17, 0, 4, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 16, 18] [0, 2, 4, 9, 11, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_13, a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a12_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 13, 0, 0, 0, 0, 17, 0, 4, 0, 4, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a13_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 14, 0, 0, 0, 0, 17, 0, 4, 0, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a14_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 20, 0, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1, 0, 8] [2, 0, 11, 0, 15, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 12, 16, 18, 20] [0, 2, 4, 7, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_20, a8_16, a10_18, a12_5, a16_10, a18_1, a20_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a15_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 19, 2] [0, 1, 5, 6, 7] [2, 3, 4, 9, 10, 12, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 19, 3] [0, 1, 5, 6, 7] [3, 4, 9, 10, 12, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 4] [0, 1, 5, 6, 7] [4, 9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨hw2, a9_10, a10_18, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 6] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 7] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [0, 1, 5, 6, 7] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 12, 16, 0, 0, 0, 0, 10, 18, 3, 4, 0, 0, 0, 9, 0, 19, 11] [0, 1, 5, 6, 7] [3, 4, 9, 10, 11, 12, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, hw2, a9_10, a10_18, a11_3, a12_4, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 19, 12] [0, 1, 5, 6, 7] [4, 9, 10, 12, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨hw2, a9_10, a10_18, a12_4, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 19, 13] [0, 1, 5, 6, 7] [4, 9, 10, 13, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨hw2, a9_10, a10_18, a13_4, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 19, 14] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 14, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [0, 1, 5, 6, 7] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [0, 1, 5, 6, 7] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [0, 1, 5, 6, 7] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [0, 1, 5, 6, 7] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [1, 0, 0, 0, 0, 6, 7, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [0, 1, 5, 6, 7] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw3, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, a20_8, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 0, 6, 7, 0, 0, 0, 0, 0, 5] [0, 4, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 1] [0, 2, 3, 5, 6, 7, 12] [1, 4, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨hw3, hw2, a9_10, a10_18, a16_9, a18_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 2, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 14, 0, 0, 0, 0, 0, 4, 0, 0, 7] [0, 3, 0, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 1] [0, 2, 4, 5, 7, 11, 14] [1, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_14, hw1, a11_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 3, 13, 11, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 11, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a11_3, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a16_9, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 10, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a17_10, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 1, 1] [0, 2, 4, 5, 6, 7, 11] [1, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, a19_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 0, 0, 0, 0, 4] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 1, 0, 8] [0, 2, 4, 5, 6, 7, 11] [1, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_1, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 14, 0, 0, 0, 0, 0, 0, 4, 0, 7] [0, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 4, 5, 7, 12, 14] [1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_14, hw1, a12_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [9, 16] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 8] [0, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15] [1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 1, 0, 0, 0, 5] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 2, 0, 0, 0, 4, 0, 0, 8] [1, 7, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 15] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 3, 0, 0, 0, 5] [1, 2, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 12] [0, 1, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 4, 0, 0, 0, 0, 0, 0, 8] [1, 7, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 15] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 10, 0, 18, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 9, 0] [1, 3, 5, 6, 7, 8, 10, 12, 18] [0, 2, 4, 9, 11, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a10_18, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a16_9, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 11, 0, 0, 3, 4, 0, 0, 8] [1, 7, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 11, 12, 15] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, hw4, a11_3, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 12, 0, 0, 0, 5] [1, 2, 3, 13, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 0] [5, 6, 7, 8, 12] [0, 1, 2, 3, 4, 9, 10, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 13, 0, 0, 0, 0, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 13] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 14, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 14] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a14_6, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 15] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 17, 0, 0, 0, 4, 0, 0, 8, 0, 0] [0, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 17] [1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 18, 0, 0, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 9, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 18] [0, 2, 4, 9, 10, 11, 16, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a16_9, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 19, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12, 19] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 20] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 0, 6, 7, 0, 0, 0, 0, 0, 5] [0, 11, 0, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 1] [0, 2, 3, 5, 6, 7, 12] [1, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨hw3, hw2, a9_10, a10_18, a11_4, a16_9, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 13, 0, 6, 7, 0, 0, 0, 0, 0, 0, 5] [0, 12, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 1] [0, 2, 3, 5, 6, 7, 13] [1, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_13, a5_6, a6_7, hw1, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨hw3, hw2, a9_10, a10_18, a12_4, a16_9, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 0, 6, 7, 0, 0, 0, 0, 0, 5] [0, 13, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 1] [0, 2, 3, 5, 6, 7, 12] [1, 4, 9, 10, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨hw3, hw2, a9_10, a10_18, a13_4, a16_9, a18_1, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [9, 16] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 8] [0, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15] [1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 1, 0, 0, 0, 5] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 2, 0, 0, 0, 4, 0, 0, 8] [1, 14, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 15] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 3, 0, 0, 0, 5] [1, 2, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 12] [0, 1, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 4, 0, 0, 0, 0, 0, 0, 8] [1, 14, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [4, 5, 6, 8, 15] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 10, 0, 18, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 9, 0] [1, 3, 5, 6, 7, 8, 10, 12, 18] [0, 2, 4, 9, 11, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a10_18, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a16_9, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 11, 0, 0, 3, 4, 0, 0, 8] [1, 14, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [3, 4, 5, 6, 8, 11, 12, 15] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, hw4, a11_3, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw1, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 12, 0, 0, 0, 5] [1, 2, 3, 13, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 0] [5, 6, 7, 8, 12] [0, 1, 2, 3, 4, 9, 10, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 13, 0, 0, 0, 0, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 13] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 14, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 14] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a14_6, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 15] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 17, 0, 0, 0, 4, 0, 0, 8, 0, 0] [0, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 17] [1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 18, 0, 0, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 9, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 18] [0, 2, 4, 9, 10, 11, 16, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a16_9, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 19, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12, 19] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 20] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a16_9, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a17_10, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1, 1] [0, 2, 3, 4, 5, 6, 7, 12] [1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_1, a19_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 3, 12, 5, 6, 7, 0, 0, 0, 0, 0, 4] [0, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8] [0, 2, 3, 4, 5, 6, 7, 12] [1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a18_1, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 17, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 19, 0, 5, 0, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 18, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 19] [0, 2, 4, 9, 11, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_19, a12_5, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 19, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 20, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a17_0, a20_7, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 3, 0, 12, 0, 14, 0, 1, 0, 0, 0, 0, 5, 0, 7] [2, 0, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [1, 3, 5, 7, 12, 14] [0, 2, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 4, 0, 0, 1, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 0, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 2, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 14, 0, 2, 0, 0, 0, 4, 0, 0, 7] [1, 3, 0, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 0] [2, 4, 5, 7, 11, 14] [0, 1, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_14, hw1, a11_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 2, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 3, 13, 11, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 11, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a11_3, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 2, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a17_0, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 0, 0, 8] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_0, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 14, 0, 2, 0, 0, 0, 0, 4, 0, 7] [1, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 7, 12, 14] [0, 1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_14, hw1, a12_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 19, 2] [1, 7, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 19] [0, 1, 7, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 3] [1, 2, 11, 0, 1, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 19, 4] [1, 7, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 16, 18, 19] [0, 1, 7, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 6] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 7] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 16, 0, 18, 3, 4, 0, 0, 8, 10, 0, 19, 11] [1, 7, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 10, 11, 12, 15, 16, 18, 19] [0, 1, 7, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a11_3, a12_4, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 12] [1, 2, 3, 13, 1, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 19, 13] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 13, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 19, 14] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 14, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 11, 0, 0, 1, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 13, 0, 6, 7, 2, 0, 0, 0, 0, 0, 5] [1, 12, 0, 0, 1, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [2, 3, 5, 6, 7, 13] [0, 1, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_13, a5_6, a6_7, hw1, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 13, 0, 0, 1, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a13_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 19, 2] [1, 14, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 7, 0, 0, 0] [2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 19] [0, 1, 7, 9, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_17, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 3] [1, 2, 11, 0, 1, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 19, 4] [1, 14, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 16, 18, 19] [0, 1, 7, 9, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_17, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 6] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 7] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 16, 0, 18, 3, 4, 0, 0, 8, 10, 0, 19, 11] [1, 14, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 7, 0, 0, 0] [3, 4, 5, 6, 8, 10, 11, 12, 15, 16, 18, 19] [0, 1, 7, 9, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a11_3, a12_4, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_17, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 12] [1, 2, 3, 13, 1, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 19, 13] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 13, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 19, 14] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 14, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 2, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 2, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 14, 0, 2, 0, 0, 0, 0, 5, 0, 7] [1, 4, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 5, 7, 12, 14] [0, 1, 4, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 6, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 7, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 14, 0, 2, 0, 0, 0, 0, 5, 0, 7] [1, 11, 0, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [2, 3, 5, 7, 12, 14] [0, 1, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 12, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 3, 13, 3, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 13, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 14, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 14, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 3, 6, 7, 2, 0, 0, 0, 0, 4] [1, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 7, 0, 0, 2, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 2, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 3] [1, 2, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 12, 15] [0, 1, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 4, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 9, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 18] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 11, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 12] [1, 2, 3, 13, 8, 0, 0, 0, 9, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 12, 15] [0, 1, 2, 3, 4, 8, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a8_9, a9_10, a10_18, a13_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 5, 0, 13] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 13, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a13_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 14] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 14, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 16, 10, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 16, 18] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 17, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 18, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 18] [0, 2, 4, 8, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_19, a11_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 19, 0, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 19] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 20 (by norm_num) [7, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 20 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 20] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 2] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 3] [1, 2, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 12, 15, 20] [0, 1, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 4] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 5] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 9] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 20, 0, 0, 1, 0, 10] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 18, 20] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 11] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 12] [1, 2, 3, 13, 8, 0, 0, 0, 9, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 12, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a8_9, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 5, 0, 20, 0, 0, 0, 0, 13] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 13, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a13_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 20, 0, 0, 0, 0, 14] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 14, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 15] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 20, 10, 0, 1, 0, 16] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 16, 18, 20] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a16_10, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 17] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 1, 0, 18] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 18, 20] [0, 2, 4, 8, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 1, 19] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 19, 20] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a19_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 9, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 4, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 0, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 2, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 14, 0, 2, 0, 0, 0, 4, 0, 0, 7] [1, 3, 0, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 0] [2, 4, 5, 7, 11, 14] [0, 1, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_14, hw1, a11_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 2, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 3, 13, 11, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 11, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a11_3, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 2, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a17_0, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 0, 0, 8] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_0, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 14, 0, 2, 0, 0, 0, 0, 4, 0, 7] [1, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 7, 12, 14] [0, 1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_14, hw1, a12_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 16 (by norm_num) [9, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 0] [0, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 16] [1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 2] [1, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 15, 16] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 3] [1, 2, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 12, 16] [0, 1, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 0, 0, 0, 0, 0, 8, 4] [1, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 15, 16] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 16, 0, 0, 3, 4, 0, 0, 8, 11] [1, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 11, 12, 15, 16] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a8_16, a11_3, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 12] [1, 2, 3, 13, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 12, 16] [0, 1, 2, 3, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 5, 0, 0, 13] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 13, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a13_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 6, 0, 14] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 14, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a14_6, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 7, 15] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 15, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a15_7, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 17, 0] [0, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 16, 17] [1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 18, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 18] [0, 2, 4, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 19, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 19] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 20] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 11, 0, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 13, 0, 6, 7, 2, 0, 0, 0, 0, 0, 5] [1, 12, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [2, 3, 5, 6, 7, 13] [0, 1, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_13, a5_6, a6_7, hw1, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 13, 0, 0, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a13_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 16 (by norm_num) [9, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 0] [0, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 16] [1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 2] [1, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 15, 16] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 3] [1, 2, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 12, 16] [0, 1, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 0, 0, 0, 0, 0, 8, 4] [1, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [4, 5, 6, 8, 15, 16] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 16, 0, 0, 3, 4, 0, 0, 8, 11] [1, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [3, 4, 5, 6, 8, 11, 12, 15, 16] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a8_16, a11_3, a12_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 12] [1, 2, 3, 13, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 12, 16] [0, 1, 2, 3, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 5, 0, 0, 13] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 13, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a13_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 6, 0, 14] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 14, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a14_6, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 7, 15] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 15, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a15_7, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 16, 0, 0, 0, 4, 0, 0, 8, 17, 0] [0, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 16, 17] [1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a12_4, a15_8, hw4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 18, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 18] [0, 2, 4, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 19, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 19] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 20] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 11, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 13, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 1] [2, 0, 11, 0, 12, 0, 0, 0, 0, 17, 0, 4, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 16, 18] [0, 2, 4, 9, 11, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_13, a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a12_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 13, 0, 0, 0, 0, 17, 0, 4, 0, 4, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a13_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 14, 0, 0, 2, 0, 17, 0, 4, 0, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a14_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 20, 0, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1, 0, 8] [2, 0, 11, 0, 15, 0, 0, 2, 0, 17, 0, 4, 0, 0, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 12, 16, 18, 20] [0, 2, 4, 7, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_20, a8_16, a10_18, a12_5, a16_10, a18_1, a20_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a15_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 4, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 0, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 2, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 14, 0, 2, 0, 0, 0, 4, 0, 0, 7] [1, 3, 0, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 0] [2, 4, 5, 7, 11, 14] [0, 1, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_14, hw1, a11_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 2, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 0, 0, 17, 0, 3, 13, 11, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 9, 11, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a9_17, a11_3, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 5, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 2, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [1, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw1, a9_17, a12_13, hw4, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a17_0, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 0, 0] [2, 4, 5, 6, 7, 11] [0, 1, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 7, 2, 0, 0, 0, 4] [1, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 0, 0, 8] [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_7, hw1, a11_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_0, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 14, 0, 2, 0, 0, 0, 0, 4, 0, 7] [1, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 7, 12, 14] [0, 1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_14, hw1, a12_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [9, 16] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 8] [0, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15] [1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 1, 0, 0, 0, 5] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 2, 0, 0, 0, 4, 0, 0, 8] [1, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 15] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 3, 0, 0, 0, 5] [1, 2, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 12] [0, 1, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 4, 0, 0, 0, 0, 0, 0, 8] [1, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 8, 15] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 10, 0, 18, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 9, 0] [1, 3, 5, 6, 7, 8, 10, 12, 18] [0, 2, 4, 9, 11, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a10_18, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a16_9, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 11, 0, 0, 3, 4, 0, 0, 8] [1, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 11, 12, 15] [0, 1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, hw4, a11_3, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 12, 0, 0, 0, 5] [1, 2, 3, 13, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 0] [5, 6, 7, 8, 12] [0, 1, 2, 3, 4, 9, 10, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 13, 0, 0, 0, 0, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 13] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 14, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 14] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a14_6, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 15] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 17, 0, 0, 0, 4, 0, 0, 8, 0, 0] [0, 7, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 17] [1, 7, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 18, 0, 0, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 9, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 18] [0, 2, 4, 9, 10, 11, 16, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a16_9, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 19, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12, 19] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 20] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 11, 0, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 13, 0, 6, 7, 2, 0, 0, 0, 0, 0, 5] [1, 12, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [2, 3, 5, 6, 7, 13] [0, 1, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_13, a5_6, a6_7, hw1, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 6, 7, 2, 0, 0, 0, 0, 5] [1, 13, 0, 0, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 0] [2, 3, 5, 6, 7, 12] [0, 1, 4, 9, 10, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_6, a6_7, hw1, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, hw2, a9_10, a10_18, a13_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [9, 16] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 8] [0, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15] [1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 1, 0, 0, 0, 5] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 2, 0, 0, 0, 4, 0, 0, 8] [1, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [2, 3, 4, 5, 6, 8, 12, 15] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 3, 0, 0, 0, 5] [1, 2, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 12] [0, 1, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 4, 0, 0, 0, 0, 0, 0, 8] [1, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [4, 5, 6, 8, 15] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 10, 0, 18, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 9, 0] [1, 3, 5, 6, 7, 8, 10, 12, 18] [0, 2, 4, 9, 11, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a10_18, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a16_9, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 11, 0, 0, 3, 4, 0, 0, 8] [1, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 0] [3, 4, 5, 6, 8, 11, 12, 15] [0, 1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, hw4, a11_3, a12_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a7_9, a9_10, a10_18, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 12, 0, 0, 0, 5] [1, 2, 3, 13, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 0] [5, 6, 7, 8, 12] [0, 1, 2, 3, 4, 9, 10, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 13, 0, 0, 0, 0, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 13] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 14, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 14] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a14_6, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 15] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 15, 0, 17, 0, 0, 0, 4, 0, 0, 8, 0, 0] [0, 14, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 8, 12, 15, 17] [1, 7, 9, 10, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_10, a10_18, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 18, 0, 0, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 9, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 18] [0, 2, 4, 9, 10, 11, 16, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a16_9, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 19, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12, 19] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 20] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 2, 0, 0, 0, 0, 4] [1, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [2, 3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 17, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 19, 0, 5, 0, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 18, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 19] [0, 2, 4, 9, 11, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_19, a12_5, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 19, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 20, 0, 0, 2, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a17_0, a20_7, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 0, 0, 12, 0, 14, 0, 3, 0, 0, 0, 0, 5, 0, 7] [1, 2, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [3, 5, 7, 12, 14] [0, 1, 2, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 2, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 14, 0, 4, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 0] [4, 5, 7, 14] [0, 1, 2, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_14, hw1, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw3, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 15, 0, 16, 0, 18, 4, 0, 0, 0, 8, 10, 0, 19, 2] [1, 3, 0, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [2, 4, 5, 6, 8, 10, 11, 15, 16, 18, 19] [0, 1, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_15, a8_16, a10_18, a11_4, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a7_9, a9_17, a12_13, hw3, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 3] [1, 2, 11, 0, 1, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 19, 4] [1, 2, 3, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [4, 5, 6, 8, 10, 15, 16, 18, 19] [0, 1, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_17, a12_13, hw3, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 6] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 7] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 18, 4, 0, 0, 0, 8, 10, 0, 19, 11] [1, 2, 3, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [4, 5, 6, 8, 10, 11, 15, 16, 18, 19] [0, 1, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a10_18, a11_4, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_17, a12_13, hw3, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 12] [1, 2, 3, 13, 1, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 19, 13] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 13, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 19, 14] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 14, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 3, 13, 11, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 11, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a11_3, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw4
        interval_cases w
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 15, 0, 16, 0, 18, 4, 0, 0, 0, 8, 10, 0, 19, 2] [1, 3, 0, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [2, 4, 5, 6, 8, 10, 11, 15, 16, 18, 19] [0, 1, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_15, a8_16, a10_18, a11_4, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a7_9, a9_17, a12_13, hw3, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 3] [1, 2, 11, 0, 1, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 19, 4] [1, 2, 3, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [4, 5, 6, 8, 10, 15, 16, 18, 19] [0, 1, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_17, a12_13, hw3, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 6] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 7] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 18, 4, 0, 0, 0, 8, 10, 0, 19, 11] [1, 2, 3, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [4, 5, 6, 8, 10, 11, 15, 16, 18, 19] [0, 1, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a10_18, a11_4, a15_8, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_17, a12_13, hw3, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 19, 12] [1, 2, 3, 13, 1, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 19, 13] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 13, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 19, 14] [1, 2, 3, 12, 1, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 14, 16, 18, 19] [0, 1, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_19, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [1, 2, 3, 4, 5, 6, 7, 12] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw4, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 1, 6, 7, 4, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [1, 2, 3, 4, 5, 6, 7, 12] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw4, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 2, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 2, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 14, 0, 4, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 0] [4, 5, 7, 14] [0, 1, 2, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_14, hw1, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 4, 0, 0, 5, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [1, 4, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a4_5, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a7_9, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 3, 13, 11, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 11, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a11_3, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 4, 0, 0, 5, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 1] [2, 0, 3, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [1, 4, 5, 6, 8, 10, 15, 16, 18] [0, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a4_5, a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a7_9, a9_17, a12_13, hw4, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a17_0, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_0, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_0, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 6, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 7, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 1, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 2, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 11, 0, 0, 0, 6, 7, 8, 16, 0, 18, 5, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 11, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, hw4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 11, 0, 0, 0, 6, 7, 8, 16, 0, 18, 6, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 11, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, hw4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 11, 0, 0, 0, 6, 7, 8, 16, 0, 18, 7, 0, 0, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 11, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, hw4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 9, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 10, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 11, 0, 0, 0, 6, 7, 8, 16, 0, 18, 12, 5, 0, 0, 0, 10, 0, 1] [2, 0, 3, 13, 3, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 11, 12, 16, 18] [0, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, hw4, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 11, 0, 0, 0, 6, 7, 8, 16, 0, 18, 13, 0, 5, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 11, 13, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, hw4, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 11, 0, 0, 0, 6, 7, 8, 16, 0, 18, 14, 0, 0, 6, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 11, 14, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, hw4, a14_6, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 15, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 16, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 17, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a17_0, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 18, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 2, 9, 10, 11, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw4, a18_0, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 20, 0, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 7, 12] [0, 1, 2, 8, 9, 10, 11, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw4, a18_0, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 12, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 3, 13, 3, 0, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 3, 4, 9, 13, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_13, hw2, a9_17, a13_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 13, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 14, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 6, 0, 10, 0, 1] [2, 0, 3, 12, 3, 0, 0, 0, 0, 17, 0, 0, 4, 0, 0, 0, 0, 0] [1, 5, 6, 7, 8, 10, 14, 16, 18] [0, 2, 3, 4, 9, 12, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_6, a6_7, a7_8, a8_16, a10_18, a14_6, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, hw2, a9_17, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 12] [0, 1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 3, 6, 7, 4, 0, 0, 0, 0, 4] [1, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 7, 12] [0, 1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a3_12, hw2, a5_6, a6_7, hw1, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 7, 0, 0, 4, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 2, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 3] [1, 2, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 12, 15] [0, 1, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 4, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 9, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 18] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 11, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 12] [1, 2, 3, 13, 8, 0, 0, 0, 9, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 12, 15] [0, 1, 2, 3, 4, 8, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a12_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a8_9, a9_10, a10_18, a13_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 5, 0, 13] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 13, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a13_5, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 14] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 14, 15] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 16, 10, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 16, 18] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 17, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 18, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 18] [0, 2, 4, 8, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_19, a11_4, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 19, 0, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 19] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 20 (by norm_num) [7, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 20 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 1] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 20] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 2] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 3] [1, 2, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 12, 15, 20] [0, 1, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 4] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 5] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 9] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 20, 0, 0, 1, 0, 10] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 18, 20] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 11] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 0, 12] [1, 2, 3, 13, 8, 0, 0, 0, 9, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 12, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a12_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a8_9, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 5, 0, 20, 0, 0, 0, 0, 13] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 13, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a13_5, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 20, 0, 0, 0, 0, 14] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 14, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 15] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 18, 0, 5, 0, 0, 20, 10, 0, 1, 0, 16] [2, 0, 11, 0, 8, 0, 0, 0, 9, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 10, 12, 15, 16, 18, 20] [0, 2, 4, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a10_18, a12_5, hw3, a16_10, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_17, a11_4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 17] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 1, 0, 18] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 18, 20] [0, 2, 4, 8, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 15, 0, 0, 0, 0, 0, 5, 0, 0, 20, 0, 0, 0, 1, 19] [2, 0, 11, 0, 8, 0, 0, 0, 9, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 12, 15, 19, 20] [0, 2, 4, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a12_5, hw3, a19_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a8_9, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 9, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 2, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 14, 0, 4, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 0] [4, 5, 7, 14] [0, 1, 2, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_14, hw1, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw3, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 16 (by norm_num) [9, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 15, 0, 16, 0, 0, 4, 0, 0, 0, 8, 0] [0, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 8, 11, 15, 16] [1, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_15, a8_16, a11_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 15, 0, 16, 0, 0, 4, 0, 0, 0, 8, 2] [1, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 0] [2, 4, 5, 6, 8, 11, 15, 16] [0, 1, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_15, a8_16, a11_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 3] [1, 2, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 12, 16] [0, 1, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 0, 0, 0, 0, 0, 8, 4] [1, 2, 3, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 0] [4, 5, 6, 8, 15, 16] [0, 1, 2, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 0, 4, 0, 0, 0, 8, 11] [1, 2, 3, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 0] [4, 5, 6, 8, 11, 15, 16] [0, 1, 2, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a11_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 12] [1, 2, 3, 13, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 12, 16] [0, 1, 2, 3, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 5, 0, 0, 13] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 13, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a13_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 6, 0, 14] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 14, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a14_6, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 7, 15] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 15, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a15_7, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 15, 0, 16, 0, 0, 4, 0, 0, 0, 8, 17, 0] [0, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 8, 11, 15, 16, 17] [1, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_15, a8_16, a11_4, a15_8, hw4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 18, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 18] [0, 2, 4, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 19, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 19] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 20] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 3, 13, 11, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 11, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a11_3, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 16 (by norm_num) [9, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 15, 0, 16, 0, 0, 4, 0, 0, 0, 8, 0] [0, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 1] [0, 2, 4, 5, 6, 8, 11, 15, 16] [1, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_15, a8_16, a11_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 15, 0, 16, 0, 0, 4, 0, 0, 0, 8, 2] [1, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 0] [2, 4, 5, 6, 8, 11, 15, 16] [0, 1, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_15, a8_16, a11_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 3] [1, 2, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [3, 5, 6, 7, 8, 12, 16] [0, 1, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 0, 0, 0, 0, 0, 8, 4] [1, 2, 3, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 0] [4, 5, 6, 8, 15, 16] [0, 1, 2, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 16, 0, 0, 4, 0, 0, 0, 8, 11] [1, 2, 3, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 0] [4, 5, 6, 8, 11, 15, 16] [0, 1, 2, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a8_16, a11_4, a15_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 12] [1, 2, 3, 13, 10, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 0, 0, 0] [5, 6, 7, 8, 12, 16] [0, 1, 2, 3, 4, 9, 10, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a12_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 5, 0, 0, 13] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 13, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a13_5, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 6, 0, 14] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 14, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a14_6, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 7, 15] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 15, 16] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a15_7, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 15, 0, 16, 0, 0, 4, 0, 0, 0, 8, 17, 0] [0, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 1] [0, 2, 4, 5, 6, 8, 11, 15, 16, 17] [1, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_15, a8_16, a11_4, a15_8, hw4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 18, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 18] [0, 2, 4, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 0, 0, 5, 0, 0, 0, 19, 0, 0, 1] [2, 0, 11, 0, 10, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 16, 19] [0, 2, 4, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a12_5, hw4, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 7] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 8, 16, 20] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 11, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 13, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 1] [2, 0, 11, 0, 12, 0, 0, 0, 0, 17, 0, 4, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 16, 18] [0, 2, 4, 9, 11, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_13, a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a12_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 13, 0, 0, 0, 0, 17, 0, 4, 0, 4, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a13_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 14, 0, 0, 4, 0, 17, 0, 4, 0, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a14_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 20, 0, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1, 0, 8] [2, 0, 11, 0, 15, 0, 0, 4, 0, 17, 0, 4, 0, 0, 0, 7, 0, 0] [1, 3, 5, 6, 8, 10, 12, 16, 18, 20] [0, 2, 4, 7, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_20, a8_16, a10_18, a12_5, a16_10, a18_1, a20_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a15_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 1, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 2, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 3, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 14, 0, 4, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 0] [4, 5, 7, 14] [0, 1, 2, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_14, hw1, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw3, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [9, 16] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 15, 0, 0, 0, 0, 4, 0, 0, 0, 8] [0, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 8, 11, 15] [1, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_15, hw4, a11_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 1, 0, 0, 0, 5] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 15, 0, 2, 0, 0, 4, 0, 0, 0, 8] [1, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 0] [2, 4, 5, 6, 8, 11, 15] [0, 1, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_15, hw4, a11_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 3, 0, 0, 0, 5] [1, 2, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 12] [0, 1, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 4, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 0] [4, 5, 6, 8, 15] [0, 1, 2, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 10, 0, 18, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 9, 0] [1, 3, 5, 6, 7, 8, 10, 12, 18] [0, 2, 4, 9, 11, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a10_18, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a16_9, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 11, 0, 0, 4, 0, 0, 0, 8] [1, 2, 3, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 0] [4, 5, 6, 8, 11, 15] [0, 1, 2, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw4, a11_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 12, 0, 0, 0, 5] [1, 2, 3, 13, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 0] [5, 6, 7, 8, 12] [0, 1, 2, 3, 4, 9, 10, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 13, 0, 0, 0, 0, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 13] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 14, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 14] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a14_6, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 15] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 15, 0, 17, 0, 0, 4, 0, 0, 0, 8, 0, 0] [0, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 7, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 8, 11, 15, 17] [1, 3, 7, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_15, hw4, a11_4, a15_8, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 18, 0, 0, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 9, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 18] [0, 2, 4, 9, 10, 11, 16, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a16_9, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 19, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12, 19] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 20] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 9, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 3, 13, 11, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 11, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a11_3, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 12, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [9, 16] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 15, 0, 0, 0, 0, 4, 0, 0, 0, 8] [0, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 1] [0, 2, 4, 5, 6, 8, 11, 15] [1, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_15, hw4, a11_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 1, 0, 0, 0, 5] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 11, 0, 5, 6, 15, 0, 2, 0, 0, 4, 0, 0, 0, 8] [1, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 0] [2, 4, 5, 6, 8, 11, 15] [0, 1, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a2_11, a4_5, a5_6, a6_15, hw4, a11_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 0, 6, 7, 8, 3, 0, 0, 0, 5] [1, 2, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [3, 5, 6, 7, 8, 12] [0, 1, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 4, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 0] [4, 5, 6, 8, 15] [0, 1, 2, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 10, 0, 18, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 9, 0] [1, 3, 5, 6, 7, 8, 10, 12, 18] [0, 2, 4, 9, 11, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a10_18, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a16_9, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 11, 0, 0, 4, 0, 0, 0, 8] [1, 2, 3, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 0] [4, 5, 6, 8, 11, 15] [0, 1, 2, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw4, a11_4, a15_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 12, 0, 0, 0, 5] [1, 2, 3, 13, 16, 0, 0, 0, 0, 10, 18, 0, 0, 4, 0, 0, 9, 0, 0] [5, 6, 7, 8, 12] [0, 1, 2, 3, 4, 9, 10, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a12_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, hw2, a9_10, a10_18, a13_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 13, 0, 0, 0, 0, 5] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 13] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a13_5, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 14, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 14] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a14_6, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 15] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 15, 0, 17, 0, 0, 4, 0, 0, 0, 8, 0, 0] [0, 3, 0, 12, 0, 0, 0, 9, 0, 10, 18, 0, 13, 14, 7, 0, 0, 0, 1] [0, 2, 4, 5, 6, 8, 11, 15, 17] [1, 3, 7, 9, 10, 12, 13, 14, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_15, hw4, a11_4, a15_8, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a7_9, a9_10, a10_18, a12_13, hw3, a14_7, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 18, 0, 0, 0, 5, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 19, 4, 0, 0, 0, 0, 9, 0, 0, 0] [1, 3, 5, 6, 7, 8, 12, 18] [0, 2, 4, 9, 10, 11, 16, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_19, a11_4, a16_9, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 6, 7, 8, 19, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 1] [2, 0, 11, 0, 16, 0, 0, 0, 0, 10, 18, 4, 0, 0, 0, 0, 9, 0, 0] [1, 3, 5, 6, 7, 8, 12, 19] [0, 2, 4, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, hw4, a12_5, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_10, a10_18, a11_4, a16_9, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 8, 20] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 17, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 18, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7] [0, 1, 2, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_10, a10_18, a12_13, hw3, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 4] [1, 2, 3, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw3, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 17, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 19, 0, 5, 0, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 18, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 19] [0, 2, 4, 9, 11, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_19, a12_5, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 19, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a9_17, a11_4, a17_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 20, 0, 0, 4, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, hw1, a9_17, a11_4, a17_0, a20_7, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 0, 0, 0, 0, 14, 0, 5, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 14] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 0, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 1, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 2, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 3, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · exact absurd rfl hne
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 7, 0, 0, 9, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a7_9, a9_17, a11_4, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 9, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 11, 0, 0, 0, 0, 10, 18, 3, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 11, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a11_3, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 12, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 13, 0, 0, 0, 0, 10, 18, 0, 4, 4, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a13_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 14, 0, 0, 9, 0, 17, 0, 4, 0, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw2, a7_9, a9_17, a11_4, a14_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 15, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 17, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a17_0, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 18, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 19, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0, 0] [5, 6, 7] [0, 1, 2, 3, 4, 9, 10, 12, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a9_10, a10_18, a12_4, a18_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 6, 7, 6] [1, 2, 3, 12, 20, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 7] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw2, a8_9, a9_10, a10_18, a12_4, a18_0, a20_8, by simp⟩)
  · exact absurd rfl hne
  · simp at hwN
  · simp at hwN
  · clear hwN hne hlt
    exact fin [0, 3, 0, 12, 0, 14, 0, 10, 0, 0, 18, 0, 5, 0, 7, 0, 0, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 9, 17, 0, 4, 0, 0, 0, 8, 0, 0] [1, 3, 5, 7, 10, 12, 14, 18] [0, 2, 4, 6, 8, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a10_18, a12_5, a14_7, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_17, a11_4, a15_8, a17_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw2
    interval_cases w
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw2, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 14, 0, 11, 0, 0, 0, 3, 5, 0, 7] [1, 4, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 5, 7, 11, 12, 14] [0, 1, 4, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_14, hw1, a11_3, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 14, 0, 11, 0, 0, 0, 1, 0, 0, 7] [2, 0, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [1, 5, 7, 11, 14] [0, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, hw2, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 14, 0, 11, 0, 0, 0, 3, 4, 0, 7] [1, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 7, 11, 12, 14] [0, 1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_14, hw1, a11_3, a12_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 7, 0, 0, 0, 14, 0, 11, 0, 0, 0, 1, 0, 0, 7] [2, 0, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [1, 5, 7, 11, 14] [0, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, hw2, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 14, 0, 11, 0, 0, 0, 1, 0, 0, 7] [2, 0, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [1, 5, 7, 11, 14] [0, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, hw2, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 12, 0, 0, 0, 14, 0, 11, 0, 0, 0, 1, 5, 0, 7] [2, 0, 3, 13, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 0] [1, 5, 7, 11, 12, 14] [0, 2, 3, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, hw2, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_13, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 13, 0, 0, 0, 14, 0, 11, 0, 0, 0, 1, 0, 5, 7] [2, 0, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [1, 5, 7, 11, 13, 14] [0, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, hw2, a13_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 14, 0, 0, 0, 14, 0, 11, 0, 0, 0, 1, 0, 0, 7] [2, 0, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [1, 5, 7, 11, 14] [0, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, hw2, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 2, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw2, a17_0, by simp⟩)
    · simp at hwN
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 14, 0, 11, 0, 0, 0, 5, 0, 0, 7] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 11, 14] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, hw2, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 11, 0, 0, 0, 6] [1, 2, 3, 12, 1, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 11] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 2, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 11, 0, 0, 0, 6] [1, 2, 3, 12, 3, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 11] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 7, 0, 0, 9, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a7_9, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 11, 0, 0, 0, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 11] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 9, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 11, 0, 0, 0, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 11] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 11, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 13, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 1] [2, 0, 11, 0, 12, 0, 0, 0, 0, 17, 0, 4, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 16, 18] [0, 2, 4, 9, 11, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_13, a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 13, 0, 0, 0, 0, 17, 0, 4, 0, 4, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a13_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 14, 0, 0, 9, 0, 17, 0, 4, 0, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a7_9, a9_17, a11_4, a14_7, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 11, 0, 0, 0, 6] [1, 2, 3, 12, 15, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 6, 7, 11] [0, 1, 2, 3, 4, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 11, 0, 0, 0, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 11] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 17, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 19, 0, 5, 0, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 18, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 19] [0, 2, 4, 9, 11, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_19, a12_5, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 19, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 11, 0, 0, 0, 6] [1, 2, 3, 12, 20, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 7, 11] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a8_9, a9_10, a10_18, a12_4, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 9, 0, 17, 0, 7, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 7, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a7_9, a9_17, hw2, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 12, 15] [0, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 2, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 12, 15] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 15] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [5, 6, 15] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [5, 6, 15] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 9, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 18, 0, 4, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 9, 17, 0, 8, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 10, 12, 15, 18] [0, 2, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a10_18, a12_4, hw3, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_17, hw2, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 11, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 12] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 12, 15] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 4, 0, 13] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 13, 15] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a13_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 14] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [5, 6, 14, 15] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 18, 0, 4, 0, 0, 16, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 9, 17, 0, 8, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 10, 12, 15, 16, 18] [0, 2, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a10_18, a12_4, hw3, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_17, hw2, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 17, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 18, 0, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 9, 10, 19, 8, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 12, 15, 18] [0, 2, 8, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_10, a10_19, hw2, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 19, 0, 0, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 12, 15, 19] [0, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 20 (by norm_num) [7, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 20 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 12, 15, 20] [0, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 2] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 3] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 12, 15, 20] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 15, 20] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 5] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 6] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 9] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 18, 0, 4, 0, 0, 20, 0, 0, 1, 0, 10] [2, 0, 11, 0, 0, 0, 0, 0, 9, 17, 0, 8, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 10, 12, 15, 18, 20] [0, 2, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a10_18, a12_4, hw3, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_17, hw2, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 11] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 12] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 12, 15, 20] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 4, 0, 20, 0, 0, 0, 0, 13] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 13, 15, 20] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a13_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 20, 0, 0, 0, 0, 14] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [5, 6, 14, 15, 20] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 15] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [5, 6, 15, 20] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 18, 0, 4, 0, 0, 20, 10, 0, 1, 0, 16] [2, 0, 11, 0, 0, 0, 0, 0, 9, 17, 0, 8, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 10, 12, 15, 16, 18, 20] [0, 2, 8, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a10_18, a12_4, hw3, a16_10, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_17, hw2, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 17] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 1, 0, 18] [2, 0, 11, 0, 0, 0, 0, 0, 9, 10, 19, 8, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 12, 15, 18, 20] [0, 2, 8, 9, 10, 11, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, a18_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_10, a10_19, hw2, a19_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 1, 19] [2, 0, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 12, 15, 19, 20] [0, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, a19_1, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a8_9, a9_10, a10_18, hw2, a18_0, by simp⟩)
        · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 9, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw2, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 14, 0, 11, 0, 0, 0, 3, 5, 0, 7] [1, 4, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 5, 7, 11, 12, 14] [0, 1, 4, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_14, hw1, a11_3, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 14, 0, 11, 0, 0, 18, 10, 0, 0, 7, 0, 0, 0, 1] [2, 0, 3, 12, 6, 0, 15, 0, 9, 17, 0, 0, 4, 0, 0, 8, 0, 0] [1, 5, 7, 10, 11, 14, 18] [0, 2, 3, 4, 6, 8, 9, 12, 15, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a10_18, hw2, a14_7, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_17, a12_4, a15_8, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 14, 0, 11, 0, 0, 0, 3, 4, 0, 7] [1, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 7, 11, 12, 14] [0, 1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_14, hw1, a11_3, a12_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 7, 0, 0, 0, 14, 0, 11, 0, 0, 18, 10, 0, 0, 7, 0, 0, 0, 1] [2, 0, 3, 12, 6, 0, 15, 0, 9, 17, 0, 0, 4, 0, 0, 8, 0, 0] [1, 5, 7, 10, 11, 14, 18] [0, 2, 3, 4, 6, 8, 9, 12, 15, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a10_18, hw2, a14_7, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_17, a12_4, a15_8, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 14, 0, 11, 0, 0, 18, 10, 0, 0, 7, 0, 0, 0, 1] [2, 0, 3, 12, 6, 0, 15, 0, 9, 17, 0, 0, 4, 0, 0, 8, 0, 0] [1, 5, 7, 10, 11, 14, 18] [0, 2, 3, 4, 6, 8, 9, 12, 15, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a10_18, hw2, a14_7, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_17, a12_4, a15_8, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 13, 0, 14, 0, 11, 0, 0, 0, 3, 0, 5, 7] [1, 12, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [3, 5, 7, 11, 13, 14] [0, 1, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_13, a5_14, hw1, a11_3, a13_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 14, 0, 11, 0, 0, 0, 3, 5, 0, 7] [1, 13, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 0] [3, 5, 7, 11, 12, 14] [0, 1, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_14, hw1, a11_3, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 14, 0, 0, 0, 14, 0, 11, 0, 0, 18, 10, 0, 0, 7, 0, 0, 0, 1] [2, 0, 3, 12, 6, 0, 15, 0, 9, 17, 0, 0, 4, 0, 0, 8, 0, 0] [1, 5, 7, 10, 11, 14, 18] [0, 2, 3, 4, 6, 8, 9, 12, 15, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a10_18, hw2, a14_7, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_17, a12_4, a15_8, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 14, 0, 11, 0, 0, 0, 12, 5, 0, 7] [1, 2, 3, 13, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 0] [5, 7, 11, 12, 14] [0, 1, 2, 3, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, hw2, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 14, 0, 11, 0, 0, 0, 13, 0, 5, 7] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 11, 13, 14] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, hw2, a13_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 9, 0, 17, 0, 14, 0, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 7, 9, 11, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a7_9, a9_17, hw2, a14_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 20, 0, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1, 0, 8] [2, 0, 11, 0, 0, 0, 0, 9, 0, 17, 0, 15, 0, 0, 0, 7, 0, 0] [1, 3, 4, 5, 6, 8, 10, 12, 16, 18, 20] [0, 2, 7, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_20, a8_16, a10_18, a12_4, a16_10, a18_1, a20_8, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a7_9, a9_17, hw2, a15_7, a17_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 14, 0, 11, 0, 0, 0, 3, 5, 0, 7] [1, 4, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 5, 7, 11, 12, 14] [0, 1, 4, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_14, hw1, a11_3, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 5, 0, 0, 0, 14, 0, 11, 0, 0, 18, 16, 0, 0, 7, 0, 10, 0, 1] [2, 0, 3, 12, 6, 0, 15, 0, 9, 17, 0, 0, 4, 0, 0, 8, 0, 0] [1, 5, 7, 10, 11, 14, 16, 18] [0, 2, 3, 4, 6, 8, 9, 12, 15, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a10_18, hw2, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_17, a12_4, a15_8, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 14, 0, 11, 0, 0, 0, 3, 4, 0, 7] [1, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 7, 11, 12, 14] [0, 1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_14, hw1, a11_3, a12_4, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 7, 0, 0, 0, 14, 0, 11, 0, 0, 18, 16, 0, 0, 7, 0, 10, 0, 1] [2, 0, 3, 12, 6, 0, 15, 0, 9, 17, 0, 0, 4, 0, 0, 8, 0, 0] [1, 5, 7, 10, 11, 14, 16, 18] [0, 2, 3, 4, 6, 8, 9, 12, 15, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a10_18, hw2, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_17, a12_4, a15_8, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 9, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 11, 0, 0, 0, 14, 0, 11, 0, 0, 18, 16, 0, 0, 7, 0, 10, 0, 1] [2, 0, 3, 12, 6, 0, 15, 0, 9, 17, 0, 0, 4, 0, 0, 8, 0, 0] [1, 5, 7, 10, 11, 14, 16, 18] [0, 2, 3, 4, 6, 8, 9, 12, 15, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a10_18, hw2, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_17, a12_4, a15_8, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 13, 0, 14, 0, 11, 0, 0, 0, 3, 0, 5, 7] [1, 12, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [3, 5, 7, 11, 13, 14] [0, 1, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_13, a5_14, hw1, a11_3, a13_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 14, 0, 11, 0, 0, 0, 3, 5, 0, 7] [1, 13, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 0] [3, 5, 7, 11, 12, 14] [0, 1, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_14, hw1, a11_3, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 14, 0, 0, 0, 14, 0, 11, 0, 0, 18, 16, 0, 0, 7, 0, 10, 0, 1] [2, 0, 3, 12, 6, 0, 15, 0, 9, 17, 0, 0, 4, 0, 0, 8, 0, 0] [1, 5, 7, 10, 11, 14, 16, 18] [0, 2, 3, 4, 6, 8, 9, 12, 15, 17] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a10_18, hw2, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_17, a12_4, a15_8, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 17, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 18, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12] [0, 1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a9_10, a10_18, a18_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 11, 0, 0, 0, 3, 4] [1, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 7, 11, 12] [0, 1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 17, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw2, a17_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 19, 0, 4, 0, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 18, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 19] [0, 2, 9, 11, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_19, a12_4, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw2, a17_0, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw2, a17_0, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 9, 0, 17, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 7] [1, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 7, 9, 11, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a7_9, a9_17, hw2, a17_0, a20_7, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 0, 0, 0, 0, 14, 0, 12, 0, 0, 0, 0, 5, 0, 7] [1, 2, 3, 13, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 0] [5, 7, 12, 14] [0, 1, 2, 3, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a12_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 0, 0, 0, 0, 14, 0, 13, 0, 0, 0, 0, 0, 5, 7] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 13, 14] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a13_5, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 0, 0, 0, 0, 14, 0, 14, 0, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 14] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a14_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 0, 0, 0, 0, 14, 0, 15, 0, 0, 0, 0, 0, 0, 7, 7] [1, 2, 3, 12, 6, 0, 20, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8] [5, 7, 14, 15] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a14_7, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_20, a8_9, a9_10, a10_18, a12_4, a18_0, a20_8, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 3, 0, 12, 0, 14, 0, 16, 0, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 9, 17, 0, 4, 0, 0, 0, 8, 0, 0] [1, 3, 5, 7, 10, 12, 14, 16, 18] [0, 2, 4, 6, 8, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_17, a11_4, a15_8, a17_0, by simp⟩)
  · clear hwN hne hlt
    obtain ⟨w, hw2, hwN⟩ := ex 17 (by norm_num) [0, 10] (by decide)
    obtain ⟨hlt, hne⟩ := (hM 17 (by norm_num)).2.1 w hw2
    interval_cases w
    · simp at hwN
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [1, 3, 5, 7, 12, 14, 17] [0, 2, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a12_5, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 0 (by norm_num) [1, 2] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 0 (by norm_num)).2.1 w hw3
      interval_cases w
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [3, 0, 0, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 2, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 1] [0, 3, 5, 7, 12, 14, 17] [1, 2, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a3_12, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 2] [4, 0, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 5, 7, 12, 14, 17] [0, 4, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_14, hw1, a12_5, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [5, 0, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] [0, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 1] [0, 5, 7, 14, 17] [1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 14, 0, 17, 0, 0, 0, 0, 4, 0, 7, 0, 0, 2] [6, 0, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 7, 12, 14, 17] [0, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_14, hw1, a12_4, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [7, 0, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 7, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_17, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2] [8, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12, 17] [0, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [9, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_17, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2] [10, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12, 17] [0, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 2] [11, 0, 0, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [2, 3, 5, 7, 12, 14, 17] [0, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a5_14, hw1, a12_5, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [12, 0, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 2, 3, 13, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 1] [0, 5, 7, 12, 14, 17] [1, 2, 3, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_13, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [13, 0, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0] [0, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 1] [0, 5, 7, 13, 14, 17] [1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨hw3, a5_14, hw1, a13_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [14, 0, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 7, 0, 0, 0] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 7, 9, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a7_9, a9_17, a14_7, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2] [15, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [2, 3, 4, 5, 6, 7, 12, 17] [0, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2] [16, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [2, 3, 4, 5, 6, 7, 12, 17] [0, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [17, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_17, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 12, 5, 6, 7, 8, 16, 0, 19, 0, 4, 0, 0, 0, 10, 0, 0, 1] [18, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 19] [0, 9, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_19, a12_4, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_17, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [19, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 9, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a9_17, a17_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2] [20, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [2, 3, 4, 5, 6, 7, 12, 17] [0, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3] [1, 2, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [3, 5, 7, 12, 14, 17] [0, 1, 2, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_14, hw1, a12_5, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 11 (by norm_num) [3, 4] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 11 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 1, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 17] [0, 1, 2, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 2, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw3, a17_0, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 11, 0, 0, 14, 0, 17, 0, 0, 0, 5, 0, 0, 7, 0, 0, 0] [0, 3, 0, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 1] [0, 2, 5, 7, 11, 14, 17] [1, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a5_14, hw1, hw3, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 14, 0, 17, 0, 0, 0, 0, 0, 0, 7, 0, 0, 4] [1, 2, 11, 0, 0, 0, 15, 0, 9, 10, 18, 6, 0, 0, 0, 8, 0, 0, 0] [4, 5, 7, 14, 17] [0, 1, 2, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_14, hw1, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a6_15, a8_9, a9_10, a10_18, hw3, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 9, 0, 17, 0, 7, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 7, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a7_9, a9_17, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 8, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 17] [0, 1, 2, 8, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw3, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 9, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 10, 0, 0, 0, 0, 0, 0, 0] [4, 5, 6, 7, 17] [0, 1, 2, 9, 10, 11, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw3, a18_0, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [2, 0, 11, 0, 0, 14, 0, 17, 0, 0, 0, 12, 5, 0, 7, 0, 0, 0] [0, 3, 0, 13, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 1] [0, 2, 5, 7, 11, 12, 14, 17] [1, 3, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a5_14, hw1, hw3, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_13, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 11, 0, 0, 14, 0, 17, 0, 0, 0, 13, 0, 5, 7, 0, 0, 0] [0, 3, 0, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 1] [0, 2, 5, 7, 11, 13, 14, 17] [1, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a5_14, hw1, hw3, a13_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 9, 0, 17, 0, 14, 0, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 7, 9, 11, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a7_9, a9_17, hw3, a14_7, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 15, 0, 0, 0, 8, 0, 0, 0] [4, 5, 6, 7, 17] [0, 1, 2, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw3, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 0, 10, 18, 16, 0, 0, 0, 0, 9, 0, 0] [4, 5, 6, 7, 17] [0, 1, 2, 9, 10, 11, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a9_10, a10_18, hw3, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 17, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 19, 0, 4, 0, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 18, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 19] [0, 2, 9, 11, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_19, a12_4, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw3, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 11, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a9_17, hw3, a17_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] [1, 2, 11, 0, 0, 0, 0, 0, 9, 10, 18, 20, 0, 0, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 7, 17] [0, 1, 2, 8, 9, 10, 11, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_11, a8_9, a9_10, a10_18, hw3, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 0, 7, 0, 0, 5] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 14, 17] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 4 (by norm_num) [5, 6] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 4 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 1, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 17] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 2, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 3, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 17] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 7, 0, 0, 9, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a7_9, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 8, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 17] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a8_9, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 9, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 10, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0] [5, 6, 7, 17] [0, 1, 2, 3, 4, 9, 10, 12, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a9_10, a10_18, a12_4, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 11, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 13, 0, 6, 7, 8, 16, 0, 18, 0, 0, 5, 0, 0, 10, 0, 1] [2, 0, 11, 0, 12, 0, 0, 0, 0, 17, 0, 4, 4, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 13, 16, 18] [0, 2, 4, 9, 11, 12, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_13, a5_6, a6_7, a7_8, a8_16, a10_18, a13_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a12_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 13, 0, 0, 0, 0, 17, 0, 4, 0, 4, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a13_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 15, 0, 16, 0, 18, 0, 5, 0, 0, 8, 10, 0, 1] [2, 0, 11, 0, 14, 0, 0, 9, 0, 17, 0, 4, 0, 0, 7, 0, 0, 0] [1, 3, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 4, 7, 9, 11, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_15, a8_16, a10_18, a12_5, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a7_9, a9_17, a11_4, a14_7, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 15, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 6, 7, 17] [0, 1, 2, 3, 4, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 16, 0, 0, 0, 0, 10, 18, 0, 4, 0, 0, 0, 9, 0, 0] [5, 6, 7, 17] [0, 1, 2, 3, 4, 9, 10, 12, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a9_10, a10_18, a12_4, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 17, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 19, 0, 5, 0, 0, 0, 10, 0, 0, 1] [2, 0, 11, 0, 18, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 19] [0, 2, 4, 9, 11, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_19, a12_5, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 6, 7, 8, 16, 0, 18, 0, 5, 0, 0, 0, 10, 0, 1] [2, 0, 11, 0, 19, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 4, 9, 11, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_6, a6_7, a7_8, a8_16, a10_18, a12_5, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, hw3, a9_17, a11_4, a17_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 7, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] [1, 2, 3, 12, 20, 0, 0, 0, 9, 10, 18, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 7, 17] [0, 1, 2, 3, 4, 8, 9, 10, 12, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, hw1, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, hw3, a8_9, a9_10, a10_18, a12_4, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 2, 3, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 7] [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [7, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a7_9, a9_17, hw2, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 15 (by norm_num) [7, 8] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 15 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 12, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 2, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 4, 5, 6, 12, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [2, 3, 4, 5, 6, 12, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 12, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 9, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 18, 0, 4, 0, 0, 10, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 10, 12, 15, 18] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a10_18, a12_4, hw3, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 15, 0, 0, 0, 0, 3, 4, 0, 0, 11] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 11, 12, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a11_3, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 12] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 12, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a12_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 4, 0, 13] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 13, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a13_4, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 14] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 14, 15] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 18, 0, 4, 0, 0, 16, 10, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 10, 12, 15, 16, 18] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a10_18, a12_4, hw3, a16_10, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 17, 0, 0] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 18, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 12, 15, 18] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 19, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 12, 15, 19] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, a19_0, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 20 (by norm_num) [7, 8] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 20 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 12, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [1, 2, 3, 4, 5, 6, 12, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [2, 3, 4, 5, 6, 12, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 12, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 5] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 9] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 18, 0, 4, 0, 0, 20, 0, 0, 0, 0, 10] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 10, 12, 15, 18, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a10_18, a12_4, hw3, a18_0, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 0, 0, 0, 3, 4, 0, 0, 20, 0, 0, 0, 0, 11] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 11, 12, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a11_3, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 12] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 12, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a12_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 15, 0, 0, 0, 0, 0, 0, 4, 0, 20, 0, 0, 0, 0, 13] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [4, 5, 6, 13, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_15, a13_4, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 6, 20, 0, 0, 0, 0, 14] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 14, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a14_6, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 15] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [5, 6, 15, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, hw3, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 18, 0, 4, 0, 0, 20, 10, 0, 0, 0, 16] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 10, 12, 15, 16, 18, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a10_18, a12_4, hw3, a16_10, a18_0, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 8, 16, 0, 18, 0, 5, 0, 7, 0, 10, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 0, 17, 0, 4, 0, 0, 0, 20, 0, 0, 0, 0, 17] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18] [0, 2, 4, 6, 9, 11, 15, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, a7_8, a8_16, a10_18, a12_5, a14_7, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a9_17, a11_4, hw3, a17_0, hw4, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 18] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 12, 15, 18, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, a18_0, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 15, 0, 0, 0, 0, 0, 4, 0, 0, 20, 0, 0, 0, 0, 19] [0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 8] [0, 1, 2, 3, 4, 5, 6, 12, 15, 19, 20] [8, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a12_4, hw3, a19_0, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_17, hw2, by simp⟩)
        · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [1, 2, 3, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 9] [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [9, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, hw2, by simp⟩)
    · simp at hwN
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 2 (by norm_num) [3, 11] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw3
      interval_cases w
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, hw3, a9_17, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 17, 0, 0, 0, 3, 4, 0, 0, 0, 0, 11] [1, 2, 1, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12, 17] [0, 1, 2, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · exact absurd rfl hne
      · simp at hwN
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 0, 14, 0, 17, 0, 0, 0, 3, 5, 0, 7, 0, 0, 11] [1, 2, 4, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 5, 7, 11, 12, 14, 17] [0, 1, 2, 4, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a5_14, hw1, a11_3, a12_5, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, hw3, a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 5, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] [0, 3, 0, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 1] [0, 2, 5, 7, 14, 17] [1, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, hw3, a5_14, hw1, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 14, 0, 17, 0, 0, 0, 3, 4, 0, 7, 0, 0, 11] [1, 2, 6, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 7, 11, 12, 14, 17] [0, 1, 2, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_14, hw1, a11_3, a12_4, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, hw3, a6_15, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [2, 0, 7, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 7, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, hw3, a7_9, a9_17, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 17, 0, 0, 0, 3, 4, 0, 0, 0, 0, 11] [1, 2, 8, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12, 17] [0, 1, 2, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, hw3, a8_9, a9_10, a10_18, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 9, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, hw3, a9_17, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 17, 0, 0, 0, 3, 4, 0, 0, 0, 0, 11] [1, 2, 10, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12, 17] [0, 1, 2, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, hw3, a9_10, a10_18, a18_0, by simp⟩)
      · simp at hwN
      · clear hwN hne hlt
        exact fin [2, 0, 12, 0, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 3, 0, 13, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 1] [0, 2, 5, 7, 12, 14, 17] [1, 3, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, hw3, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_13, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [2, 0, 13, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0] [0, 3, 0, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 1] [0, 2, 5, 7, 13, 14, 17] [1, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, hw3, a5_14, hw1, a13_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_1, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 1] [2, 0, 14, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 7, 0, 0, 0] [1, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [0, 2, 7, 9, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, hw3, a7_9, a9_17, a14_7, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 17, 0, 0, 0, 3, 4, 0, 0, 0, 0, 11] [1, 2, 15, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 0] [3, 4, 5, 6, 7, 11, 12, 17] [0, 1, 2, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, hw3, a8_9, a9_10, a10_18, a15_8, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 17, 0, 0, 0, 3, 4, 0, 0, 0, 0, 11] [1, 2, 16, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 0] [3, 4, 5, 6, 7, 11, 12, 17] [0, 1, 2, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, hw3, a9_10, a10_18, a16_9, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 17, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, hw3, a9_17, a17_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 19, 0, 4, 0, 0, 0, 10, 0, 0, 1] [2, 0, 18, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 19] [0, 2, 9, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_19, a12_4, a16_10, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, hw3, a9_17, a17_0, a18_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 3, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 1] [2, 0, 19, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18] [0, 2, 9, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, hw3, a9_17, a17_0, a19_0, by simp⟩)
      · clear hwN hne hlt
        exact fin [0, 0, 0, 12, 5, 6, 7, 17, 0, 0, 0, 3, 4, 0, 0, 0, 0, 11] [1, 2, 20, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8] [3, 4, 5, 6, 7, 11, 12, 17] [0, 1, 2, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, hw1, a11_3, a12_4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, hw3, a8_9, a9_10, a10_18, a18_0, a20_8, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 12] [1, 2, 3, 13, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 0] [5, 7, 12, 14, 17] [0, 1, 2, 3, 4, 6, 8, 9, 10, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a12_5, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 0, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 5, 7, 0, 0, 13] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 13, 14, 17] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a13_5, a14_7, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 2, 3, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 7, 0, 0, 14] [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [7, 9, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a7_9, a9_17, a14_7, hw2, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 2, 3, 12, 5, 6, 20, 0, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 0, 0, 8] [0, 0, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 7, 0, 15] [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 18, 20] [7, 9, 15, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_20, a8_16, a10_18, a12_4, a16_10, a18_0, a20_8, by simp⟩) (by simp only [fmc]; exact ⟨a7_9, a9_17, a15_7, hw2, by simp⟩)
    · clear hwN hne hlt
      obtain ⟨w, hw3, hwN⟩ := ex 19 (by norm_num) [0, 1] (by decide)
      obtain ⟨hlt, hne⟩ := (hM 19 (by norm_num)).2.1 w hw3
      interval_cases w
      · simp at hwN
      · simp at hwN
      · clear hwN hne hlt
        exact fin [1, 3, 0, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 0, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 19, 2] [0, 1, 3, 5, 7, 12, 14, 17] [2, 4, 6, 8, 9, 10, 11, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_3, a3_12, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 1 (by norm_num) [2, 3] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 1 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 19, 3] [1, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw4, a9_17, a17_0, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 4, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 5, 7, 12, 14, 17] [1, 4, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 5, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] [0, 0, 0, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 19, 3] [0, 1, 5, 7, 14, 17] [3, 4, 6, 8, 9, 10, 12, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw4, a5_14, hw1, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 14, 0, 17, 0, 0, 0, 0, 4, 0, 7, 0, 0, 0] [0, 6, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 4, 5, 7, 12, 14, 17] [1, 6, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_14, hw1, a12_4, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a6_15, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 19, 3] [1, 7, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 19] [0, 1, 7, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw4, a7_9, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 8, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12, 17] [1, 8, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a8_9, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 19, 3] [1, 9, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw4, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12, 17] [1, 9, 10, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a9_10, a10_18, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 11, 0, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 5, 7, 12, 14, 17] [1, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 12, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 0, 0, 13, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 19, 3] [0, 1, 5, 7, 12, 14, 17] [3, 4, 6, 8, 9, 10, 13, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw4, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a3_13, a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 13, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0] [0, 0, 0, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 19, 3] [0, 1, 5, 7, 13, 14, 17] [3, 4, 6, 8, 9, 10, 12, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, hw4, a5_14, hw1, a13_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 19, 3] [1, 14, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 7, 0, 0, 0] [3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 19] [0, 1, 7, 9, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw4, a7_9, a9_17, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 15, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12, 17] [1, 8, 9, 10, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a8_9, a9_10, a10_18, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 16, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 1] [0, 2, 3, 4, 5, 6, 7, 12, 17] [1, 9, 10, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a9_10, a10_18, a16_9, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 16, 0, 18, 0, 4, 0, 0, 0, 10, 0, 19, 3] [1, 17, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 19] [0, 1, 9, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_18, a12_4, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw4, a9_17, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 16, 0, 19, 0, 4, 0, 0, 0, 10, 0, 0, 3] [1, 18, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 4, 5, 6, 7, 8, 10, 12, 16, 19] [0, 1, 9, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a10_19, a12_4, a16_10, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, hw4, a9_17, a17_0, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 19, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1, 1] [0, 2, 3, 4, 5, 6, 7, 12, 17] [1, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a9_10, a10_18, a18_1, a19_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 20, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8] [0, 2, 3, 4, 5, 6, 7, 12, 17] [1, 8, 9, 10, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨hw4, a8_9, a9_10, a10_18, a18_1, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 0, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 4] [0, 1, 2, 3, 5, 7, 12, 14, 17] [4, 6, 8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a4_6, a6_15, a8_9, a9_10, a10_18, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 13 (by norm_num) [4, 5] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 13 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 1, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 2, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 3, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 14, 0, 17, 0, 0, 0, 4, 0, 0, 7, 0, 0, 0] [0, 3, 0, 12, 0, 0, 15, 0, 9, 10, 18, 0, 13, 6, 0, 8, 0, 0, 1] [0, 2, 4, 5, 7, 11, 14, 17] [1, 3, 6, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_14, hw1, a11_4, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a6_15, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 7, 0, 0, 0, 0] [5, 6, 8, 10, 15, 16, 18, 19] [0, 1, 2, 3, 7, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 17, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 8, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11, 17] [1, 3, 8, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 9, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 17, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 10, 0, 0, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11, 17] [1, 3, 9, 10, 12, 13, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 3, 13, 11, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 9, 11, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a11_3, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 12, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 15, 0, 16, 0, 18, 0, 0, 0, 0, 8, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 9, 0, 17, 0, 0, 13, 14, 7, 0, 0, 0] [5, 6, 8, 10, 15, 16, 18, 19] [0, 1, 2, 3, 7, 9, 12, 13, 14, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_15, a8_16, a10_18, a15_8, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a7_9, a9_17, a12_13, hw4, a14_7, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 17, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 15, 0, 8, 0, 0, 1] [0, 2, 4, 5, 6, 7, 11, 17] [1, 3, 8, 9, 10, 12, 13, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a15_8, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 17, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 16, 0, 0, 9, 0, 1] [0, 2, 4, 5, 6, 7, 11, 17] [1, 3, 9, 10, 12, 13, 16, 18] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a16_9, a18_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 18, 0, 0, 0, 0, 0, 10, 0, 19, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 17, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 18, 19] [0, 1, 2, 3, 9, 12, 13, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_18, a16_10, a18_19, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 19, 0, 0, 0, 0, 0, 10, 0, 0, 5] [1, 2, 3, 12, 0, 0, 0, 0, 0, 17, 0, 0, 13, 18, 0, 0, 0, 0, 0] [5, 6, 7, 8, 10, 16, 19] [0, 1, 2, 3, 9, 12, 13, 17, 18] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a10_19, a16_10, hw3, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a9_17, a12_13, hw4, a17_0, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 17, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 18, 0, 13, 19, 0, 0, 0, 0, 1, 1] [0, 2, 4, 5, 6, 7, 11, 17] [1, 3, 9, 10, 12, 13, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a9_10, a10_18, a12_13, hw4, a18_1, a19_1, by simp⟩)
        · clear hwN hne hlt
          exact fin [2, 0, 11, 0, 5, 6, 7, 17, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 3, 0, 12, 0, 0, 0, 0, 9, 10, 18, 0, 13, 20, 0, 0, 0, 0, 1, 0, 8] [0, 2, 4, 5, 6, 7, 11, 17] [1, 3, 8, 9, 10, 12, 13, 18, 20] (by decide) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_5, a5_6, a6_7, hw1, a11_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a1_3, a3_12, a8_9, a9_10, a10_18, a12_13, hw4, a18_1, a20_8, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 14, 0, 17, 0, 0, 0, 0, 4, 0, 7, 0, 0, 0] [0, 0, 0, 0, 0, 0, 15, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 6] [0, 1, 2, 3, 4, 5, 7, 12, 14, 17] [6, 8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_14, hw1, a12_4, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a6_15, a8_9, a9_10, a10_18, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [9, 16] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [0, 1, 2, 3, 4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 5, 6, 7, 8, 1, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [1, 2, 3, 4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 7, 8, 2, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [2, 3, 4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 3, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [3, 4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [4, 5, 6, 7, 8] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 10, 0, 18, 0, 4, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 18] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a10_18, a12_4, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 11, 0, 0, 3, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [3, 4, 5, 6, 7, 8, 11, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 12, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 13, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [4, 5, 6, 7, 8, 13] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw4, a13_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 14, 0, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8, 14] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a14_6, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8, 15] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 15, 0, 17, 0, 0, 0, 4, 0, 0, 8, 0, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 7] [0, 1, 2, 3, 4, 5, 6, 8, 12, 15, 17] [7, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a7_9, a9_10, a10_18, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 18, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 18] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 19, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 19] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, a19_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8, 20] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 8] [0, 1, 2, 3, 4, 5, 6, 7, 12, 17] [8, 9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 9] [0, 1, 2, 3, 4, 5, 6, 7, 12, 17] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 10] [0, 1, 2, 3, 4, 5, 6, 7, 12, 17] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 0, 0, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 19, 11] [0, 1, 2, 3, 5, 7, 12, 14, 17] [4, 6, 8, 9, 10, 11, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 13, 0, 14, 0, 17, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0] [0, 0, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 19, 12] [0, 1, 2, 3, 5, 7, 13, 14, 17] [4, 6, 8, 9, 10, 12, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_13, a5_14, hw1, a13_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0] [0, 0, 0, 0, 6, 0, 15, 0, 9, 10, 18, 0, 0, 4, 0, 8, 0, 0, 19, 13] [0, 1, 2, 3, 5, 7, 12, 14, 17] [4, 6, 8, 9, 10, 13, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a5_14, hw1, a12_5, a14_7, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a4_6, a6_15, a8_9, a9_10, a10_18, a13_4, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 8 (by norm_num) [9, 16] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 8 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [0, 1, 2, 3, 4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 5, 6, 7, 8, 1, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [1, 2, 3, 4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 7, 8, 2, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [2, 3, 4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 3, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [3, 4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [4, 5, 6, 7, 8] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 5] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · exact absurd rfl hne
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 10, 0, 18, 0, 4, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 18] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a10_18, a12_4, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 11, 0, 0, 3, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [3, 4, 5, 6, 7, 8, 11, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a11_3, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 12, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [4, 5, 6, 7, 8, 12] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw4, a12_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 13, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [4, 5, 6, 7, 8, 13] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, hw4, a13_4, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 14, 0, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8, 14] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a14_6, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 15, 0, 0, 0, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8, 15] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a15_7, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · simp at hwN
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 15, 0, 17, 0, 0, 0, 4, 0, 0, 8, 0, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 10, 18, 0, 0, 0, 7, 0, 0, 0, 19, 14] [0, 1, 2, 3, 4, 5, 6, 8, 12, 15, 17] [7, 9, 10, 14, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, hw4, a12_4, a15_8, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a7_9, a9_10, a10_18, a14_7, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 18, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 18] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 19, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 19] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, hw4, a12_4, a19_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 9, 16] [5, 6, 7, 8, 20] [9, 16, 17] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a9_17, a16_9, hw2, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 8, 0, 0, 19, 15] [0, 1, 2, 3, 4, 5, 6, 7, 12, 17] [8, 9, 10, 15, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a15_8, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 9, 0, 19, 16] [0, 1, 2, 3, 4, 5, 6, 7, 12, 17] [9, 10, 16, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a16_9, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        obtain ⟨w, hw4, hwN⟩ := ex 16 (by norm_num) [9, 10] (by decide)
        obtain ⟨hlt, hne⟩ := (hM 16 (by norm_num)).2.1 w hw4
        interval_cases w
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 16, 0, 0, 0, 4, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a12_4, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 2, 3, 12, 5, 6, 7, 8, 16, 0, 0, 0, 4, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [1, 2, 3, 4, 5, 6, 7, 8, 12, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a12_4, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 3, 12, 5, 6, 7, 8, 16, 0, 0, 0, 4, 0, 0, 0, 2] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [2, 3, 4, 5, 6, 7, 8, 12, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a12_4, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 16, 0, 0, 0, 4, 0, 0, 0, 3] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [3, 4, 5, 6, 7, 8, 12, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a12_4, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 4] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [4, 5, 6, 7, 8, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 5] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [5, 6, 7, 8, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 6] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [5, 6, 7, 8, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [5, 6, 7, 8, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 8] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [5, 6, 7, 8, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · simp at hwN
        · simp at hwN
        · clear hwN hne hlt
          exact fin [0, 0, 0, 12, 5, 6, 7, 8, 16, 0, 0, 3, 4, 0, 0, 0, 11] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [3, 4, 5, 6, 7, 8, 11, 12, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a11_3, a12_4, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 16, 0, 0, 0, 4, 0, 0, 0, 12] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [4, 5, 6, 7, 8, 12, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_16, a12_4, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 5, 6, 7, 8, 16, 0, 0, 0, 0, 4, 0, 0, 13] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [4, 5, 6, 7, 8, 13, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a4_5, a5_6, a6_7, a7_8, a8_16, a13_4, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 6, 0, 14] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [5, 6, 7, 8, 14, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a14_6, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 7, 15] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [5, 6, 7, 8, 15, 16] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, a15_7, hw4, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
        · exact absurd rfl hne
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 14, 0, 17, 0, 0, 0, 0, 0, 0, 7, 0, 17, 16] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 14, 16, 17] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a14_7, hw4, hw2, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [1, 2, 3, 12, 5, 6, 7, 8, 16, 0, 0, 0, 4, 0, 0, 0, 18, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19, 0, 0, 0, 0, 0, 0, 10, 0, 17] [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 18] [9, 10, 17, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, a7_8, a8_16, a12_4, hw4, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_19, a17_10, hw3, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 3, 0, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 19, 16, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [1, 3, 5, 7, 12, 14, 16, 17, 19] [0, 2, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a12_5, a14_7, hw4, hw2, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
        · clear hwN hne hlt
          exact fin [0, 0, 0, 0, 0, 6, 7, 8, 16, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 7] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 10, 19, 17] [5, 6, 7, 8, 16, 20] [9, 10, 17, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a5_6, a6_7, a7_8, a8_16, hw4, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a17_10, a18_19, hw3, by simp⟩)
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 18] [0, 1, 2, 3, 4, 5, 6, 7, 12, 17] [9, 10, 18, 19] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a9_10, a10_18, a18_19, hw3, by simp⟩)
      · exact absurd rfl hne
      · clear hwN hne hlt
        exact fin [1, 2, 3, 12, 5, 6, 7, 17, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 18, 0, 0, 0, 0, 0, 0, 0, 19, 20, 8] [0, 1, 2, 3, 4, 5, 6, 7, 12, 17] [8, 9, 10, 18, 19, 20] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_7, hw1, a12_4, a17_0, by simp⟩) (by simp only [fmc]; exact ⟨a8_9, a9_10, a10_18, a18_19, hw3, a20_8, by simp⟩)
    · exact absurd rfl hne
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 18, 1] [2, 0, 11, 0, 6, 0, 15, 0, 9, 10, 19, 4, 0, 0, 0, 8, 0, 0, 0, 0] [1, 3, 5, 7, 12, 14, 17, 18] [0, 2, 4, 6, 8, 9, 10, 11, 15, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a12_5, a14_7, hw2, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_19, a11_4, a15_8, a19_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [0, 3, 0, 12, 0, 14, 0, 17, 0, 0, 0, 0, 5, 0, 7, 0, 0, 19, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [1, 3, 5, 7, 12, 14, 17, 19] [0, 2, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a12_5, a14_7, hw2, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
    · clear hwN hne hlt
      exact fin [1, 2, 3, 12, 5, 6, 15, 0, 16, 0, 18, 0, 4, 0, 0, 8, 10, 0, 0] [0, 0, 0, 0, 0, 0, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 7] [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] [7, 9, 17, 20] (by decide) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_5, a5_6, a6_15, a8_16, a10_18, a12_4, a15_8, a16_10, a18_0, by simp⟩) (by simp only [fmc]; exact ⟨a7_9, a9_17, hw2, a20_7, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 3, 0, 12, 0, 14, 0, 18, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 9, 10, 19, 4, 0, 0, 0, 8, 0, 0, 0, 0] [1, 3, 5, 7, 12, 14, 18] [0, 2, 4, 6, 8, 9, 10, 11, 15, 19] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a12_5, a14_7, a18_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_19, a11_4, a15_8, a19_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 3, 0, 12, 0, 14, 0, 19, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 1] [2, 0, 11, 0, 6, 0, 15, 0, 9, 10, 18, 4, 0, 0, 0, 8, 0, 0, 0] [1, 3, 5, 7, 12, 14, 19] [0, 2, 4, 6, 8, 9, 10, 11, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a1_3, a3_12, a5_14, hw1, a12_5, a14_7, a19_1, by simp⟩) (by simp only [fmc]; exact ⟨a0_2, a2_11, a4_6, a6_15, a8_9, a9_10, a10_18, a11_4, a15_8, a18_0, by simp⟩)
  · clear hwN hne hlt
    exact fin [0, 0, 0, 0, 0, 14, 0, 20, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] [1, 2, 3, 12, 6, 0, 15, 0, 9, 10, 18, 0, 4, 0, 0, 8, 0, 0, 0] [5, 7, 14, 20] [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 18] (by decide) (by simp only [fmc]; exact ⟨a5_14, hw1, a14_7, a20_7, by simp⟩) (by simp only [fmc]; exact ⟨a0_1, a1_2, a2_3, a3_12, a4_6, a6_15, a8_9, a9_10, a10_18, a12_4, a15_8, a18_0, by simp⟩)
