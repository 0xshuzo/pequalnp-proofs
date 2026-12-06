import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28855_aux

def pos (L k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if pos L k i + 1 < L then pos L k i + 1 else k

theorem pos_lt (L k : ℕ) (hk : k < L) : ∀ i, pos L k i < L
  | 0 => by simp [pos]; omega
  | i + 1 => by
    simp only [pos]
    split_ifs with h
    · exact h
    · exact hk

theorem walk (R : ℕ → ℕ → Prop) (s : List ℕ) (k : ℕ) (hk : k < s.length)
    (harc : ∀ i < s.length, R (s.getD i 0) (s.getD (if i + 1 < s.length then i + 1 else k) 0)) :
    ∃ p : ℕ → ℕ, p 0 = s.getD 0 0 ∧ (∀ i, R (p i) (p (i + 1))) ∧ ∀ i, p i ∈ s := by
  refine ⟨fun i => s.getD (pos s.length k i) 0, rfl, ?_, ?_⟩
  · intro i
    have := harc (pos s.length k i) (pos_lt _ _ hk i)
    simpa [pos] using this
  · intro i
    have h := pos_lt _ _ hk i
    show s.getD (pos s.length k i) 0 ∈ s
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h

theorem leaf (M : List (List ℕ)) (sa sb : List ℕ) (ka kb : ℕ) (hka : ka < sa.length)
    (hkb : kb < sb.length) (h0a : sa.getD 0 0 = 8) (h0b : sb.getD 0 0 = 10)
    (hd : ∀ a ∈ sa, a ∉ sb)
    (arcA : ∀ i < sa.length, sa.getD (if i + 1 < sa.length then i + 1 else ka) 0 ∈ M.getD (sa.getD i 0) [])
    (arcB : ∀ i < sb.length, sb.getD (if i + 1 < sb.length then i + 1 else kb) 0 ∈ M.getD (sb.getD i 0) []) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨p, p0, pR, pm⟩ := walk (fun v w => w ∈ M.getD v []) sa ka hka arcA
  obtain ⟨q, q0, qR, qm⟩ := walk (fun v w => w ∈ M.getD v []) sb kb hkb arcB
  refine ⟨p, q, p0.trans h0a, q0.trans h0b, fun i => ⟨pR i, qR i⟩, ?_⟩
  intro i j e
  exact hd (p i) (pm i) (e ▸ qm j)

theorem pick (L : List ℕ) (v a b : ℕ) (hc : 3 ≤ L.toFinset.card)
    (hl : ∀ w ∈ L, w < 12 ∧ w ≠ v) : ∃ w ∈ L, w < 12 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
  have h1 : 0 < ((L.toFinset.erase a).erase b).card := by
    have := Finset.pred_card_le_card_erase (s := L.toFinset.erase a) (a := b)
    have := Finset.pred_card_le_card_erase (s := L.toFinset) (a := a)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 h1
  simp only [Finset.mem_erase, List.mem_toFinset] at hw
  exact ⟨w, hw.2.2, (hl w hw.2.2).1, (hl w hw.2.2).2, hw.2.1, hw.1⟩

end PEqualNP.Outside.L_lib_28855_aux

set_option maxHeartbeats 8000000 in
open PEqualNP.Outside.L_lib_28855_aux in
theorem PEqualNP.Outside.L_lib_28855 : let N : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 10], [5, 11], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen h
  have a0_1 : (1 : ℕ) ∈ M.getD 0 [] := (h 0 (by norm_num)).1 1 (by simp [N])
  have a0_7 : (7 : ℕ) ∈ M.getD 0 [] := (h 0 (by norm_num)).1 7 (by simp [N])
  have a1_2 : (2 : ℕ) ∈ M.getD 1 [] := (h 1 (by norm_num)).1 2 (by simp [N])
  have a1_8 : (8 : ℕ) ∈ M.getD 1 [] := (h 1 (by norm_num)).1 8 (by simp [N])
  have a2_3 : (3 : ℕ) ∈ M.getD 2 [] := (h 2 (by norm_num)).1 3 (by simp [N])
  have a2_9 : (9 : ℕ) ∈ M.getD 2 [] := (h 2 (by norm_num)).1 9 (by simp [N])
  have a3_4 : (4 : ℕ) ∈ M.getD 3 [] := (h 3 (by norm_num)).1 4 (by simp [N])
  have a3_10 : (10 : ℕ) ∈ M.getD 3 [] := (h 3 (by norm_num)).1 10 (by simp [N])
  have a4_5 : (5 : ℕ) ∈ M.getD 4 [] := (h 4 (by norm_num)).1 5 (by simp [N])
  have a4_11 : (11 : ℕ) ∈ M.getD 4 [] := (h 4 (by norm_num)).1 11 (by simp [N])
  have a5_0 : (0 : ℕ) ∈ M.getD 5 [] := (h 5 (by norm_num)).1 0 (by simp [N])
  have a5_6 : (6 : ℕ) ∈ M.getD 5 [] := (h 5 (by norm_num)).1 6 (by simp [N])
  have a6_0 : (0 : ℕ) ∈ M.getD 6 [] := (h 6 (by norm_num)).1 0 (by simp [N])
  have a6_1 : (1 : ℕ) ∈ M.getD 6 [] := (h 6 (by norm_num)).1 1 (by simp [N])
  have a7_1 : (1 : ℕ) ∈ M.getD 7 [] := (h 7 (by norm_num)).1 1 (by simp [N])
  have a7_2 : (2 : ℕ) ∈ M.getD 7 [] := (h 7 (by norm_num)).1 2 (by simp [N])
  have a8_2 : (2 : ℕ) ∈ M.getD 8 [] := (h 8 (by norm_num)).1 2 (by simp [N])
  have a8_3 : (3 : ℕ) ∈ M.getD 8 [] := (h 8 (by norm_num)).1 3 (by simp [N])
  have a9_3 : (3 : ℕ) ∈ M.getD 9 [] := (h 9 (by norm_num)).1 3 (by simp [N])
  have a9_4 : (4 : ℕ) ∈ M.getD 9 [] := (h 9 (by norm_num)).1 4 (by simp [N])
  have a10_4 : (4 : ℕ) ∈ M.getD 10 [] := (h 10 (by norm_num)).1 4 (by simp [N])
  have a10_5 : (5 : ℕ) ∈ M.getD 10 [] := (h 10 (by norm_num)).1 5 (by simp [N])
  have a11_5 : (5 : ℕ) ∈ M.getD 11 [] := (h 11 (by norm_num)).1 5 (by simp [N])
  have a11_6 : (6 : ℕ) ∈ M.getD 11 [] := (h 11 (by norm_num)).1 6 (by simp [N])
  obtain ⟨w0, hw0, hl0, hv0, ha0, hb0⟩ := pick (M.getD 8 []) 8 2 3 (h 8 (by norm_num)).2.2 (h 8 (by norm_num)).2.1
  rcases (show w0 = 0 ∨ w0 = 1 ∨ w0 = 4 ∨ w0 = 5 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 9 ∨ w0 = 10 ∨ w0 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 8 > 0
    obtain ⟨w1, hw1, hl1, hv1, ha1, hb1⟩ := pick (M.getD 6 []) 6 0 1 (h 6 (by norm_num)).2.2 (h 6 (by norm_num)).2.1
    rcases (show w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 ∨ w1 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 6 > 2
      exact leaf M [8, 0, 1] [10, 5, 6, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 3
      exact leaf M [8, 0, 1] [10, 5, 6, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 4
      exact leaf M [8, 0, 1] [10, 4, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 5
      exact leaf M [8, 0, 1] [10, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 7
      exact leaf M [8, 0, 1] [10, 5, 6, 7, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 8
      obtain ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ := pick (M.getD 5 []) 5 0 6 (h 5 (by norm_num)).2.2 (h 5 (by norm_num)).2.1
      rcases (show w2 = 1 ∨ w2 = 2 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 ∨ w2 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 5 > 1
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 7 []) 7 1 2 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 7 > 0
          exact leaf M [8, 0, 7] [10, 5, 1, 2, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 3
          exact leaf M [8, 2, 9, 4, 11, 6] [10, 5, 0, 7, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 4
          exact leaf M [8, 0, 7, 4, 11, 6] [10, 5, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 5
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 6
          exact leaf M [8, 0, 7, 6] [10, 5, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 8
          exact leaf M [8, 0, 7] [10, 5, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 9
          exact leaf M [8, 0, 7, 9, 4, 11, 6] [10, 5, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 10
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 7] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 11
          exact leaf M [8, 0, 7, 11, 6] [10, 5, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 5 > 2
        exact leaf M [8, 0, 1] [10, 5, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 5 > 3
        exact leaf M [8, 0, 1] [10, 5, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 5 > 4
        exact leaf M [8, 0, 1] [10, 4, 5] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 5 > 7
        exact leaf M [8, 0, 1] [10, 5, 7, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 5 > 8
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 9 []) 9 3 4 (h 9 (by norm_num)).2.2 (h 9 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 9 > 0
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 9 > 1
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 1, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 9 > 2
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 1, 2, 9] 0 4 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 9 > 5
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 1, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 9 > 6
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 10 []) 10 4 5 (h 10 (by norm_num)).2.2 (h 10 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 10 > 0
            exact leaf M [8, 3, 4, 5] [10, 0, 1, 2, 9, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 10 > 1
            exact leaf M [8, 3, 4, 5] [10, 1, 2, 9, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 10 > 2
            exact leaf M [8, 0, 1] [10, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 10 > 3
            exact leaf M [8, 0, 1] [10, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 10 > 6
            exact leaf M [8, 3, 4, 5] [10, 6, 1, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 10 > 7
            exact leaf M [8, 0, 1] [10, 7, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 10 > 8
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 11 []) 11 5 6 (h 11 (by norm_num)).2.2 (h 11 (by norm_num)).2.1
            rcases (show w5 = 0 ∨ w5 = 1 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 11 > 0
              obtain ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
              rcases (show w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 6 ∨ w6 = 7 ∨ w6 = 9 ∨ w6 = 10 ∨ w6 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · -- 1 > 0
                exact leaf M [8, 2, 9, 6] [10, 5, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 1 > 3
                exact leaf M [8, 2, 9, 6] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 1 > 4
                exact leaf M [8, 2, 9, 6] [10, 4, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 1 > 5
                exact leaf M [8, 2, 9, 6] [10, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 1 > 6
                exact leaf M [8, 0, 7, 2, 3, 4, 11] [10, 5, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 1 > 7
                exact leaf M [8, 2, 9, 6] [10, 5, 0, 1, 7] 0 3 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 1 > 9
                exact leaf M [8, 0, 7, 2, 3, 4, 11] [10, 5, 6, 1, 9] 1 2 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 1 > 10
                exact leaf M [8, 2, 9, 6] [10, 5, 0, 1] 0 0 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 1 > 11
                exact leaf M [8, 2, 9, 6] [10, 4, 11, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 1
              exact leaf M [8, 3, 4, 11, 1] [10, 5, 0, 7, 2, 9, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 2
              exact leaf M [8, 0, 1] [10, 4, 11, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 3
              exact leaf M [8, 0, 1] [10, 4, 11, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 4
              exact leaf M [8, 0, 1] [10, 4, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 7
              exact leaf M [8, 0, 1] [10, 4, 11, 7, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 8
              exact leaf M [8, 3, 4, 11] [10, 5, 6, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 9
              exact leaf M [8, 0, 1] [10, 4, 11, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 10
              exact leaf M [8, 0, 1] [10, 4, 11] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 10 > 9
            exact leaf M [8, 0, 1] [10, 9, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 10 > 11
            exact leaf M [8, 3, 4, 5] [10, 11, 6, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 9 > 7
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 7, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 9 > 8
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 7 []) 7 1 2 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 7 > 0
            exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 7 > 3
            exact leaf M [8, 2, 9] [10, 5, 0, 7, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 7 > 4
            exact leaf M [8, 2, 9] [10, 4, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 7 > 5
            exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 7 > 6
            exact leaf M [8, 2, 9] [10, 5, 0, 7, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 7 > 8
            exact leaf M [8, 0, 7] [10, 5, 6, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 7 > 9
            exact leaf M [8, 0, 7, 9] [10, 5, 6, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 7 > 10
            exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 7 > 11
            exact leaf M [8, 2, 9] [10, 5, 0, 7, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 9 > 10
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 1, 2, 9] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 9 > 11
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 4 []) 4 5 11 (h 4 (by norm_num)).2.2 (h 4 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 4 > 0
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
            rcases (show w5 = 0 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 1 > 0
              exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 3
              exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 4
              exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 5
              exact leaf M [8, 2, 9, 11, 6] [10, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 6
              exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 7
              exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1, 7] 0 3 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 9
              exact leaf M [8, 0, 7, 2, 3, 4] [10, 5, 6, 1, 9, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 10
              exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 11
              exact leaf M [8, 0, 7, 2, 3, 4] [10, 5, 6, 1, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 4 > 1
            exact leaf M [8, 3, 4, 1] [10, 5, 0, 7, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 4 > 2
            exact leaf M [8, 0, 1] [10, 4, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 4 > 3
            exact leaf M [8, 0, 1] [10, 4, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 4 > 6
            exact leaf M [8, 3, 4, 6] [10, 5, 0, 1, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 4 > 7
            exact leaf M [8, 0, 1] [10, 4, 7, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 4 > 8
            exact leaf M [8, 3, 4] [10, 5, 0, 1, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 4 > 9
            exact leaf M [8, 0, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 4 > 10
            exact leaf M [8, 0, 1] [10, 4] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 5 > 9
        exact leaf M [8, 0, 1] [10, 4, 5, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 5 > 10
        exact leaf M [8, 0, 1] [10, 5] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 5 > 11
        exact leaf M [8, 0, 1] [10, 5, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 9
      exact leaf M [8, 0, 1] [10, 4, 5, 6, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 10
      exact leaf M [8, 0, 1] [10, 5, 6] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 11
      exact leaf M [8, 0, 1] [10, 4, 11, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
  · -- 8 > 1
    exact leaf M [8, 1] [10, 5, 0, 7, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
  · -- 8 > 4
    exact leaf M [8, 4, 11, 6, 1] [10, 5, 0, 7, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
  · -- 8 > 5
    obtain ⟨w1, hw1, hl1, hv1, ha1, hb1⟩ := pick (M.getD 6 []) 6 0 1 (h 6 (by norm_num)).2.2 (h 6 (by norm_num)).2.1
    rcases (show w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 ∨ w1 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 6 > 2
      exact leaf M [8, 5, 0, 1] [10, 4, 11, 6, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 3
      exact leaf M [8, 5, 0, 1] [10, 4, 11, 6, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 4
      exact leaf M [8, 5, 0, 1] [10, 4, 11, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 5
      obtain ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ := pick (M.getD 11 []) 11 5 6 (h 11 (by norm_num)).2.2 (h 11 (by norm_num)).2.1
      rcases (show w2 = 0 ∨ w2 = 1 ∨ w2 = 2 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 11 > 0
        exact leaf M [8, 3, 4, 11, 0, 1] [10, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 1
        exact leaf M [8, 3, 4, 11, 1] [10, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 2
        exact leaf M [8, 2, 3, 4, 11] [10, 5, 6] 1 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 3
        exact leaf M [8, 3, 4, 11] [10, 5, 6] 1 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 4
        exact leaf M [8, 5, 6] [10, 4, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 7
        exact leaf M [8, 3, 4, 11, 7, 1] [10, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 8
        exact leaf M [8, 3, 4, 11] [10, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 9
        exact leaf M [8, 5, 6] [10, 4, 11, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 10
        exact leaf M [8, 5, 6] [10, 4, 11] 1 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 7
      exact leaf M [8, 5, 0, 1] [10, 4, 11, 6, 7, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 8
      obtain ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ := pick (M.getD 11 []) 11 5 6 (h 11 (by norm_num)).2.2 (h 11 (by norm_num)).2.1
      rcases (show w2 = 0 ∨ w2 = 1 ∨ w2 = 2 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 11 > 0
        exact leaf M [8, 5, 6] [10, 4, 11, 0, 1, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 1
        exact leaf M [8, 5, 6] [10, 4, 11, 1, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 2
        exact leaf M [8, 5, 6] [10, 4, 11, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 3
        exact leaf M [8, 5, 6] [10, 4, 11, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 4
        exact leaf M [8, 5, 6] [10, 4, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 7
        exact leaf M [8, 5, 6] [10, 4, 11, 7, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 8
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 4 []) 4 5 11 (h 4 (by norm_num)).2.2 (h 4 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 3 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 4 > 0
          exact leaf M [8, 5, 6] [10, 4, 0, 1, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 4 > 1
          exact leaf M [8, 5, 6] [10, 4, 1, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 4 > 2
          exact leaf M [8, 5, 6] [10, 4, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 4 > 3
          exact leaf M [8, 5, 6] [10, 4, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 4 > 6
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 9 []) 9 3 4 (h 9 (by norm_num)).2.2 (h 9 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 9 > 0
            exact leaf M [8, 3, 4, 6] [10, 5, 0, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 1
            exact leaf M [8, 3, 4, 6] [10, 5, 0, 1, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 2
            exact leaf M [8, 3, 4, 6] [10, 5, 0, 1, 2, 9] 0 4 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 5
            exact leaf M [8, 3, 4, 6] [10, 5, 0, 1, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 6
            exact leaf M [8, 3, 4, 11] [10, 5, 6, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 7
            exact leaf M [8, 3, 4, 6] [10, 5, 0, 7, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 8
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 7 []) 7 1 2 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
            rcases (show w5 = 0 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7 > 0
              exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 3
              exact leaf M [8, 2, 9] [10, 5, 0, 7, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 4
              exact leaf M [8, 2, 9] [10, 4, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 5
              exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 6
              exact leaf M [8, 2, 9] [10, 4, 6, 0, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 8
              exact leaf M [8, 5, 0, 7] [10, 4, 6, 1, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 9
              exact leaf M [8, 5, 0, 7, 9] [10, 4, 6, 1, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 10
              exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 11
              exact leaf M [8, 2, 9] [10, 5, 0, 7, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 10
            exact leaf M [8, 3, 4, 6] [10, 5, 0, 1, 2, 9] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 11
            exact leaf M [8, 3, 4, 6] [10, 5, 0, 1, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 4 > 7
          exact leaf M [8, 5, 6] [10, 4, 7, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 4 > 8
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 9 []) 9 3 4 (h 9 (by norm_num)).2.2 (h 9 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 9 > 0
            exact leaf M [8, 3, 4] [10, 5, 0, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 1
            exact leaf M [8, 3, 4] [10, 5, 0, 1, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 2
            exact leaf M [8, 3, 4] [10, 5, 0, 1, 2, 9] 0 4 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 5
            exact leaf M [8, 3, 4] [10, 5, 0, 1, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 6
            exact leaf M [8, 3, 4] [10, 5, 6, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 7
            exact leaf M [8, 3, 4] [10, 5, 0, 7, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 8
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 7 []) 7 1 2 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
            rcases (show w5 = 0 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7 > 0
              exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 3
              exact leaf M [8, 2, 9] [10, 5, 0, 7, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 4
              exact leaf M [8, 2, 9] [10, 4, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 5
              exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 6
              exact leaf M [8, 2, 9] [10, 5, 0, 7, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 8
              exact leaf M [8, 5, 0, 7] [10, 4, 11, 6, 1, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 9
              exact leaf M [8, 5, 0, 7, 9] [10, 4, 11, 6, 1, 2, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 10
              exact leaf M [8, 2, 9] [10, 5, 0, 7] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 7 > 11
              exact leaf M [8, 2, 9] [10, 5, 0, 7, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 10
            exact leaf M [8, 3, 4] [10, 5, 0, 1, 2, 9] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 9 > 11
            exact leaf M [8, 3, 4] [10, 5, 0, 1, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 4 > 9
          exact leaf M [8, 5, 6] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 4 > 10
          exact leaf M [8, 5, 6] [10, 4] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 9
        exact leaf M [8, 5, 6] [10, 4, 11, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 11 > 10
        exact leaf M [8, 5, 6] [10, 4, 11] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 9
      exact leaf M [8, 5, 0, 1] [10, 4, 11, 6, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 10
      exact leaf M [8, 5, 0, 1] [10, 4, 11, 6] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 6 > 11
      exact leaf M [8, 5, 0, 1] [10, 4, 11, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
  · -- 8 > 6
    exact leaf M [8, 6, 1] [10, 5, 0, 7, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
  · -- 8 > 7
    obtain ⟨w1, hw1, hl1, hv1, ha1, hb1⟩ := pick (M.getD 0 []) 0 1 7 (h 0 (by norm_num)).2.2 (h 0 (by norm_num)).2.1
    rcases (show w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 ∨ w1 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 0 > 2
      exact leaf M [8, 7, 1] [10, 5, 0, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 0 > 3
      exact leaf M [8, 7, 1] [10, 5, 0, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 0 > 4
      exact leaf M [8, 7, 1] [10, 4, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 0 > 5
      exact leaf M [8, 7, 1] [10, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 0 > 6
      exact leaf M [8, 7, 1] [10, 5, 0, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 0 > 8
      obtain ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ := pick (M.getD 6 []) 6 0 1 (h 6 (by norm_num)).2.2 (h 6 (by norm_num)).2.1
      rcases (show w2 = 2 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 ∨ w2 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 6 > 2
        exact leaf M [8, 7, 1] [10, 5, 6, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 6 > 3
        exact leaf M [8, 7, 1] [10, 5, 6, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 6 > 4
        exact leaf M [8, 7, 1] [10, 4, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 6 > 5
        exact leaf M [8, 7, 1] [10, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 6 > 7
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 7 []) 7 1 2 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 7 > 0
          exact leaf M [8, 7, 0] [10, 5, 6, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 3
          exact leaf M [8, 2, 9, 4, 11, 6, 1] [10, 5, 0, 7, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 4
          exact leaf M [8, 7, 4, 11, 6] [10, 5, 0, 1, 2, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 5
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 6
          exact leaf M [8, 7, 6] [10, 5, 0, 1, 2, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 8
          exact leaf M [8, 7] [10, 5, 0, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 9
          exact leaf M [8, 7, 9, 4, 11, 6] [10, 5, 0, 1, 2, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 10
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 11
          exact leaf M [8, 7, 11, 6] [10, 5, 0, 1, 2, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 6 > 8
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 7 []) 7 1 2 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 7 > 0
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 3
          exact leaf M [8, 2, 9, 4, 11, 6] [10, 5, 0, 7, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 4
          exact leaf M [8, 7, 4, 11, 6] [10, 5, 0, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 5
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 6
          exact leaf M [8, 7, 6] [10, 5, 0, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 8
          exact leaf M [8, 7] [10, 5, 0, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 9
          exact leaf M [8, 7, 9, 4, 11, 6] [10, 5, 0, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 10
          exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 7] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 7 > 11
          exact leaf M [8, 7, 11, 6] [10, 5, 0, 1, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 6 > 9
        exact leaf M [8, 7, 1] [10, 4, 5, 6, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 6 > 10
        exact leaf M [8, 7, 1] [10, 5, 6] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 6 > 11
        exact leaf M [8, 7, 1] [10, 4, 11, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 0 > 9
      exact leaf M [8, 7, 1] [10, 4, 5, 0, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 0 > 10
      exact leaf M [8, 7, 1] [10, 5, 0] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 0 > 11
      exact leaf M [8, 7, 1] [10, 5, 0, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
  · -- 8 > 9
    exact leaf M [8, 9, 4, 11, 6, 1] [10, 5, 0, 7, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
  · -- 8 > 10
    obtain ⟨w1, hw1, hl1, hv1, ha1, hb1⟩ := pick (M.getD 9 []) 9 3 4 (h 9 (by norm_num)).2.2 (h 9 (by norm_num)).2.1
    rcases (show w1 = 0 ∨ w1 = 1 ∨ w1 = 2 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 10 ∨ w1 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 9 > 0
      exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 9 > 1
      obtain ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ := pick (M.getD 7 []) 7 1 2 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
      rcases (show w2 = 0 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 ∨ w2 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 7 > 0
        exact leaf M [8, 2, 9, 1] [10, 5, 0, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 3
        exact leaf M [8, 2, 9, 1] [10, 5, 0, 7, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 4
        exact leaf M [8, 2, 9, 1] [10, 4, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 5
        exact leaf M [8, 2, 9, 1] [10, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 6
        exact leaf M [8, 2, 9, 1] [10, 5, 0, 7, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 8
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 3 []) 3 4 10 (h 3 (by norm_num)).2.2 (h 3 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 3 > 0
          exact leaf M [8, 3, 0, 7] [10, 5, 6, 1, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 1
          exact leaf M [8, 3, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 2
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 1 > 0
            exact leaf M [8, 2, 3] [10, 5, 0, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 3
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 6 []) 6 0 1 (h 6 (by norm_num)).2.2 (h 6 (by norm_num)).2.1
            rcases (show w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 6 > 2
              exact leaf M [8, 2, 9, 4, 11, 6] [10, 5, 0, 1, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 3
              exact leaf M [8, 2, 9, 1] [10, 5, 6, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 4
              exact leaf M [8, 2, 3] [10, 4, 5, 6] 1 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 5
              exact leaf M [8, 2, 3] [10, 5, 6] 1 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 7
              exact leaf M [8, 2, 9, 4, 11, 6, 7] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 8
              exact leaf M [8, 2, 9, 4, 11, 6] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 9
              exact leaf M [8, 2, 3] [10, 4, 5, 6, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 10
              exact leaf M [8, 2, 3] [10, 5, 6] 1 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 11
              exact leaf M [8, 2, 3] [10, 4, 11, 6] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 4
            exact leaf M [8, 2, 3] [10, 4, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 5
            exact leaf M [8, 2, 3] [10, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 6
            exact leaf M [8, 2, 3] [10, 5, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 7
            exact leaf M [8, 2, 3] [10, 5, 0, 1, 7] 1 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 9
            exact leaf M [8, 2, 3] [10, 5, 0, 1, 9] 1 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 10
            exact leaf M [8, 2, 3] [10, 5, 0, 1] 1 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 11
            exact leaf M [8, 2, 3] [10, 4, 11, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 5
          exact leaf M [8, 3, 5, 0, 7] [10, 4, 11, 6, 1, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 6
          exact leaf M [8, 3, 6, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 7
          exact leaf M [8, 3, 7] [10, 5, 0, 1, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 8
          exact leaf M [8, 3] [10, 5, 0, 1, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 9
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 2 []) 2 3 9 (h 2 (by norm_num)).2.2 (h 2 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 2 > 0
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 1
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 1 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 4
            exact leaf M [8, 3, 9] [10, 4, 5, 0, 1, 2] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 5
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 6
            exact leaf M [8, 3, 9] [10, 5, 6, 1, 2] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 7
            exact leaf M [8, 3, 9] [10, 5, 0, 7, 2] 1 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 8
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
            rcases (show w5 = 0 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 1 > 0
              exact leaf M [8, 2] [10, 5, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 3
              exact leaf M [8, 2] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 4
              exact leaf M [8, 2] [10, 4, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 5
              exact leaf M [8, 2] [10, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 6
              exact leaf M [8, 2] [10, 5, 6, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 7
              exact leaf M [8, 2] [10, 5, 0, 1, 7] 0 3 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 9
              exact leaf M [8, 2] [10, 5, 0, 1, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 10
              exact leaf M [8, 2] [10, 5, 0, 1] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 11
              exact leaf M [8, 2] [10, 4, 11, 6, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 10
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 1 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 11
            exact leaf M [8, 3, 9] [10, 4, 11, 6, 1, 2] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 11
          exact leaf M [8, 3, 11, 6, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 9
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 2 []) 2 3 9 (h 2 (by norm_num)).2.2 (h 2 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 2 > 0
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 1
          exact leaf M [8, 2, 1] [10, 4, 5, 0, 7, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 4
          exact leaf M [8, 2, 4, 11, 6, 1] [10, 5, 0, 7, 9, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 5
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 6
          exact leaf M [8, 2, 6, 1] [10, 4, 5, 0, 7, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 7
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2] 0 3 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 8
          exact leaf M [8, 2] [10, 4, 5, 0, 7, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 10
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 11
          exact leaf M [8, 2, 11, 6, 1] [10, 4, 5, 0, 7, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 10
        exact leaf M [8, 2, 9, 1] [10, 5, 0, 7] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 11
        exact leaf M [8, 2, 9, 1] [10, 5, 0, 7, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 9 > 2
      exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2, 9] 0 4 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 9 > 5
      exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 9 > 6
      obtain ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ := pick (M.getD 7 []) 7 1 2 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
      rcases (show w2 = 0 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 ∨ w2 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 7 > 0
        exact leaf M [8, 2, 9, 6, 1] [10, 5, 0, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 3
        exact leaf M [8, 2, 9, 6, 1] [10, 5, 0, 7, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 4
        exact leaf M [8, 2, 9, 6, 1] [10, 4, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 5
        exact leaf M [8, 2, 9, 6, 1] [10, 5, 0, 7] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 6
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 11 []) 11 5 6 (h 11 (by norm_num)).2.2 (h 11 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 11 > 0
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 3 []) 3 4 10 (h 3 (by norm_num)).2.2 (h 3 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 3 > 0
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 5 []) 5 0 6 (h 5 (by norm_num)).2.2 (h 5 (by norm_num)).2.1
            rcases (show w5 = 1 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 5 > 1
              exact leaf M [8, 3, 0, 7, 6] [10, 4, 5, 1, 2, 9] 2 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 5 > 2
              exact leaf M [8, 3, 0, 1] [10, 4, 5, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 5 > 3
              exact leaf M [8, 2, 9, 6, 1] [10, 5, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 5 > 4
              exact leaf M [8, 3, 0, 1] [10, 4, 5] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 5 > 7
              exact leaf M [8, 3, 0, 1] [10, 4, 5, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 5 > 8
              obtain ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ := pick (M.getD 6 []) 6 0 1 (h 6 (by norm_num)).2.2 (h 6 (by norm_num)).2.1
              rcases (show w6 = 2 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 ∨ w6 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · -- 6 > 2
                exact leaf M [8, 3, 0, 1] [10, 5, 6, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 6 > 3
                exact leaf M [8, 2, 9, 4, 11, 0, 1] [10, 5, 6, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 6 > 4
                exact leaf M [8, 3, 0, 1] [10, 4, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 6 > 5
                exact leaf M [8, 3, 0, 1] [10, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 6 > 7
                exact leaf M [8, 3, 0, 1] [10, 5, 6, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 6 > 8
                obtain ⟨w7, hw7, hl7, hv7, ha7, hb7⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
                rcases (show w7 = 0 ∨ w7 = 3 ∨ w7 = 4 ∨ w7 = 5 ∨ w7 = 6 ∨ w7 = 7 ∨ w7 = 9 ∨ w7 = 10 ∨ w7 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · -- 1 > 0
                  exact leaf M [8, 2, 9, 6] [10, 5, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                · -- 1 > 3
                  exact leaf M [8, 2, 9, 6] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                · -- 1 > 4
                  exact leaf M [8, 2, 9, 6] [10, 4, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                · -- 1 > 5
                  exact leaf M [8, 2, 9, 6] [10, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                · -- 1 > 6
                  exact leaf M [8, 2, 3, 0, 7] [10, 5, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                · -- 1 > 7
                  exact leaf M [8, 2, 9, 6] [10, 5, 0, 1, 7] 0 3 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                · -- 1 > 9
                  exact leaf M [8, 2, 3, 0, 7] [10, 5, 6, 1, 9] 1 2 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                · -- 1 > 10
                  exact leaf M [8, 2, 9, 6] [10, 5, 0, 1] 0 0 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                · -- 1 > 11
                  exact leaf M [8, 2, 9, 6] [10, 4, 11, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 6 > 9
                exact leaf M [8, 3, 0, 1] [10, 5, 6, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 6 > 10
                exact leaf M [8, 3, 0, 1] [10, 5, 6] 0 0 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              · -- 6 > 11
                exact leaf M [8, 3, 0, 1] [10, 4, 11, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                  (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 5 > 9
              exact leaf M [8, 3, 0, 1] [10, 4, 5, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 5 > 10
              exact leaf M [8, 3, 0, 1] [10, 5] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 5 > 11
              exact leaf M [8, 3, 0, 1] [10, 5, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 1
            exact leaf M [8, 3, 1] [10, 5, 0, 7, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 2
            exact leaf M [8, 2, 3] [10, 5, 0, 7, 6] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 5
            exact leaf M [8, 3, 5, 6, 1] [10, 4, 11, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 6
            exact leaf M [8, 3, 6, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 7
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 0 []) 0 1 7 (h 0 (by norm_num)).2.2 (h 0 (by norm_num)).2.1
            rcases (show w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 0 > 2
              exact leaf M [8, 3, 7, 1] [10, 4, 5, 0, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 3
              exact leaf M [8, 2, 9, 6, 1] [10, 5, 0, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 4
              exact leaf M [8, 3, 7, 1] [10, 4, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 5
              exact leaf M [8, 3, 7, 1] [10, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 6
              exact leaf M [8, 3, 7, 1] [10, 5, 0, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 8
              exact leaf M [8, 3, 4, 11, 0] [10, 5, 6, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 9
              exact leaf M [8, 3, 7, 1] [10, 4, 5, 0, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 10
              exact leaf M [8, 3, 7, 1] [10, 5, 0] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 11
              exact leaf M [8, 3, 7, 1] [10, 4, 11, 0] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 8
            exact leaf M [8, 3] [10, 5, 0, 7, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 9
            exact leaf M [8, 3, 9] [10, 5, 0, 7, 6] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 11
            exact leaf M [8, 3, 11, 6, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 11 > 1
          exact leaf M [8, 3, 4, 11, 1] [10, 5, 0, 7, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 11 > 2
          exact leaf M [8, 2, 3, 4, 11] [10, 5, 0, 7, 6] 1 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 11 > 3
          exact leaf M [8, 2, 9, 6, 1] [10, 4, 11, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 11 > 4
          exact leaf M [8, 2, 9, 6, 1] [10, 4, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 11 > 7
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 0 []) 0 1 7 (h 0 (by norm_num)).2.2 (h 0 (by norm_num)).2.1
          rcases (show w4 = 2 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 0 > 2
            exact leaf M [8, 3, 4, 11, 7, 1] [10, 5, 0, 2, 9, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 0 > 3
            exact leaf M [8, 2, 9, 6, 1] [10, 5, 0, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 0 > 4
            exact leaf M [8, 2, 9, 6, 1] [10, 4, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 0 > 5
            exact leaf M [8, 2, 9, 6, 1] [10, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 0 > 6
            exact leaf M [8, 3, 4, 11, 7, 1] [10, 5, 0, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 0 > 8
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
            rcases (show w5 = 0 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 1 > 0
              exact leaf M [8, 2, 3, 4, 11, 7] [10, 5, 0, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 3
              exact leaf M [8, 2, 9, 6, 0] [10, 4, 11, 7, 1, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 4
              exact leaf M [8, 2, 9, 6, 0] [10, 4, 11, 7, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 5
              exact leaf M [8, 2, 3, 4, 11, 7] [10, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 6
              exact leaf M [8, 2, 3, 4, 11, 7] [10, 5, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 7
              exact leaf M [8, 2, 9, 6, 0] [10, 4, 11, 7, 1] 0 3 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 9
              exact leaf M [8, 2, 3, 4, 11, 7] [10, 5, 6, 1, 9] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 10
              exact leaf M [8, 2, 9, 6, 0] [10, 4, 11, 7, 1] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 11
              exact leaf M [8, 2, 9, 6, 0] [10, 4, 11, 7, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 0 > 9
            exact leaf M [8, 3, 4, 11, 7, 1] [10, 5, 0, 9, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 0 > 10
            exact leaf M [8, 2, 9, 6, 1] [10, 5, 0] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 0 > 11
            exact leaf M [8, 2, 9, 6, 1] [10, 5, 0, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 11 > 8
          exact leaf M [8, 3, 4, 11] [10, 5, 0, 7, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 11 > 9
          exact leaf M [8, 3, 4, 11, 9] [10, 5, 0, 7, 6] 1 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 11 > 10
          exact leaf M [8, 2, 9, 6, 1] [10, 4, 11] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 8
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 3 []) 3 4 10 (h 3 (by norm_num)).2.2 (h 3 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 3 > 0
          exact leaf M [8, 3, 0, 7] [10, 5, 6, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 1
          exact leaf M [8, 3, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 2
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 1 > 0
            exact leaf M [8, 2, 3] [10, 5, 0, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 3
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 11 []) 11 5 6 (h 11 (by norm_num)).2.2 (h 11 (by norm_num)).2.1
            rcases (show w5 = 0 ∨ w5 = 1 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 11 > 0
              exact leaf M [8, 2, 9, 4, 11, 0, 7] [10, 5, 6, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 1
              exact leaf M [8, 2, 9, 6, 0, 7] [10, 4, 11, 1, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 2
              exact leaf M [8, 2, 9, 4, 11] [10, 5, 0, 1, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 3
              exact leaf M [8, 2, 9, 6, 1] [10, 4, 11, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 4
              exact leaf M [8, 2, 3] [10, 4, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 7
              exact leaf M [8, 2, 9, 4, 11, 7] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 8
              exact leaf M [8, 2, 9, 4, 11] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 9
              exact leaf M [8, 2, 3] [10, 4, 11, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 11 > 10
              exact leaf M [8, 2, 3] [10, 4, 11] 1 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 4
            exact leaf M [8, 2, 3] [10, 4, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 5
            exact leaf M [8, 2, 3] [10, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 6
            exact leaf M [8, 2, 3] [10, 5, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 7
            exact leaf M [8, 2, 3] [10, 5, 0, 1, 7] 1 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 9
            exact leaf M [8, 2, 3] [10, 5, 6, 1, 9] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 10
            exact leaf M [8, 2, 3] [10, 5, 0, 1] 1 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 11
            exact leaf M [8, 2, 3] [10, 4, 11, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 5
          exact leaf M [8, 3, 5, 0, 7] [10, 4, 11, 6, 1, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 6
          exact leaf M [8, 3, 6, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 7
          exact leaf M [8, 3, 7] [10, 5, 6, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 8
          exact leaf M [8, 3] [10, 5, 6, 1, 2, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 9
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 2 []) 2 3 9 (h 2 (by norm_num)).2.2 (h 2 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 2 > 0
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 1
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 1 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 4
            exact leaf M [8, 3, 9] [10, 4, 5, 0, 1, 2] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 5
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 6
            exact leaf M [8, 3, 9] [10, 5, 6, 1, 2] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 7
            exact leaf M [8, 3, 9] [10, 5, 0, 7, 2] 1 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 8
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
            rcases (show w5 = 0 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 1 > 0
              exact leaf M [8, 2] [10, 5, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 3
              exact leaf M [8, 2] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 4
              exact leaf M [8, 2] [10, 4, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 5
              exact leaf M [8, 2] [10, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 6
              exact leaf M [8, 2] [10, 5, 6, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 7
              exact leaf M [8, 2] [10, 5, 0, 1, 7] 0 3 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 9
              exact leaf M [8, 2] [10, 5, 6, 1, 9] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 10
              exact leaf M [8, 2] [10, 5, 0, 1] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 1 > 11
              exact leaf M [8, 2] [10, 4, 11, 6, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 10
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 1 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 11
            exact leaf M [8, 3, 9] [10, 4, 11, 6, 1, 2] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 11
          exact leaf M [8, 3, 11, 6, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 9
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 2 []) 2 3 9 (h 2 (by norm_num)).2.2 (h 2 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 2 > 0
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 1
          exact leaf M [8, 2, 1] [10, 4, 5, 0, 7, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 4
          exact leaf M [8, 2, 4, 11, 6, 1] [10, 5, 0, 7, 9, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 5
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 6
          exact leaf M [8, 2, 6, 1] [10, 4, 5, 0, 7, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 7
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2] 0 3 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 8
          exact leaf M [8, 2] [10, 4, 5, 0, 7, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 10
          exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 11
          exact leaf M [8, 2, 11, 6, 1] [10, 4, 5, 0, 7, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 10
        exact leaf M [8, 2, 9, 6, 1] [10, 5, 0, 7] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 7 > 11
        exact leaf M [8, 2, 9, 6, 1] [10, 5, 0, 7, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 9 > 7
      exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2, 9] 0 3 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 9 > 8
      obtain ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
      rcases (show w2 = 0 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 9 ∨ w2 = 10 ∨ w2 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 1 > 0
        exact leaf M [8, 2, 9] [10, 5, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 1 > 3
        exact leaf M [8, 2, 9] [10, 5, 0, 1, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 1 > 4
        exact leaf M [8, 2, 9] [10, 4, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 1 > 5
        exact leaf M [8, 2, 9] [10, 5, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 1 > 6
        exact leaf M [8, 2, 9] [10, 5, 6, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 1 > 7
        exact leaf M [8, 2, 9] [10, 5, 0, 1, 7] 0 3 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 1 > 9
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 3 []) 3 4 10 (h 3 (by norm_num)).2.2 (h 3 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 3 > 0
          exact leaf M [8, 2, 3, 0, 7] [10, 4, 5, 6, 1, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 1
          exact leaf M [8, 3, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 2
          exact leaf M [8, 2, 3] [10, 4, 5, 0, 1, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 5
          exact leaf M [8, 2, 3, 5, 0, 7] [10, 4, 11, 6, 1, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 6
          exact leaf M [8, 3, 6, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 7
          exact leaf M [8, 2, 3, 7] [10, 4, 5, 0, 1, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 8
          exact leaf M [8, 3] [10, 4, 5, 0, 1, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 9
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 2 []) 2 3 9 (h 2 (by norm_num)).2.2 (h 2 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 2 > 0
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 1
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 0 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 4
            exact leaf M [8, 3, 9] [10, 4, 5, 0, 1, 2] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 5
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 6
            exact leaf M [8, 3, 9] [10, 5, 6, 1, 2] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 7
            exact leaf M [8, 3, 9] [10, 5, 0, 7, 2] 0 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 8
            exact leaf M [8, 2] [10, 4, 5, 0, 1, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 10
            exact leaf M [8, 3, 9] [10, 5, 0, 1, 2] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 2 > 11
            exact leaf M [8, 3, 9] [10, 4, 11, 6, 1, 2] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 3 > 11
          exact leaf M [8, 3, 11, 6, 1] [10, 4, 5, 0, 7, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 1 > 10
        exact leaf M [8, 2, 9] [10, 5, 0, 1] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 1 > 11
        exact leaf M [8, 2, 9] [10, 4, 11, 6, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 9 > 10
      exact leaf M [8, 3, 4, 11, 6, 1] [10, 5, 0, 7, 2, 9] 0 0 (by decide) (by decide) rfl rfl (by decide)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
    · -- 9 > 11
      obtain ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ := pick (M.getD 4 []) 4 5 11 (h 4 (by norm_num)).2.2 (h 4 (by norm_num)).2.1
      rcases (show w2 = 0 ∨ w2 = 1 ∨ w2 = 2 ∨ w2 = 3 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4 > 0
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 5 []) 5 0 6 (h 5 (by norm_num)).2.2 (h 5 (by norm_num)).2.1
        rcases (show w3 = 1 ∨ w3 = 2 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5 > 1
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 1 > 0
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 6 []) 6 0 1 (h 6 (by norm_num)).2.2 (h 6 (by norm_num)).2.1
            rcases (show w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 6 > 2
              exact leaf M [8, 2, 9, 11, 6] [10, 4, 0, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 3
              exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 4
              exact leaf M [8, 3, 4, 11, 6] [10, 5, 0, 1] 2 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 5
              exact leaf M [8, 3, 4, 0, 1] [10, 5, 6] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 7
              exact leaf M [8, 2, 9, 11, 6, 7] [10, 4, 0, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 8
              exact leaf M [8, 2, 9, 11, 6] [10, 4, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 9
              exact leaf M [8, 2, 9, 11, 6] [10, 4, 0, 1] 2 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 10
              exact leaf M [8, 3, 4, 0, 1] [10, 5, 6] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 6 > 11
              exact leaf M [8, 3, 4, 0, 1] [10, 5, 6, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 3
            exact leaf M [8, 2, 9, 4, 0, 7] [10, 5, 1, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 4
            exact leaf M [8, 2, 9, 11, 6, 0, 7] [10, 4, 5, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 5
            exact leaf M [8, 2, 3, 4, 0, 7] [10, 5, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 6
            exact leaf M [8, 2, 3, 4, 0, 7] [10, 5, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 7
            obtain ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ := pick (M.getD 0 []) 0 1 7 (h 0 (by norm_num)).2.2 (h 0 (by norm_num)).2.1
            rcases (show w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 0 > 2
              exact leaf M [8, 2, 3, 4, 0] [10, 5, 1, 7] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 3
              exact leaf M [8, 3, 4, 0] [10, 5, 1, 7] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 4
              exact leaf M [8, 3, 4, 0] [10, 5, 1, 7] 2 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 5
              exact leaf M [8, 2, 9, 11, 6, 1] [10, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 6
              exact leaf M [8, 3, 4, 0, 6] [10, 5, 1, 7] 3 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 8
              exact leaf M [8, 3, 4, 0] [10, 5, 1, 7] 0 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 9
              exact leaf M [8, 3, 4, 0, 9] [10, 5, 1, 7] 1 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 10
              exact leaf M [8, 2, 9, 11, 5, 1] [10, 4, 0] 0 0 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            · -- 0 > 11
              exact leaf M [8, 2, 9, 11, 6, 0] [10, 5, 1, 7] 3 2 (by decide) (by decide) rfl rfl (by decide)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
                (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 9
            exact leaf M [8, 2, 3, 4, 0, 7] [10, 5, 1, 9, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 10
            exact leaf M [8, 2, 3, 4, 0, 7] [10, 5, 1] 1 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 11
            exact leaf M [8, 2, 3, 4, 0, 7] [10, 5, 1, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 5 > 2
          exact leaf M [8, 3, 4, 0, 1] [10, 5, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 5 > 3
          exact leaf M [8, 2, 9, 4, 0, 1] [10, 5, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 5 > 4
          exact leaf M [8, 2, 9, 11, 6, 1] [10, 4, 5] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 5 > 7
          exact leaf M [8, 3, 4, 0, 1] [10, 5, 7, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 5 > 8
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 1 > 0
            exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 3
            exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 4
            exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 5
            exact leaf M [8, 2, 3, 4, 0, 7] [10, 5, 6, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 6
            exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 7
            exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1, 7] 0 3 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 9
            exact leaf M [8, 2, 3, 4, 0, 7] [10, 5, 6, 1, 9, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 10
            exact leaf M [8, 2, 9, 11, 5] [10, 4, 0, 1] 0 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 11
            exact leaf M [8, 2, 3, 4, 0, 7] [10, 5, 6, 1, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 5 > 9
          exact leaf M [8, 3, 4, 0, 1] [10, 5, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 5 > 10
          exact leaf M [8, 3, 4, 0, 1] [10, 5] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 5 > 11
          exact leaf M [8, 3, 4, 0, 1] [10, 5, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 4 > 1
        exact leaf M [8, 3, 4, 1] [10, 5, 0, 7, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 4 > 2
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 1 > 0
          exact leaf M [8, 2, 3, 4] [10, 5, 0, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 1 > 3
          exact leaf M [8, 2, 9, 4] [10, 5, 0, 1, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 1 > 4
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 3 []) 3 4 10 (h 3 (by norm_num)).2.2 (h 3 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 3 > 0
            exact leaf M [8, 3, 0, 1] [10, 4, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 1
            exact leaf M [8, 3, 1] [10, 4, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 2
            exact leaf M [8, 2, 3] [10, 4, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 5
            exact leaf M [8, 3, 5, 0, 1] [10, 4, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 6
            exact leaf M [8, 3, 6, 1] [10, 4, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 7
            exact leaf M [8, 3, 7, 1] [10, 4, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 8
            exact leaf M [8, 3] [10, 4, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 9
            exact leaf M [8, 3, 9] [10, 4, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 11
            exact leaf M [8, 3, 11, 6, 1] [10, 4, 2, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 1 > 5
          exact leaf M [8, 2, 3, 4] [10, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 1 > 6
          exact leaf M [8, 2, 3, 4] [10, 5, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 1 > 7
          exact leaf M [8, 2, 3, 4] [10, 5, 0, 1, 7] 1 3 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 1 > 9
          exact leaf M [8, 2, 3, 4] [10, 5, 0, 1, 9, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 1 > 10
          exact leaf M [8, 2, 3, 4] [10, 5, 0, 1] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 1 > 11
          exact leaf M [8, 2, 3, 4] [10, 5, 0, 1, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 4 > 3
        exact leaf M [8, 2, 9, 11, 6, 1] [10, 4, 3] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 4 > 6
        exact leaf M [8, 3, 4, 6, 1] [10, 5, 0, 7, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 4 > 7
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 0 []) 0 1 7 (h 0 (by norm_num)).2.2 (h 0 (by norm_num)).2.1
        rcases (show w3 = 2 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 0 > 2
          exact leaf M [8, 3, 4, 7, 1] [10, 5, 0, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 0 > 3
          exact leaf M [8, 2, 9, 4, 7] [10, 5, 0, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 0 > 4
          exact leaf M [8, 2, 9, 11, 6, 1] [10, 4, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 0 > 5
          exact leaf M [8, 3, 4, 7, 1] [10, 5, 0] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 0 > 6
          exact leaf M [8, 3, 4, 7, 1] [10, 5, 0, 6] 0 2 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 0 > 8
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 1 []) 1 2 8 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 1 > 0
            exact leaf M [8, 2, 3, 4, 7] [10, 5, 0, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 3
            exact leaf M [8, 2, 9, 4, 7] [10, 5, 0, 1, 3] 1 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 4
            exact leaf M [8, 2, 9, 11, 5, 0] [10, 4, 7, 1] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 5
            exact leaf M [8, 2, 3, 4, 7] [10, 5, 0, 1] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 6
            exact leaf M [8, 2, 3, 4, 7] [10, 5, 6, 1] 1 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 7
            exact leaf M [8, 2, 9, 11, 5, 0] [10, 4, 7, 1] 0 2 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 9
            exact leaf M [8, 2, 3, 4, 7] [10, 5, 0, 1, 9, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 10
            exact leaf M [8, 2, 3, 4, 7] [10, 5, 0, 1] 1 0 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 1 > 11
            exact leaf M [8, 2, 3, 4, 7] [10, 5, 0, 1, 11] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 0 > 9
          exact leaf M [8, 3, 4, 7, 1] [10, 5, 0, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 0 > 10
          exact leaf M [8, 3, 4, 7, 1] [10, 5, 0] 0 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 0 > 11
          exact leaf M [8, 3, 4, 7, 1] [10, 5, 0, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 4 > 8
        exact leaf M [8, 3, 4] [10, 5, 0, 1, 2, 9, 11] 0 1 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 4 > 9
        obtain ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ := pick (M.getD 2 []) 2 3 9 (h 2 (by norm_num)).2.2 (h 2 (by norm_num)).2.1
        rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 10 ∨ w3 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 2 > 0
          exact leaf M [8, 2, 0, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 1
          exact leaf M [8, 2, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 4
          obtain ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ := pick (M.getD 3 []) 3 4 10 (h 3 (by norm_num)).2.2 (h 3 (by norm_num)).2.1
          rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 3 > 0
            exact leaf M [8, 3, 0, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 1
            exact leaf M [8, 3, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 2
            exact leaf M [8, 2, 3] [10, 4, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 5
            exact leaf M [8, 3, 5, 0, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 6
            exact leaf M [8, 3, 6, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 7
            exact leaf M [8, 3, 7, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 8
            exact leaf M [8, 3] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 9
            exact leaf M [8, 3, 9] [10, 4, 5, 0, 1, 2] 1 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          · -- 3 > 11
            exact leaf M [8, 3, 11, 6, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
              (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 5
          exact leaf M [8, 2, 5, 0, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 6
          exact leaf M [8, 2, 6, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 7
          exact leaf M [8, 2, 7] [10, 4, 9] 1 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 8
          exact leaf M [8, 2] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 10
          exact leaf M [8, 3, 4, 9] [10, 5, 0, 1, 2] 1 0 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
        · -- 2 > 11
          exact leaf M [8, 2, 11, 6, 1] [10, 4, 9] 0 1 (by decide) (by decide) rfl rfl (by decide)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
            (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      · -- 4 > 10
        exact leaf M [8, 2, 9, 11, 6, 1] [10, 4] 0 0 (by decide) (by decide) rfl rfl (by decide)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
          (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
  · -- 8 > 11
    exact leaf M [8, 11, 6, 1] [10, 5, 0, 7, 2, 3] 0 0 (by decide) (by decide) rfl rfl (by decide)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
      (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp <;> assumption)
