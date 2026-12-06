import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28789

theorem walk (M : List (List ℕ)) (S : List ℕ) (s : ℕ) (hs : s ∈ S)
    (hS : ∀ v, v ∈ S → ∃ w, w ∈ M.getD v [] ∧ w ∈ S) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ ∀ i, p (i + 1) ∈ M.getD (p i) [] ∧ p i ∈ S := by
  choose! f hf using hS
  have key : ∀ i, f^[i] s ∈ S := by
    intro i
    induction i with
    | zero => exact hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hf _ ih).2
  refine ⟨fun i => f^[i] s, rfl, ?_⟩
  intro i
  refine ⟨?_, key i⟩
  show f^[i + 1] s ∈ M.getD (f^[i] s) []
  rw [Function.iterate_succ_apply']
  exact (hf _ (key i)).1

theorem extra (l : List ℕ) (a b : ℕ) (h : 3 ≤ l.toFinset.card) :
    ∃ w, w ∈ l ∧ w ≠ a ∧ w ≠ b := by
  by_contra hc
  push_neg at hc
  have hsub : l.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (hc x hx hxa)
  have h2 := Finset.card_le_card hsub
  have h3 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

end PEqualNP.Outside.L_lib_28789

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28789 : (
  let N : List (List ℕ) := [[1, 5], [2, 7], [3, 9], [0, 4], [0, 11], [1, 6], [1, 2], [2, 8], [2, 3], [3, 10], [3, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 12 →
    (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have b0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 1 (by decide)
  have b0_5 : 5 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 5 (by decide)
  have b1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by decide)
  have b1_7 : 7 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 7 (by decide)
  have b2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by decide)
  have b2_9 : 9 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 9 (by decide)
  have b3_0 : 0 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 0 (by decide)
  have b3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by decide)
  have b4_0 : 0 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 0 (by decide)
  have b4_11 : 11 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 11 (by decide)
  have b5_1 : 1 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 1 (by decide)
  have b5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by decide)
  have b6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by decide)
  have b6_2 : 2 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 2 (by decide)
  have b7_2 : 2 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 2 (by decide)
  have b7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by decide)
  have b8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 2 (by decide)
  have b8_3 : 3 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 3 (by decide)
  have b9_3 : 3 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 3 (by decide)
  have b9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by decide)
  have b10_3 : 3 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 3 (by decide)
  have b10_4 : 4 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 4 (by decide)
  have b11_0 : 0 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 0 (by decide)
  have b11_1 : 1 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 1 (by decide)
  have x0 := PEqualNP.Outside.L_lib_28789.extra (M.getD 0 []) 1 5 (hM 0 (by norm_num)).2.2
  have r0 := (hM 0 (by norm_num)).2.1
  have x1 := PEqualNP.Outside.L_lib_28789.extra (M.getD 1 []) 2 7 (hM 1 (by norm_num)).2.2
  have r1 := (hM 1 (by norm_num)).2.1
  have x2 := PEqualNP.Outside.L_lib_28789.extra (M.getD 2 []) 3 9 (hM 2 (by norm_num)).2.2
  have r2 := (hM 2 (by norm_num)).2.1
  have x3 := PEqualNP.Outside.L_lib_28789.extra (M.getD 3 []) 0 4 (hM 3 (by norm_num)).2.2
  have r3 := (hM 3 (by norm_num)).2.1
  have x4 := PEqualNP.Outside.L_lib_28789.extra (M.getD 4 []) 0 11 (hM 4 (by norm_num)).2.2
  have r4 := (hM 4 (by norm_num)).2.1
  have x5 := PEqualNP.Outside.L_lib_28789.extra (M.getD 5 []) 1 6 (hM 5 (by norm_num)).2.2
  have r5 := (hM 5 (by norm_num)).2.1
  have x6 := PEqualNP.Outside.L_lib_28789.extra (M.getD 6 []) 1 2 (hM 6 (by norm_num)).2.2
  have r6 := (hM 6 (by norm_num)).2.1
  have x7 := PEqualNP.Outside.L_lib_28789.extra (M.getD 7 []) 2 8 (hM 7 (by norm_num)).2.2
  have r7 := (hM 7 (by norm_num)).2.1
  have x8 := PEqualNP.Outside.L_lib_28789.extra (M.getD 8 []) 2 3 (hM 8 (by norm_num)).2.2
  have r8 := (hM 8 (by norm_num)).2.1
  have x9 := PEqualNP.Outside.L_lib_28789.extra (M.getD 9 []) 3 10 (hM 9 (by norm_num)).2.2
  have r9 := (hM 9 (by norm_num)).2.1
  have x10 := PEqualNP.Outside.L_lib_28789.extra (M.getD 10 []) 3 4 (hM 10 (by norm_num)).2.2
  have r10 := (hM 10 (by norm_num)).2.1
  have x11 := PEqualNP.Outside.L_lib_28789.extra (M.getD 11 []) 0 1 (hM 11 (by norm_num)).2.2
  have r11 := (hM 11 (by norm_num)).2.1
  have fin : ∀ X Y : List ℕ, 3 ∈ X → 7 ∈ Y →
      (∀ v, v ∈ X → ∃ w, w ∈ M.getD v [] ∧ w ∈ X) → (∀ v, v ∈ Y → ∃ w, w ∈ M.getD v [] ∧ w ∈ Y) →
      (∀ z ∈ X, z ∉ Y) → ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
    intro X Y hsX htY hX hY hd
    obtain ⟨p, hp0, hp⟩ := PEqualNP.Outside.L_lib_28789.walk M X 3 hsX hX
    obtain ⟨q, hq0, hq⟩ := PEqualNP.Outside.L_lib_28789.walk M Y 7 htY hY
    exact ⟨p, q, hp0, hq0, fun i => ⟨(hp i).1, (hq i).1⟩, fun i j h => hd (p i) (hp i).2 (h ▸ (hq j).2)⟩
  clear hM hlen
  obtain ⟨w, m8, ha8, hb8⟩ := x8
  obtain ⟨hl8, hn8⟩ := r8 w m8
  interval_cases w
  · skip
    obtain ⟨w, m3, ha3, hb3⟩ := x3
    obtain ⟨hl3, hn3⟩ := r3 w m3
    interval_cases w
    · exact absurd rfl ha3
    · skip
      obtain ⟨w, m6, ha6, hb6⟩ := x6
      obtain ⟨hl6, hn6⟩ := r6 w m6
      interval_cases w
      · skip
        exact fin [3, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, m6, by decide⟩)
          (by decide)
      · exact absurd rfl ha6
      · exact absurd rfl hb6
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨3, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 1, 2] [7, 8, 0, 5, 6, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨4, m6, by decide⟩
            · exact ⟨0, b4_0, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨5, m6, by decide⟩)
          (by decide)
      · exact absurd rfl hn6
      · skip
        exact fin [3, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨7, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨8, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 1, 2] [7, 8, 0, 5, 6, 9, 10, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨9, m6, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨0, b4_0, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 1, 2] [7, 8, 0, 5, 6, 10, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨10, m6, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨0, b4_0, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 1, 2] [7, 8, 0, 5, 6, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨11, m6, by decide⟩
            · exact ⟨0, b11_0, by decide⟩)
          (by decide)
    · skip
      exact fin [3, 2] [7, 8, 0, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨2, m3, by decide⟩
          · exact ⟨3, b2_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨0, m8, by decide⟩
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · exact absurd rfl hn3
    · exact absurd rfl hb3
    · skip
      exact fin [3, 5, 6, 2] [7, 8, 0, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨5, m3, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨2, b6_2, by decide⟩
          · exact ⟨3, b2_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨0, m8, by decide⟩
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 6, 2] [7, 8, 0, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨6, m3, by decide⟩
          · exact ⟨2, b6_2, by decide⟩
          · exact ⟨3, b2_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨0, m8, by decide⟩
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      obtain ⟨w, m11, ha11, hb11⟩ := x11
      obtain ⟨hl11, hn11⟩ := r11 w m11
      interval_cases w
      · exact absurd rfl ha11
      · exact absurd rfl hb11
      · skip
        exact fin [3, 4, 11, 2] [7, 8, 0, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨2, m11, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 11] [7, 8, 0, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨3, m11, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 11] [7, 8, 0, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨4, m11, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 11, 5, 6, 2] [7, 8, 0, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨5, m11, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨2, b6_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 11, 6, 2] [7, 8, 0, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨6, m11, by decide⟩
            · exact ⟨2, b6_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        obtain ⟨w, m1, ha1, hb1⟩ := x1
        obtain ⟨hl1, hn1⟩ := r1 w m1
        interval_cases w
        · skip
          exact fin [3, 0, 1] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨0, m1, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨7, m11, by decide⟩)
            (by decide)
        · exact absurd rfl hn1
        · exact absurd rfl ha1
        · skip
          exact fin [3, 0, 1] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨3, m1, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨7, m11, by decide⟩)
            (by decide)
        · skip
          obtain ⟨w, m10, ha10, hb10⟩ := x10
          obtain ⟨hl10, hn10⟩ := r10 w m10
          interval_cases w
          · skip
            exact fin [3, 4, 11, 1] [7, 2, 9, 10, 0, 5, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨1, b11_1, by decide⟩
                · exact ⟨4, m1, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨0, m10, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨0, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨1, m10, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨1, m10, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 4] [7, 2, 9, 10, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨4, m6, by decide⟩
                  · exact ⟨0, b4_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨1, m10, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨1, m10, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [3, 4, 11, 1] [7, 8, 0, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨4, m1, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 4, 11, 1] [7, 8, 0, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨4, m1, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m2, ha2, hb2⟩ := x2
              obtain ⟨hl2, hn2⟩ := r2 w m2
              interval_cases w
              · skip
                exact fin [3, 4, 11, 1] [7, 2, 0, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨0, m2, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨1, m2, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hn2
              · exact absurd rfl ha2
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 4, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨4, m2, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨5, m2, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨6, m2, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨7, m2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨8, m2, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hb2
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 10, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨10, m2, by decide⟩
                    · exact ⟨1, m10, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨11, m2, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
            · skip
              obtain ⟨w, m9, ha9, hb9⟩ := x9
              obtain ⟨hl9, hn9⟩ := r9 w m9
              interval_cases w
              · skip
                exact fin [3, 4, 11, 1] [7, 2, 9, 0, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨0, m9, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 10] [7, 2, 9, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨1, m9, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨2, m9, by decide⟩)
                  (by decide)
              · exact absurd rfl ha9
              · skip
                exact fin [3, 0, 5, 6, 10] [7, 2, 9, 4, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 9, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨5, m9, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 9, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨6, m9, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨7, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 9, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨8, m9, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hn9
              · exact absurd rfl hb9
              · skip
                exact fin [3, 0, 1, 4] [7, 2, 9, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨11, m9, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
            · skip
              exact fin [3, 0, 5, 6, 11] [7, 2, 9, 10, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨11, m6, by decide⟩
                  · exact ⟨0, b11_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨1, m10, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
          · skip
            exact fin [3, 0, 1, 4] [7, 2, 9, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨4, m1, by decide⟩
                · exact ⟨0, b4_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨2, m10, by decide⟩)
              (by decide)
          · exact absurd rfl ha10
          · exact absurd rfl hb10
          · skip
            exact fin [3, 0, 1, 4] [7, 2, 9, 10, 5, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨4, m1, by decide⟩
                · exact ⟨0, b4_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨5, m10, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 4] [7, 2, 9, 10, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨4, m1, by decide⟩
                · exact ⟨0, b4_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨6, m10, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 4] [7, 2, 9, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨4, m1, by decide⟩
                · exact ⟨0, b4_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨7, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 4] [7, 2, 9, 10, 8] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨4, m1, by decide⟩
                · exact ⟨0, b4_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨8, m10, by decide⟩
                · exact ⟨2, b8_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 4] [7, 2, 9, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨4, m1, by decide⟩
                · exact ⟨0, b4_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨9, m10, by decide⟩)
              (by decide)
          · exact absurd rfl hn10
          · skip
            exact fin [3, 0, 1, 4] [7, 2, 9, 10, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨4, m1, by decide⟩
                · exact ⟨0, b4_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨11, m10, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
        · skip
          exact fin [3, 0, 1, 5] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨5, m1, by decide⟩
              · exact ⟨1, b5_1, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨7, m11, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 0, 1, 6] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨6, m1, by decide⟩
              · exact ⟨1, b6_1, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨7, m11, by decide⟩)
            (by decide)
        · exact absurd rfl hb1
        · skip
          exact fin [3, 0, 1, 8] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨8, m1, by decide⟩
              · exact ⟨3, b8_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨7, m11, by decide⟩)
            (by decide)
        · skip
          obtain ⟨w, m2, ha2, hb2⟩ := x2
          obtain ⟨hl2, hn2⟩ := r2 w m2
          interval_cases w
          · skip
            exact fin [3, 4, 11, 1, 9] [7, 2, 0, 5, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨1, b11_1, by decide⟩
                · exact ⟨9, m1, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨0, m2, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨0, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨1, m2, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨1, m2, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 4] [7, 2, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨4, m6, by decide⟩
                  · exact ⟨0, b4_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨1, m2, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨1, m2, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [3, 4, 11, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩
                  · exact ⟨3, b2_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 8] [7, 2, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩
                  · exact ⟨3, b8_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨1, m2, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 9] [7, 2, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨9, m6, by decide⟩
                  · exact ⟨3, b9_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨1, m2, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 10] [7, 2, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨10, m6, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨1, m2, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 11] [7, 2, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨11, m6, by decide⟩
                  · exact ⟨0, b11_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨1, m2, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
          · exact absurd rfl hn2
          · exact absurd rfl ha2
          · skip
            exact fin [3, 0, 1, 9] [7, 2, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨9, m1, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨4, m2, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 9] [7, 2, 5, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨9, m1, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨5, m2, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 9] [7, 2, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨9, m1, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨6, m2, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 9] [7, 2] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨9, m1, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨7, m2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 9] [7, 2, 8] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨9, m1, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨8, m2, by decide⟩
                · exact ⟨2, b8_2, by decide⟩)
              (by decide)
          · exact absurd rfl hb2
          · skip
            exact fin [3, 0, 1, 9] [7, 2, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨9, m1, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨10, m2, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 9] [7, 2, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨9, m1, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨11, m2, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
        · skip
          obtain ⟨w, m9, ha9, hb9⟩ := x9
          obtain ⟨hl9, hn9⟩ := r9 w m9
          interval_cases w
          · skip
            exact fin [3, 4, 11, 1, 10] [7, 2, 9, 0, 5, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨1, b11_1, by decide⟩
                · exact ⟨10, m1, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨0, m9, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨0, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨1, m9, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨1, m9, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 4] [7, 2, 9, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨4, m6, by decide⟩
                  · exact ⟨0, b4_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨1, m9, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨1, m9, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [3, 4, 11, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩
                  · exact ⟨3, b2_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 8] [7, 2, 9, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩
                  · exact ⟨3, b8_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨1, m9, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m2, ha2, hb2⟩ := x2
              obtain ⟨hl2, hn2⟩ := r2 w m2
              interval_cases w
              · skip
                exact fin [3, 4, 11, 1, 10] [7, 2, 0, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨10, m1, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨0, m2, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨1, m2, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hn2
              · exact absurd rfl ha2
              · skip
                exact fin [3, 0, 1, 10] [7, 2, 4, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨10, m1, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨4, m2, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 10] [7, 2, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨10, m1, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨5, m2, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 10] [7, 2, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨10, m1, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨6, m2, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 10] [7, 2] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨10, m1, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨7, m2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 10] [7, 2, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨10, m1, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨8, m2, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hb2
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 10, 4, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨10, m2, by decide⟩
                    · exact ⟨4, b10_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 10] [7, 2, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨10, m1, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨11, m2, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
            · skip
              exact fin [3, 0, 5, 6, 10] [7, 2, 9, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨10, m6, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨1, m9, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 11] [7, 2, 9, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨11, m6, by decide⟩
                  · exact ⟨0, b11_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨1, m9, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
          · skip
            exact fin [3, 0, 1, 10] [7, 2, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨10, m1, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨2, m9, by decide⟩)
              (by decide)
          · exact absurd rfl ha9
          · skip
            exact fin [3, 0, 1, 10] [7, 2, 9, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨10, m1, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨4, m9, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 10] [7, 2, 9, 5, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨10, m1, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨5, m9, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 10] [7, 2, 9, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨10, m1, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨6, m9, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 10] [7, 2, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨10, m1, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨7, m9, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 10] [7, 2, 9, 8] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨10, m1, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨8, m9, by decide⟩
                · exact ⟨2, b8_2, by decide⟩)
              (by decide)
          · exact absurd rfl hn9
          · exact absurd rfl hb9
          · skip
            exact fin [3, 0, 1, 10] [7, 2, 9, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨10, m1, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨11, m9, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
        · skip
          obtain ⟨w, m4, ha4, hb4⟩ := x4
          obtain ⟨hl4, hn4⟩ := r4 w m4
          interval_cases w
          · exact absurd rfl ha4
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨0, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨4, b10_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨7, m11, by decide⟩)
                (by decide)
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨4, b10_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨7, m11, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m10, ha10, hb10⟩ := x10
              obtain ⟨hl10, hn10⟩ := r10 w m10
              interval_cases w
              · skip
                exact fin [3, 4, 11, 1] [7, 2, 9, 10, 0, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨0, m10, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 4] [7, 2, 9, 10, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨4, m6, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨1, m10, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨2, m10, by decide⟩)
                  (by decide)
              · exact absurd rfl ha10
              · exact absurd rfl hb10
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 10, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨5, m10, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 10, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨6, m10, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨7, m10, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 10, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨8, m10, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨9, m10, by decide⟩)
                  (by decide)
              · exact absurd rfl hn10
              · skip
                exact fin [3, 0, 5, 6, 4] [7, 2, 9, 10, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨4, m6, by decide⟩
                    · exact ⟨0, b4_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨11, m10, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨4, b10_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨7, m11, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [3, 4, 11, 1] [7, 8, 0, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨11, m1, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 4, 11, 1] [7, 8, 0, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨11, m1, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m2, ha2, hb2⟩ := x2
              obtain ⟨hl2, hn2⟩ := r2 w m2
              interval_cases w
              · skip
                exact fin [3, 4, 11, 1] [7, 2, 0, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨0, m2, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨1, m2, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hn2
              · exact absurd rfl ha2
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 4, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨4, m2, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨5, m2, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨6, m2, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨7, m2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨8, m2, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hb2
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 10, 4, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨10, m2, by decide⟩
                    · exact ⟨4, b10_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨11, m2, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
            · skip
              obtain ⟨w, m9, ha9, hb9⟩ := x9
              obtain ⟨hl9, hn9⟩ := r9 w m9
              interval_cases w
              · skip
                exact fin [3, 4, 11, 1] [7, 2, 9, 0, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨0, m9, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 10] [7, 2, 9, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨1, m9, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨2, m9, by decide⟩)
                  (by decide)
              · exact absurd rfl ha9
              · skip
                exact fin [3, 0, 5, 6, 10] [7, 2, 9, 4, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨5, m9, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨6, m9, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨7, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 1, 11] [7, 2, 9, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨8, m9, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hn9
              · exact absurd rfl hb9
              · skip
                exact fin [3, 0, 5, 6, 10] [7, 2, 9, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨11, m9, by decide⟩
                    · exact ⟨7, m11, by decide⟩)
                  (by decide)
            · skip
              exact fin [3, 4, 1, 2] [7, 8, 0, 5, 6, 11] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨1, m4, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩
                  · exact ⟨3, b2_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨11, m6, by decide⟩
                  · exact ⟨0, b11_0, by decide⟩)
                (by decide)
          · skip
            exact fin [3, 4, 2] [7, 8, 0, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨2, m4, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨0, m8, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4] [7, 8, 0, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨3, m4, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨0, m8, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · exact absurd rfl hn4
          · skip
            exact fin [3, 0, 1, 11] [7, 2, 9, 10, 4, 5, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨11, m1, by decide⟩
                · exact ⟨0, b11_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨5, m4, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 11] [7, 2, 9, 10, 4, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨11, m1, by decide⟩
                · exact ⟨0, b11_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 11] [7, 2, 9, 10, 4] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨11, m1, by decide⟩
                · exact ⟨0, b11_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨7, m4, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 11] [7, 2, 9, 10, 4, 8] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨11, m1, by decide⟩
                · exact ⟨0, b11_0, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨8, m4, by decide⟩
                · exact ⟨2, b8_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 9] [7, 8, 0, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨9, m4, by decide⟩
                · exact ⟨3, b9_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨0, m8, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 10] [7, 8, 0, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨10, m4, by decide⟩
                · exact ⟨3, b10_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨0, m8, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · exact absurd rfl hb4
      · skip
        obtain ⟨w, m7, ha7, hb7⟩ := x7
        obtain ⟨hl7, hn7⟩ := r7 w m7
        interval_cases w
        · skip
          exact fin [3, 4, 11, 8] [7, 0, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨8, m11, by decide⟩
              · exact ⟨3, b8_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨0, m7, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 11, 8] [7, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨8, m11, by decide⟩
              · exact ⟨3, b8_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨1, m7, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · exact absurd rfl ha7
        · skip
          obtain ⟨w, m10, ha10, hb10⟩ := x10
          obtain ⟨hl10, hn10⟩ := r10 w m10
          interval_cases w
          · skip
            exact fin [3, 4, 11, 8] [7, 2, 9, 10, 0, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩
                · exact ⟨3, b8_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨0, m10, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11, 8] [7, 2, 9, 10, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩
                · exact ⟨3, b8_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨1, m10, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11, 8] [7, 2, 9, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩
                · exact ⟨3, b8_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨2, m10, by decide⟩)
              (by decide)
          · exact absurd rfl ha10
          · exact absurd rfl hb10
          · skip
            exact fin [3, 4, 11, 8] [7, 2, 9, 10, 5, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩
                · exact ⟨3, b8_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨5, m10, by decide⟩
                · exact ⟨1, b5_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11, 8] [7, 2, 9, 10, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩
                · exact ⟨3, b8_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨6, m10, by decide⟩
                · exact ⟨2, b6_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11, 8] [7, 2, 9, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩
                · exact ⟨3, b8_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨7, m10, by decide⟩)
              (by decide)
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 8] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨0, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨8, m10, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by decide)
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 8] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨8, m10, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 4] [7, 2, 9, 10, 8] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨4, m6, by decide⟩
                  · exact ⟨0, b4_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨8, m10, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 8] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨8, m10, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [3, 4, 11, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩
                  · exact ⟨3, b2_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 8] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩
                  · exact ⟨3, b8_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨4, b10_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 4, 11, 1, 2] [7, 8, 0, 5, 6, 9, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩
                  · exact ⟨3, b2_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨9, m6, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨8, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 4, 11, 1, 2] [7, 8, 0, 5, 6, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩
                  · exact ⟨3, b2_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨10, m6, by decide⟩
                  · exact ⟨8, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 11] [7, 2, 9, 10, 8] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨11, m6, by decide⟩
                  · exact ⟨0, b11_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨8, m10, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by decide)
          · skip
            exact fin [3, 4, 11, 8] [7, 2, 9, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩
                · exact ⟨3, b8_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨9, m10, by decide⟩)
              (by decide)
          · exact absurd rfl hn10
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 11, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨0, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨11, m10, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 11, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨11, m10, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 4] [7, 2, 9, 10, 11, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨4, m6, by decide⟩
                  · exact ⟨0, b4_0, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨11, m10, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6] [7, 2, 9, 10, 11, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨11, m10, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [3, 4, 11, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨11, b4_11, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩
                  · exact ⟨3, b2_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨8, b7_8, by decide⟩
                  · exact ⟨0, m8, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [3, 0, 5, 6, 8] [7, 2, 9, 10, 11, 1] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨0, b3_0, by decide⟩
                  · exact ⟨5, b0_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩
                  · exact ⟨3, b8_3, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨2, b7_2, by decide⟩
                  · exact ⟨9, b2_9, by decide⟩
                  · exact ⟨10, b9_10, by decide⟩
                  · exact ⟨11, m10, by decide⟩
                  · exact ⟨1, b11_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m2, ha2, hb2⟩ := x2
              obtain ⟨hl2, hn2⟩ := r2 w m2
              interval_cases w
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 0, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨0, m2, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨1, m2, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hn2
              · exact absurd rfl ha2
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 4, 11, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨4, m2, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 5, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨5, m2, by decide⟩
                    · exact ⟨1, b5_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨6, m2, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨7, m2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨8, m2, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hb2
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 10, 11, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨10, m2, by decide⟩
                    · exact ⟨11, m10, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 9] [7, 2, 11, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨11, m2, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
            · skip
              obtain ⟨w, m9, ha9, hb9⟩ := x9
              obtain ⟨hl9, hn9⟩ := r9 w m9
              interval_cases w
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 9, 0, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨0, m9, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 9, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨1, m9, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨2, m9, by decide⟩)
                  (by decide)
              · exact absurd rfl ha9
              · skip
                exact fin [3, 0, 5, 6, 10] [7, 2, 9, 4, 11, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 9, 5, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨5, m9, by decide⟩
                    · exact ⟨1, b5_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 9, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨6, m9, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 11, 8] [7, 2, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨11, b4_11, by decide⟩
                    · exact ⟨8, m11, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨7, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 10] [7, 2, 9, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨8, m9, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by decide)
              · exact absurd rfl hn9
              · exact absurd rfl hb9
              · skip
                exact fin [3, 0, 5, 6, 10] [7, 2, 9, 11, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨11, m9, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
            · skip
              obtain ⟨w, m4, ha4, hb4⟩ := x4
              obtain ⟨hl4, hn4⟩ := r4 w m4
              interval_cases w
              · exact absurd rfl ha4
              · skip
                exact fin [3, 4, 1, 2] [7, 8, 0, 5, 6, 11] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨1, m4, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩
                    · exact ⟨3, b2_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨8, b7_8, by decide⟩
                    · exact ⟨0, m8, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨11, m6, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 2] [7, 8, 0, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨2, m4, by decide⟩
                    · exact ⟨3, b2_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨8, b7_8, by decide⟩
                    · exact ⟨0, m8, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨7, b1_7, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4] [7, 8, 0, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨3, m4, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨8, b7_8, by decide⟩
                    · exact ⟨0, m8, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨7, b1_7, by decide⟩)
                  (by decide)
              · exact absurd rfl hn4
              · skip
                exact fin [3, 4, 5, 6, 2] [7, 8, 0, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨5, m4, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩
                    · exact ⟨3, b2_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨8, b7_8, by decide⟩
                    · exact ⟨0, m8, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨7, b1_7, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 6, 2] [7, 8, 0, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨6, m4, by decide⟩
                    · exact ⟨2, b6_2, by decide⟩
                    · exact ⟨3, b2_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨8, b7_8, by decide⟩
                    · exact ⟨0, m8, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨7, b1_7, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 0, 5, 6, 11] [7, 2, 9, 10, 4] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, b3_0, by decide⟩
                    · exact ⟨5, b0_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨11, m6, by decide⟩
                    · exact ⟨0, b11_0, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨4, b10_4, by decide⟩
                    · exact ⟨7, m4, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 8] [7, 2, 9, 10, 11, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨8, m4, by decide⟩
                    · exact ⟨3, b8_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨2, b7_2, by decide⟩
                    · exact ⟨9, b2_9, by decide⟩
                    · exact ⟨10, b9_10, by decide⟩
                    · exact ⟨11, m10, by decide⟩
                    · exact ⟨1, b11_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 9] [7, 8, 0, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨9, m4, by decide⟩
                    · exact ⟨3, b9_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨8, b7_8, by decide⟩
                    · exact ⟨0, m8, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨7, b1_7, by decide⟩)
                  (by decide)
              · skip
                exact fin [3, 4, 10] [7, 8, 0, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨10, m4, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨8, b7_8, by decide⟩
                    · exact ⟨0, m8, by decide⟩
                    · exact ⟨1, b0_1, by decide⟩
                    · exact ⟨7, b1_7, by decide⟩)
                  (by decide)
              · exact absurd rfl hb4
        · skip
          exact fin [3, 0, 5, 6, 2] [7, 4, 11, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨2, b6_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, m7, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨1, b11_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 11, 8] [7, 5, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨8, m11, by decide⟩
              · exact ⟨3, b8_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, m7, by decide⟩
              · exact ⟨1, b5_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 11, 8] [7, 6, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨8, m11, by decide⟩
              · exact ⟨3, b8_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, m7, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · exact absurd rfl hn7
        · exact absurd rfl hb7
        · skip
          exact fin [3, 0, 5, 6, 2] [7, 9, 10, 4, 11, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨2, b6_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨9, m7, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨1, b11_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 0, 5, 6, 2] [7, 10, 4, 11, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨2, b6_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨10, m7, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨1, b11_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 0, 5, 6, 2] [7, 11, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨2, b6_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨11, m7, by decide⟩
              · exact ⟨1, b11_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
      · skip
        exact fin [3, 4, 11, 9] [7, 8, 0, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨9, m11, by decide⟩
            · exact ⟨3, b9_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 11, 10] [7, 8, 0, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨10, m11, by decide⟩
            · exact ⟨3, b10_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · exact absurd rfl hn11
    · skip
      exact fin [3, 8] [7, 2, 9, 10, 4, 0, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨8, m3, by decide⟩
          · exact ⟨3, b8_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨2, b7_2, by decide⟩
          · exact ⟨9, b2_9, by decide⟩
          · exact ⟨10, b9_10, by decide⟩
          · exact ⟨4, b10_4, by decide⟩
          · exact ⟨0, b4_0, by decide⟩
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 9] [7, 8, 0, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨9, m3, by decide⟩
          · exact ⟨3, b9_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨0, m8, by decide⟩
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 10] [7, 8, 0, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨10, m3, by decide⟩
          · exact ⟨3, b10_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨0, m8, by decide⟩
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      obtain ⟨w, m6, ha6, hb6⟩ := x6
      obtain ⟨hl6, hn6⟩ := r6 w m6
      interval_cases w
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by decide)
      · exact absurd rfl ha6
      · exact absurd rfl hb6
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨3, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 11, 1, 2] [7, 8, 0, 5, 6, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨11, m3, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨4, m6, by decide⟩
            · exact ⟨0, b4_0, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨5, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by decide)
      · exact absurd rfl hn6
      · skip
        exact fin [3, 11, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨11, m3, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨7, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 11, 1, 2] [7, 8, 0, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨11, m3, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨8, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 11, 1, 2] [7, 8, 0, 5, 6, 9, 10, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨11, m3, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨9, m6, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨0, b4_0, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 11, 1, 2] [7, 8, 0, 5, 6, 10, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨11, m3, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨0, m8, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨10, m6, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨0, b4_0, by decide⟩)
          (by decide)
      · skip
        obtain ⟨w, m4, ha4, hb4⟩ := x4
        obtain ⟨hl4, hn4⟩ := r4 w m4
        interval_cases w
        · exact absurd rfl ha4
        · skip
          exact fin [3, 4, 1, 2] [7, 8, 0, 5, 6, 11] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨1, m4, by decide⟩
              · exact ⟨2, b1_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨0, m8, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨11, m6, by decide⟩
              · exact ⟨0, b11_0, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 2] [7, 8, 0, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨2, m4, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨0, m8, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4] [7, 8, 0, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨3, m4, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨0, m8, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · exact absurd rfl hn4
        · skip
          exact fin [3, 4, 5, 6, 2] [7, 8, 0, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨5, m4, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨2, b6_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨0, m8, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 6, 2] [7, 8, 0, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨6, m4, by decide⟩
              · exact ⟨2, b6_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨0, m8, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 0, 5, 6, 11] [7, 2, 9, 10, 4] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨11, m6, by decide⟩
              · exact ⟨0, b11_0, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨7, m4, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 0, 5, 6, 11] [7, 2, 9, 10, 4, 8] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨11, m6, by decide⟩
              · exact ⟨0, b11_0, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨8, m4, by decide⟩
              · exact ⟨2, b8_2, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 9] [7, 8, 0, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨9, m4, by decide⟩
              · exact ⟨3, b9_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨0, m8, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 10] [7, 8, 0, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨10, m4, by decide⟩
              · exact ⟨3, b10_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨0, m8, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · exact absurd rfl hb4
  · skip
    exact fin [3, 0, 5, 6, 2] [7, 8, 1] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, b3_0, by decide⟩
        · exact ⟨5, b0_5, by decide⟩
        · exact ⟨6, b5_6, by decide⟩
        · exact ⟨2, b6_2, by decide⟩
        · exact ⟨3, b2_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨8, b7_8, by decide⟩
        · exact ⟨1, m8, by decide⟩
        · exact ⟨7, b1_7, by decide⟩)
      (by decide)
  · exact absurd rfl ha8
  · exact absurd rfl hb8
  · skip
    exact fin [3, 0, 5, 6, 2] [7, 8, 4, 11, 1] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, b3_0, by decide⟩
        · exact ⟨5, b0_5, by decide⟩
        · exact ⟨6, b5_6, by decide⟩
        · exact ⟨2, b6_2, by decide⟩
        · exact ⟨3, b2_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨8, b7_8, by decide⟩
        · exact ⟨4, m8, by decide⟩
        · exact ⟨11, b4_11, by decide⟩
        · exact ⟨1, b11_1, by decide⟩
        · exact ⟨7, b1_7, by decide⟩)
      (by decide)
  · skip
    obtain ⟨w, m11, ha11, hb11⟩ := x11
    obtain ⟨hl11, hn11⟩ := r11 w m11
    interval_cases w
    · exact absurd rfl ha11
    · exact absurd rfl hb11
    · skip
      exact fin [3, 4, 11, 2] [7, 8, 5, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨11, b4_11, by decide⟩
          · exact ⟨2, m11, by decide⟩
          · exact ⟨3, b2_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨5, m8, by decide⟩
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4, 11] [7, 8, 5, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨11, b4_11, by decide⟩
          · exact ⟨3, m11, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨5, m8, by decide⟩
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4, 11] [7, 8, 5, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨11, b4_11, by decide⟩
          · exact ⟨4, m11, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨5, m8, by decide⟩
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      obtain ⟨w, m6, ha6, hb6⟩ := x6
      obtain ⟨hl6, hn6⟩ := r6 w m6
      interval_cases w
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by decide)
      · exact absurd rfl ha6
      · exact absurd rfl hb6
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨3, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨4, m6, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨5, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨5, m6, by decide⟩)
          (by decide)
      · exact absurd rfl hn6
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨7, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨8, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 9, 10, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨9, m6, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨5, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 10, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨10, m6, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨5, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨11, m6, by decide⟩
            · exact ⟨5, m11, by decide⟩)
          (by decide)
    · skip
      exact fin [3, 4, 11, 6, 2] [7, 8, 5, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨11, b4_11, by decide⟩
          · exact ⟨6, m11, by decide⟩
          · exact ⟨2, b6_2, by decide⟩
          · exact ⟨3, b2_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨5, m8, by decide⟩
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      obtain ⟨w, m6, ha6, hb6⟩ := x6
      obtain ⟨hl6, hn6⟩ := r6 w m6
      interval_cases w
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨7, m11, by decide⟩)
          (by decide)
      · exact absurd rfl ha6
      · exact absurd rfl hb6
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨3, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨7, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨4, m6, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨7, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨5, m6, by decide⟩)
          (by decide)
      · exact absurd rfl hn6
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨7, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨8, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 9, 10, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨9, m6, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨7, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 10, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨10, m6, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨7, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨11, m6, by decide⟩
            · exact ⟨7, m11, by decide⟩)
          (by decide)
    · skip
      obtain ⟨w, m6, ha6, hb6⟩ := x6
      obtain ⟨hl6, hn6⟩ := r6 w m6
      interval_cases w
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by decide)
      · exact absurd rfl ha6
      · exact absurd rfl hb6
      · skip
        exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨3, m6, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, b7_2, by decide⟩
            · exact ⟨9, b2_9, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨4, m6, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨8, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨5, m6, by decide⟩)
          (by decide)
      · exact absurd rfl hn6
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨7, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨8, m6, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 9, 10, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨9, m6, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨8, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 10, 4, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨10, m6, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨8, m11, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 8, 5, 6, 11] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b7_8, by decide⟩
            · exact ⟨5, m8, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨11, m6, by decide⟩
            · exact ⟨8, m11, by decide⟩)
          (by decide)
    · skip
      exact fin [3, 4, 11, 9] [7, 8, 5, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨11, b4_11, by decide⟩
          · exact ⟨9, m11, by decide⟩
          · exact ⟨3, b9_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨5, m8, by decide⟩
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4, 11, 10] [7, 8, 5, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨11, b4_11, by decide⟩
          · exact ⟨10, m11, by decide⟩
          · exact ⟨3, b10_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨5, m8, by decide⟩
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · exact absurd rfl hn11
  · skip
    obtain ⟨w, m5, ha5, hb5⟩ := x5
    obtain ⟨hl5, hn5⟩ := r5 w m5
    interval_cases w
    · skip
      exact fin [3, 0, 5] [7, 8, 6, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨0, b3_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩
          · exact ⟨0, m5, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨6, m8, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · exact absurd rfl ha5
    · skip
      exact fin [3, 0, 5, 2] [7, 8, 6, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨0, b3_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩
          · exact ⟨2, m5, by decide⟩
          · exact ⟨3, b2_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨6, m8, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 0, 5] [7, 8, 6, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨0, b3_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩
          · exact ⟨3, m5, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨6, m8, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 0, 5, 4] [7, 8, 6, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨0, b3_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩
          · exact ⟨4, m5, by decide⟩
          · exact ⟨0, b4_0, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨6, m8, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · exact absurd rfl hn5
    · exact absurd rfl hb5
    · skip
      obtain ⟨w, m7, ha7, hb7⟩ := x7
      obtain ⟨hl7, hn7⟩ := r7 w m7
      interval_cases w
      · skip
        exact fin [3, 4, 11, 1, 2] [7, 0, 5] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨0, m7, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨7, m5, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 5, 6, 2] [7, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨2, b6_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨1, m7, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · exact absurd rfl ha7
      · skip
        obtain ⟨w, m6, ha6, hb6⟩ := x6
        obtain ⟨hl6, hn6⟩ := r6 w m6
        interval_cases w
        · skip
          exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, m6, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨1, b11_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by decide)
        · exact absurd rfl ha6
        · exact absurd rfl hb6
        · skip
          exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨5, b0_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨3, m6, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨2, b7_2, by decide⟩
              · exact ⟨9, b2_9, by decide⟩
              · exact ⟨10, b9_10, by decide⟩
              · exact ⟨4, b10_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨1, b11_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by decide)
        · skip
          obtain ⟨w, m11, ha11, hb11⟩ := x11
          obtain ⟨hl11, hn11⟩ := r11 w m11
          interval_cases w
          · exact absurd rfl ha11
          · exact absurd rfl hb11
          · skip
            exact fin [3, 4, 11, 2] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨2, m11, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨3, m11, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨4, m11, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 4, 11, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨5, m11, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨6, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 4, 11, 9, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨9, m11, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 4, 11, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨10, m11, by decide⟩
                · exact ⟨4, b10_4, by decide⟩)
              (by decide)
          · exact absurd rfl hn11
        · skip
          exact fin [3, 0, 1, 2] [7, 8, 6, 5] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨6, m8, by decide⟩
              · exact ⟨5, m6, by decide⟩
              · exact ⟨6, b5_6, by decide⟩)
            (by decide)
        · exact absurd rfl hn6
        · skip
          exact fin [3, 0, 1, 2] [7, 8, 6] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨6, m8, by decide⟩
              · exact ⟨7, m6, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 0, 1, 2] [7, 8, 6] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨0, b3_0, by decide⟩
              · exact ⟨1, b0_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨8, b7_8, by decide⟩
              · exact ⟨6, m8, by decide⟩
              · exact ⟨8, m6, by decide⟩)
            (by decide)
        · skip
          obtain ⟨w, m11, ha11, hb11⟩ := x11
          obtain ⟨hl11, hn11⟩ := r11 w m11
          interval_cases w
          · exact absurd rfl ha11
          · exact absurd rfl hb11
          · skip
            exact fin [3, 4, 11, 2] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨2, m11, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨3, m11, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨4, m11, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 9, 10, 4, 11, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨5, m11, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨6, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨9, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨10, m11, by decide⟩)
              (by decide)
          · exact absurd rfl hn11
        · skip
          obtain ⟨w, m11, ha11, hb11⟩ := x11
          obtain ⟨hl11, hn11⟩ := r11 w m11
          interval_cases w
          · exact absurd rfl ha11
          · exact absurd rfl hb11
          · skip
            exact fin [3, 4, 11, 2] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨2, m11, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨3, m11, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨4, m11, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 10, 4, 11, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨5, m11, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨6, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨8, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 10, 4, 11, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨9, m11, by decide⟩
                · exact ⟨10, b9_10, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨10, m11, by decide⟩)
              (by decide)
          · exact absurd rfl hn11
        · skip
          obtain ⟨w, m11, ha11, hb11⟩ := x11
          obtain ⟨hl11, hn11⟩ := r11 w m11
          interval_cases w
          · exact absurd rfl ha11
          · exact absurd rfl hb11
          · skip
            exact fin [3, 4, 11, 2] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨2, m11, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨3, m11, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 4, 11] [7, 8, 6, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨4, b3_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨4, m11, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨7, b1_7, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 11, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨5, m11, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨6, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨8, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 11, 9, 10, 4] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨9, m11, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6, 11, 10, 4] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨10, m11, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩)
              (by decide)
          · exact absurd rfl hn11
      · skip
        exact fin [3, 0, 5, 6, 2] [7, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨2, b6_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨4, m7, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 1, 2] [7, 5] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨1, b0_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨5, m7, by decide⟩
            · exact ⟨7, m5, by decide⟩)
          (by decide)
      · skip
        obtain ⟨w, m11, ha11, hb11⟩ := x11
        obtain ⟨hl11, hn11⟩ := r11 w m11
        interval_cases w
        · exact absurd rfl ha11
        · exact absurd rfl hb11
        · skip
          exact fin [3, 4, 11, 2] [7, 6, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨2, m11, by decide⟩
              · exact ⟨3, b2_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, m7, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 11] [7, 6, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨3, m11, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, m7, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 11] [7, 6, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨4, m11, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, m7, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          obtain ⟨w, m6, ha6, hb6⟩ := x6
          obtain ⟨hl6, hn6⟩ := r6 w m6
          interval_cases w
          · skip
            exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨0, m6, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨1, b11_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by decide)
          · exact absurd rfl ha6
          · exact absurd rfl hb6
          · skip
            exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨3, m6, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨1, b11_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 4, 11, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨5, m11, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨5, m6, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · exact absurd rfl hn6
          · skip
            exact fin [3, 0, 1, 2] [7, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨7, m6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨8, m6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 9, 10, 4, 11, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨5, m11, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 10, 4, 11, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨5, m11, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 11, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨5, m11, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
        · skip
          obtain ⟨w, m6, ha6, hb6⟩ := x6
          obtain ⟨hl6, hn6⟩ := r6 w m6
          interval_cases w
          · skip
            exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨0, m6, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨1, b11_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by decide)
          · exact absurd rfl ha6
          · exact absurd rfl hb6
          · skip
            exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨3, m6, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨1, b11_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨6, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨5, m6, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · exact absurd rfl hn6
          · skip
            exact fin [3, 0, 1, 2] [7, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨7, m6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨8, m6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨6, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨6, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨6, m11, by decide⟩)
              (by decide)
        · skip
          obtain ⟨w, m6, ha6, hb6⟩ := x6
          obtain ⟨hl6, hn6⟩ := r6 w m6
          interval_cases w
          · skip
            exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨0, m6, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · exact absurd rfl ha6
          · exact absurd rfl hb6
          · skip
            exact fin [3, 0, 5, 6] [7, 2, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨5, b0_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨3, m6, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨2, b7_2, by decide⟩
                · exact ⟨9, b2_9, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨4, m6, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 5] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨5, m6, by decide⟩
                · exact ⟨6, b5_6, by decide⟩)
              (by decide)
          · exact absurd rfl hn6
          · skip
            exact fin [3, 0, 1, 2] [7, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨7, m6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 8, 6] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨8, b7_8, by decide⟩
                · exact ⟨6, m8, by decide⟩
                · exact ⟨8, m6, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 9, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨9, m6, by decide⟩
                · exact ⟨10, b9_10, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 10, 4, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨10, m6, by decide⟩
                · exact ⟨4, b10_4, by decide⟩
                · exact ⟨11, b4_11, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
          · skip
            exact fin [3, 0, 1, 2] [7, 6, 11] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨0, b3_0, by decide⟩
                · exact ⟨1, b0_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩
                · exact ⟨3, b2_3, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨6, m7, by decide⟩
                · exact ⟨11, m6, by decide⟩
                · exact ⟨7, m11, by decide⟩)
              (by decide)
        · skip
          exact fin [3, 4, 11, 8] [7, 6, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨8, m11, by decide⟩
              · exact ⟨3, b8_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, m7, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 11, 9] [7, 6, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨9, m11, by decide⟩
              · exact ⟨3, b9_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, m7, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · skip
          exact fin [3, 4, 11, 10] [7, 6, 1] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨11, b4_11, by decide⟩
              · exact ⟨10, m11, by decide⟩
              · exact ⟨3, b10_3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨6, m7, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨7, b1_7, by decide⟩)
            (by decide)
        · exact absurd rfl hn11
      · exact absurd rfl hn7
      · exact absurd rfl hb7
      · skip
        exact fin [3, 0, 5, 6, 2] [7, 9, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨2, b6_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨9, m7, by decide⟩
            · exact ⟨10, b9_10, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 5, 6, 2] [7, 10, 4, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨2, b6_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨10, m7, by decide⟩
            · exact ⟨4, b10_4, by decide⟩
            · exact ⟨11, b4_11, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 0, 5, 6, 2] [7, 11, 1] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, b3_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨2, b6_2, by decide⟩
            · exact ⟨3, b2_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨11, m7, by decide⟩
            · exact ⟨1, b11_1, by decide⟩
            · exact ⟨7, b1_7, by decide⟩)
          (by decide)
    · skip
      exact fin [3, 0, 5, 8] [7, 2, 9, 10, 4, 11, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨0, b3_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩
          · exact ⟨8, m5, by decide⟩
          · exact ⟨3, b8_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨2, b7_2, by decide⟩
          · exact ⟨9, b2_9, by decide⟩
          · exact ⟨10, b9_10, by decide⟩
          · exact ⟨4, b10_4, by decide⟩
          · exact ⟨11, b4_11, by decide⟩
          · exact ⟨1, b11_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 0, 5, 9] [7, 8, 6, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨0, b3_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩
          · exact ⟨9, m5, by decide⟩
          · exact ⟨3, b9_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨6, m8, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 0, 5, 10] [7, 8, 6, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨0, b3_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩
          · exact ⟨10, m5, by decide⟩
          · exact ⟨3, b10_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨6, m8, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 0, 5, 11] [7, 8, 6, 1] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨0, b3_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩
          · exact ⟨11, m5, by decide⟩
          · exact ⟨0, b11_0, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨8, b7_8, by decide⟩
          · exact ⟨6, m8, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩)
        (by decide)
  · skip
    exact fin [3, 0, 1, 2] [7, 8] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨0, b3_0, by decide⟩
        · exact ⟨1, b0_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩
        · exact ⟨3, b2_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨8, b7_8, by decide⟩
        · exact ⟨7, m8, by decide⟩)
      (by decide)
  · exact absurd rfl hn8
  · skip
    exact fin [3, 0, 5, 6, 2] [7, 8, 9, 10, 4, 11, 1] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, b3_0, by decide⟩
        · exact ⟨5, b0_5, by decide⟩
        · exact ⟨6, b5_6, by decide⟩
        · exact ⟨2, b6_2, by decide⟩
        · exact ⟨3, b2_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨8, b7_8, by decide⟩
        · exact ⟨9, m8, by decide⟩
        · exact ⟨10, b9_10, by decide⟩
        · exact ⟨4, b10_4, by decide⟩
        · exact ⟨11, b4_11, by decide⟩
        · exact ⟨1, b11_1, by decide⟩
        · exact ⟨7, b1_7, by decide⟩)
      (by decide)
  · skip
    exact fin [3, 0, 5, 6, 2] [7, 8, 10, 4, 11, 1] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, b3_0, by decide⟩
        · exact ⟨5, b0_5, by decide⟩
        · exact ⟨6, b5_6, by decide⟩
        · exact ⟨2, b6_2, by decide⟩
        · exact ⟨3, b2_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨8, b7_8, by decide⟩
        · exact ⟨10, m8, by decide⟩
        · exact ⟨4, b10_4, by decide⟩
        · exact ⟨11, b4_11, by decide⟩
        · exact ⟨1, b11_1, by decide⟩
        · exact ⟨7, b1_7, by decide⟩)
      (by decide)
  · skip
    exact fin [3, 0, 5, 6, 2] [7, 8, 11, 1] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, b3_0, by decide⟩
        · exact ⟨5, b0_5, by decide⟩
        · exact ⟨6, b5_6, by decide⟩
        · exact ⟨2, b6_2, by decide⟩
        · exact ⟨3, b2_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨8, b7_8, by decide⟩
        · exact ⟨11, m8, by decide⟩
        · exact ⟨1, b11_1, by decide⟩
        · exact ⟨7, b1_7, by decide⟩)
      (by decide)
