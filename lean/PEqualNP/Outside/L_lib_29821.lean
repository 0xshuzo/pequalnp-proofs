import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29821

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

end PEqualNP.Outside.L_lib_29821

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_29821 : (
  let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have b0_7 : 7 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 7 (by decide)
  have b0_8 : 8 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 8 (by decide)
  have b1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by decide)
  have b1_10 : 10 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 10 (by decide)
  have b2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by decide)
  have b2_4 : 4 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 4 (by decide)
  have b3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by decide)
  have b3_11 : 11 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 11 (by decide)
  have b4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by decide)
  have b4_12 : 12 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 12 (by decide)
  have b5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by decide)
  have b5_13 : 13 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 13 (by decide)
  have b6_0 : 0 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 0 (by decide)
  have b6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by decide)
  have b7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 1 (by decide)
  have b7_2 : 2 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 2 (by decide)
  have b7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by decide)
  have b7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 9 (by decide)
  have b8_1 : 1 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 1 (by decide)
  have b8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 2 (by decide)
  have b8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by decide)
  have b9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by decide)
  have b9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 2 (by decide)
  have b10_2 : 2 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 2 (by decide)
  have b10_3 : 3 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 3 (by decide)
  have b11_4 : 4 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 4 (by decide)
  have b11_5 : 5 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 5 (by decide)
  have b12_5 : 5 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 5 (by decide)
  have b12_6 : 6 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 6 (by decide)
  have b13_0 : 0 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 0 (by decide)
  have b13_6 : 6 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 6 (by decide)
  have x0 := PEqualNP.Outside.L_lib_29821.extra (M.getD 0 []) 7 8 (hM 0 (by norm_num)).2.2
  have r0 := (hM 0 (by norm_num)).2.1
  have x1 := PEqualNP.Outside.L_lib_29821.extra (M.getD 1 []) 2 10 (hM 1 (by norm_num)).2.2
  have r1 := (hM 1 (by norm_num)).2.1
  have x2 := PEqualNP.Outside.L_lib_29821.extra (M.getD 2 []) 3 4 (hM 2 (by norm_num)).2.2
  have r2 := (hM 2 (by norm_num)).2.1
  have x3 := PEqualNP.Outside.L_lib_29821.extra (M.getD 3 []) 4 11 (hM 3 (by norm_num)).2.2
  have r3 := (hM 3 (by norm_num)).2.1
  have x4 := PEqualNP.Outside.L_lib_29821.extra (M.getD 4 []) 5 12 (hM 4 (by norm_num)).2.2
  have r4 := (hM 4 (by norm_num)).2.1
  have x5 := PEqualNP.Outside.L_lib_29821.extra (M.getD 5 []) 6 13 (hM 5 (by norm_num)).2.2
  have r5 := (hM 5 (by norm_num)).2.1
  have x6 := PEqualNP.Outside.L_lib_29821.extra (M.getD 6 []) 0 1 (hM 6 (by norm_num)).2.2
  have r6 := (hM 6 (by norm_num)).2.1
  have x9 := PEqualNP.Outside.L_lib_29821.extra (M.getD 9 []) 1 2 (hM 9 (by norm_num)).2.2
  have r9 := (hM 9 (by norm_num)).2.1
  have x10 := PEqualNP.Outside.L_lib_29821.extra (M.getD 10 []) 2 3 (hM 10 (by norm_num)).2.2
  have r10 := (hM 10 (by norm_num)).2.1
  have x11 := PEqualNP.Outside.L_lib_29821.extra (M.getD 11 []) 4 5 (hM 11 (by norm_num)).2.2
  have r11 := (hM 11 (by norm_num)).2.1
  have x12 := PEqualNP.Outside.L_lib_29821.extra (M.getD 12 []) 5 6 (hM 12 (by norm_num)).2.2
  have r12 := (hM 12 (by norm_num)).2.1
  have x13 := PEqualNP.Outside.L_lib_29821.extra (M.getD 13 []) 0 6 (hM 13 (by norm_num)).2.2
  have r13 := (hM 13 (by norm_num)).2.1
  have fin : ∀ X Y : List ℕ, 2 ∈ X → 11 ∈ Y →
      (∀ v, v ∈ X → ∃ w, w ∈ M.getD v [] ∧ w ∈ X) → (∀ v, v ∈ Y → ∃ w, w ∈ M.getD v [] ∧ w ∈ Y) →
      (∀ z ∈ X, z ∉ Y) → ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
    intro X Y hsX htY hX hY hd
    obtain ⟨p, hp0, hp⟩ := PEqualNP.Outside.L_lib_29821.walk M X 2 hsX hX
    obtain ⟨q, hq0, hq⟩ := PEqualNP.Outside.L_lib_29821.walk M Y 11 htY hY
    exact ⟨p, q, hp0, hq0, fun i => ⟨(hp i).1, (hq i).1⟩, fun i j h => hd (p i) (hp i).2 (h ▸ (hq j).2)⟩
  clear hM hlen
  obtain ⟨w, m9, ha9, hb9⟩ := x9
  obtain ⟨hl9, hn9⟩ := r9 w m9
  interval_cases w
  · skip
    exact fin [2, 4, 12, 6, 1] [11, 5, 13, 0, 7, 9] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, b2_4, by decide⟩
        · exact ⟨12, b4_12, by decide⟩
        · exact ⟨6, b12_6, by decide⟩
        · exact ⟨1, b6_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, b11_5, by decide⟩
        · exact ⟨13, b5_13, by decide⟩
        · exact ⟨0, b13_0, by decide⟩
        · exact ⟨7, b0_7, by decide⟩
        · exact ⟨9, b7_9, by decide⟩
        · exact ⟨0, m9, by decide⟩)
      (by decide)
  · exact absurd rfl ha9
  · exact absurd rfl hb9
  · skip
    exact fin [2, 4, 12, 6, 1] [11, 5, 13, 0, 7, 9, 3] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, b2_4, by decide⟩
        · exact ⟨12, b4_12, by decide⟩
        · exact ⟨6, b12_6, by decide⟩
        · exact ⟨1, b6_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, b11_5, by decide⟩
        · exact ⟨13, b5_13, by decide⟩
        · exact ⟨0, b13_0, by decide⟩
        · exact ⟨7, b0_7, by decide⟩
        · exact ⟨9, b7_9, by decide⟩
        · exact ⟨3, m9, by decide⟩
        · exact ⟨11, b3_11, by decide⟩)
      (by decide)
  · skip
    obtain ⟨w, m2, ha2, hb2⟩ := x2
    obtain ⟨hl2, hn2⟩ := r2 w m2
    interval_cases w
    · skip
      exact fin [2, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨0, m2, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 1] [11, 4, 5, 6, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨1, m2, by decide⟩
          · exact ⟨2, b1_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b11_4, by decide⟩
          · exact ⟨5, b4_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨4, m9, by decide⟩)
        (by decide)
    · exact absurd rfl hn2
    · exact absurd rfl ha2
    · exact absurd rfl hb2
    · skip
      exact fin [2, 5, 13, 0, 7] [11, 4, 12, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, m2, by decide⟩
          · exact ⟨13, b5_13, by decide⟩
          · exact ⟨0, b13_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b11_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨6, b12_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨4, b3_4, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 6, 1] [11, 4, 5, 13, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨6, m2, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b11_4, by decide⟩
          · exact ⟨5, b4_5, by decide⟩
          · exact ⟨13, b5_13, by decide⟩
          · exact ⟨0, b13_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨4, m9, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨7, m2, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 8] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨8, m2, by decide⟩
          · exact ⟨2, b8_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 9] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨9, m2, by decide⟩
          · exact ⟨2, b9_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 10] [11, 4, 5, 6, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨10, m2, by decide⟩
          · exact ⟨2, b10_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b11_4, by decide⟩
          · exact ⟨5, b4_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨4, m9, by decide⟩)
        (by decide)
    · skip
      obtain ⟨w, m11, ha11, hb11⟩ := x11
      obtain ⟨hl11, hn11⟩ := r11 w m11
      interval_cases w
      · skip
        obtain ⟨w, m13, ha13, hb13⟩ := x13
        obtain ⟨hl13, hn13⟩ := r13 w m13
        interval_cases w
        · exact absurd rfl ha13
        · skip
          exact fin [2, 4, 12, 6, 0, 7] [11, 5, 13, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨12, b4_12, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨1, m13, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 13] [11, 0, 7, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨2, m13, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, m11, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨1, b7_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 12, 6, 1] [11, 5, 13, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨12, b4_12, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨3, m13, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 13] [11, 0, 7, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨4, m13, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, m11, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨1, b7_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 13] [11, 0, 7, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨5, m13, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, m11, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨1, b7_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · exact absurd rfl hb13
        · skip
          exact fin [2, 4, 5, 13, 7] [11, 0, 8, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨7, m13, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, m11, by decide⟩
              · exact ⟨8, b0_8, by decide⟩
              · exact ⟨1, b8_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 13, 8] [11, 0, 7, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨8, m13, by decide⟩
              · exact ⟨2, b8_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, m11, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨1, b7_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 13, 9] [11, 0, 7, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨9, m13, by decide⟩
              · exact ⟨2, b9_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, m11, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨1, b7_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 12, 6, 1] [11, 5, 13, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨12, b4_12, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨10, m13, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 12, 6, 1] [11, 5, 13] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨12, b4_12, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨11, m13, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 13, 12] [11, 0, 7, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨12, m13, by decide⟩
              · exact ⟨5, b12_5, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, m11, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨1, b7_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · exact absurd rfl hn13
      · skip
        exact fin [2, 4, 5, 6, 0, 7] [11, 1, 10, 3] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b2_4, by decide⟩
            · exact ⟨5, b4_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, b6_0, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨1, m11, by decide⟩
            · exact ⟨10, b1_10, by decide⟩
            · exact ⟨3, b10_3, by decide⟩
            · exact ⟨11, b3_11, by decide⟩)
          (by decide)
      · skip
        obtain ⟨w, m3, ha3, hb3⟩ := x3
        obtain ⟨hl3, hn3⟩ := r3 w m3
        interval_cases w
        · skip
          obtain ⟨w, m10, ha10, hb10⟩ := x10
          obtain ⟨hl10, hn10⟩ := r10 w m10
          interval_cases w
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨2, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨0, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨0, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 0, 7] [11, 4, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨0, m3, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨5, b4_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨4, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 0, 7] [11, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨0, m3, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [2, 3, 0, 8] [11, 4, 5, 6, 7, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨0, m3, by decide⟩
                  · exact ⟨8, b0_8, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨5, b4_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩
                  · exact ⟨9, b7_9, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 0, 7] [11, 4, 5, 6, 8, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨0, m3, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨5, b4_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩
                  · exact ⟨9, b8_9, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 0, 7] [11, 4, 5, 6, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨0, m3, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨5, b4_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨9, m6, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m1, ha1, hb1⟩ := x1
              obtain ⟨hl1, hn1⟩ := r1 w m1
              interval_cases w
              · skip
                exact fin [2, 4, 12, 6, 10] [11, 5, 13, 0, 7, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨2, b10_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨0, m1, by decide⟩)
                  (by decide)
              · exact absurd rfl hn1
              · exact absurd rfl ha1
              · skip
                exact fin [2, 4, 12, 6, 10] [11, 5, 13, 0, 7, 1, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨2, b10_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨3, m1, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 0, 7] [11, 4, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨5, b4_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 0, 7] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨5, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 0, 7] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨6, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 0, 8] [11, 5, 6, 1, 7] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨8, b0_8, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨7, m1, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 0, 7] [11, 5, 6, 1, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨8, m1, by decide⟩
                    · exact ⟨1, b8_1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 0, 7] [11, 5, 6, 1, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨9, m1, by decide⟩
                    · exact ⟨1, b9_1, by decide⟩)
                  (by decide)
              · exact absurd rfl hb1
              · skip
                exact fin [2, 3, 0, 7] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 0, 7] [11, 4, 12, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨12, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 0, 7] [11, 5, 6, 1, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨0, m3, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨13, m1, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩)
                  (by decide)
            · skip
              exact fin [2, 3, 0, 7] [11, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨0, m3, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨11, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 0, 7] [11, 4, 12, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨0, m3, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨12, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 0, 7] [11, 5, 6, 13] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨0, m3, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨13, m6, by decide⟩
                  · exact ⟨6, b13_6, by decide⟩)
                (by decide)
          · skip
            exact fin [2, 3, 0, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨1, m10, by decide⟩)
              (by decide)
          · exact absurd rfl ha10
          · exact absurd rfl hb10
          · skip
            exact fin [2, 3, 0, 7] [11, 4, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨5, b4_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨4, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 0, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨5, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 0, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨6, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 0, 8] [11, 5, 6, 1, 10, 7] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨8, b0_8, by decide⟩
                · exact ⟨2, b8_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨7, m10, by decide⟩
                · exact ⟨1, b7_1, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 0, 7] [11, 5, 6, 1, 10, 8] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨8, m10, by decide⟩
                · exact ⟨1, b8_1, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 0, 7] [11, 5, 6, 1, 10, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨9, m10, by decide⟩
                · exact ⟨1, b9_1, by decide⟩)
              (by decide)
          · exact absurd rfl hn10
          · skip
            exact fin [2, 3, 0, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨11, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 0, 7] [11, 4, 12, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨12, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 0, 7] [11, 5, 6, 1, 10, 13] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨0, m3, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨13, m10, by decide⟩
                · exact ⟨6, b13_6, by decide⟩)
              (by decide)
        · skip
          exact fin [2, 3, 1] [11, 4, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨1, m3, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b11_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨4, m9, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 3] [11, 4, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨2, m3, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b11_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨4, m9, by decide⟩)
            (by decide)
        · exact absurd rfl hn3
        · exact absurd rfl ha3
        · skip
          obtain ⟨w, m13, ha13, hb13⟩ := x13
          obtain ⟨hl13, hn13⟩ := r13 w m13
          interval_cases w
          · exact absurd rfl ha13
          · skip
            exact fin [2, 3, 5, 13, 1] [11, 4, 12, 6, 0, 7, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨5, m3, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨1, m13, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨9, b7_9, by decide⟩
                · exact ⟨4, m9, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 5, 13] [11, 4, 12, 6, 0, 7, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨5, m3, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨2, m13, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨9, b7_9, by decide⟩
                · exact ⟨4, m9, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 5, 13] [11, 4, 12, 6, 0, 7, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨5, m3, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨3, m13, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨9, b7_9, by decide⟩
                · exact ⟨4, m9, by decide⟩)
              (by decide)
          · skip
            obtain ⟨w, m10, ha10, hb10⟩ := x10
            obtain ⟨hl10, hn10⟩ := r10 w m10
            interval_cases w
            · skip
              obtain ⟨w, m12, ha12, hb12⟩ := x12
              obtain ⟨hl12, hn12⟩ := r12 w m12
              interval_cases w
              · skip
                exact fin [2, 3, 5, 6, 1] [11, 4, 12, 0, 7, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨0, m12, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨9, b7_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                obtain ⟨w, m6, ha6, hb6⟩ := x6
                obtain ⟨hl6, hn6⟩ := r6 w m6
                interval_cases w
                · exact absurd rfl ha6
                · exact absurd rfl hb6
                · skip
                  exact fin [2, 3, 5, 6] [11, 4, 12, 1, 10, 0, 7] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨3, b2_3, by decide⟩
                      · exact ⟨5, m3, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨2, m6, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b11_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨0, m10, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 3, 5, 6] [11, 4, 12, 1, 10, 0, 7] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨3, b2_3, by decide⟩
                      · exact ⟨5, m3, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨3, m6, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b11_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨0, m10, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨4, m6, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨0, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 3, 5, 6] [11, 4, 12, 1, 10, 0, 7] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨3, b2_3, by decide⟩
                      · exact ⟨5, m3, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨5, m6, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b11_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨0, m10, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩)
                    (by decide)
                · exact absurd rfl hn6
                · skip
                  exact fin [2, 3, 5, 6, 7] [11, 4, 12, 1, 10, 0, 8] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, b2_3, by decide⟩
                      · exact ⟨5, m3, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨7, m6, by decide⟩
                      · exact ⟨2, b7_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b11_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨0, m10, by decide⟩
                      · exact ⟨8, b0_8, by decide⟩
                      · exact ⟨1, b8_1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 3, 5, 6, 8] [11, 4, 12, 1, 10, 0, 7] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, b2_3, by decide⟩
                      · exact ⟨5, m3, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨8, m6, by decide⟩
                      · exact ⟨2, b8_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b11_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨0, m10, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 3, 5, 6, 9] [11, 4, 12, 1, 10, 0, 7] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, b2_3, by decide⟩
                      · exact ⟨5, m3, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨9, m6, by decide⟩
                      · exact ⟨2, b9_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b11_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨0, m10, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 1] [11, 5, 6, 10, 3] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨2, b1_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨10, m6, by decide⟩
                      · exact ⟨3, b10_3, by decide⟩
                      · exact ⟨11, b3_11, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 1] [11, 5, 6] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨2, b1_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨11, m6, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨12, m6, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨0, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 1] [11, 5, 6, 13] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨2, b1_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨13, m6, by decide⟩
                      · exact ⟨6, b13_6, by decide⟩)
                    (by decide)
              · skip
                exact fin [2, 4, 12] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨2, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 4, 12] [11, 5, 6, 0, 7, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨3, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨0, b6_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨0, m10, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨4, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · exact absurd rfl ha12
              · exact absurd rfl hb12
              · skip
                exact fin [2, 4, 12, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨7, m12, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 8] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨8, m12, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 9] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨9, m12, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 5, 6, 1] [11, 4, 12, 10, 0, 7, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨10, m12, by decide⟩
                    · exact ⟨0, m10, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨9, b7_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 5, 6, 1] [11, 4, 12] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨11, m12, by decide⟩)
                  (by decide)
              · exact absurd rfl hn12
              · skip
                exact fin [2, 4, 12, 13] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨13, m12, by decide⟩
                    · exact ⟨4, m13, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
            · skip
              exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨1, m10, by decide⟩)
                (by decide)
            · exact absurd rfl ha10
            · exact absurd rfl hb10
            · skip
              exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨4, m10, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m12, ha12, hb12⟩ := x12
              obtain ⟨hl12, hn12⟩ := r12 w m12
              interval_cases w
              · skip
                exact fin [2, 3, 5, 6, 1] [11, 4, 12, 0, 7, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨0, m12, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨9, b7_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                obtain ⟨w, m6, ha6, hb6⟩ := x6
                obtain ⟨hl6, hn6⟩ := r6 w m6
                interval_cases w
                · exact absurd rfl ha6
                · exact absurd rfl hb6
                · skip
                  exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨2, m6, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨5, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 1] [11, 5, 6, 3] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨2, b1_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨3, m6, by decide⟩
                      · exact ⟨11, b3_11, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨4, m6, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨5, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 1] [11, 5, 6] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨2, b1_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨5, m6, by decide⟩)
                    (by decide)
                · exact absurd rfl hn6
                · skip
                  exact fin [2, 4, 12, 6, 7] [11, 5, 13, 0, 8, 1, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨7, m6, by decide⟩
                      · exact ⟨2, b7_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨8, b0_8, by decide⟩
                      · exact ⟨1, b8_1, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨5, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 6, 8] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨8, m6, by decide⟩
                      · exact ⟨2, b8_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨5, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 6, 9] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨9, m6, by decide⟩
                      · exact ⟨2, b9_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨5, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 1] [11, 5, 6, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨2, b1_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨10, m6, by decide⟩
                      · exact ⟨5, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 1] [11, 5, 6] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨2, b1_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨11, m6, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨12, m6, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩
                      · exact ⟨10, b1_10, by decide⟩
                      · exact ⟨5, m10, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 1] [11, 5, 6, 13] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨1, m12, by decide⟩
                      · exact ⟨2, b1_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨13, m6, by decide⟩
                      · exact ⟨6, b13_6, by decide⟩)
                    (by decide)
              · skip
                exact fin [2, 4, 12] [11, 5, 6, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨2, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨5, m10, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 4, 12] [11, 5, 6, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨3, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨5, m10, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12] [11, 5, 6, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨4, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨5, m10, by decide⟩)
                  (by decide)
              · exact absurd rfl ha12
              · exact absurd rfl hb12
              · skip
                exact fin [2, 4, 12, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨7, m12, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨5, m10, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 8] [11, 5, 6, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨8, m12, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨5, m10, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 9] [11, 5, 6, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨9, m12, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨5, m10, by decide⟩)
                  (by decide)
              · skip
                obtain ⟨w, m1, ha1, hb1⟩ := x1
                obtain ⟨hl1, hn1⟩ := r1 w m1
                interval_cases w
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 0, 7, 1] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨0, b6_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩
                      · exact ⟨0, m1, by decide⟩)
                    (by decide)
                · exact absurd rfl hn1
                · exact absurd rfl ha1
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 1, 3] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨3, m1, by decide⟩
                      · exact ⟨11, b3_11, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, b2_3, by decide⟩
                      · exact ⟨5, m3, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨2, b7_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b11_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨4, m1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 1] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨5, m1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 1] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨6, m1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 1, 7] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨7, m1, by decide⟩
                      · exact ⟨1, b7_1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 1, 8] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨8, m1, by decide⟩
                      · exact ⟨1, b8_1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 1, 9] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨9, m1, by decide⟩
                      · exact ⟨1, b9_1, by decide⟩)
                    (by decide)
                · exact absurd rfl hb1
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 1] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨11, m1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ⟨3, b2_3, by decide⟩
                      · exact ⟨5, m3, by decide⟩
                      · exact ⟨13, b5_13, by decide⟩
                      · exact ⟨0, b13_0, by decide⟩
                      · exact ⟨7, b0_7, by decide⟩
                      · exact ⟨2, b7_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨4, b11_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨6, b12_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨12, m1, by decide⟩)
                    (by decide)
                · skip
                  exact fin [2, 4, 12, 10] [11, 5, 6, 1, 13] (by decide) (by decide)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact ⟨4, b2_4, by decide⟩
                      · exact ⟨12, b4_12, by decide⟩
                      · exact ⟨10, m12, by decide⟩
                      · exact ⟨2, b10_2, by decide⟩)
                    (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨5, b11_5, by decide⟩
                      · exact ⟨6, b5_6, by decide⟩
                      · exact ⟨1, b6_1, by decide⟩
                      · exact ⟨13, m1, by decide⟩
                      · exact ⟨6, b13_6, by decide⟩)
                    (by decide)
              · skip
                exact fin [2, 3, 5, 6, 1] [11, 4, 12] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨11, m12, by decide⟩)
                  (by decide)
              · exact absurd rfl hn12
              · skip
                exact fin [2, 4, 12, 13] [11, 5, 6, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨13, m12, by decide⟩
                    · exact ⟨4, m13, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨5, m10, by decide⟩)
                  (by decide)
            · skip
              exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨6, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 5, 13, 0, 8] [11, 4, 12, 6, 1, 10, 7] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨8, b0_8, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨7, m10, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1, 10, 8] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨8, m10, by decide⟩
                  · exact ⟨1, b8_1, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1, 10, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨9, m10, by decide⟩
                  · exact ⟨1, b9_1, by decide⟩)
                (by decide)
            · exact absurd rfl hn10
            · skip
              exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨11, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 5, 13, 0, 7] [11, 4, 12, 6, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨12, m10, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m12, ha12, hb12⟩ := x12
              obtain ⟨hl12, hn12⟩ := r12 w m12
              interval_cases w
              · skip
                exact fin [2, 3, 5, 6, 1] [11, 4, 12, 0, 7, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨0, m12, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨9, b7_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 5, 6, 0, 7] [11, 4, 12, 1, 10, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨0, b6_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨1, m12, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨13, m10, by decide⟩
                    · exact ⟨4, m13, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨2, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 4, 12] [11, 5, 6, 1, 10, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨3, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨13, m10, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨4, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · exact absurd rfl ha12
              · exact absurd rfl hb12
              · skip
                exact fin [2, 4, 12, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨7, m12, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 8] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨8, m12, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 9] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨9, m12, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 5, 6, 1] [11, 4, 12, 10, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨10, m12, by decide⟩
                    · exact ⟨13, m10, by decide⟩
                    · exact ⟨4, m13, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 5, 6, 1] [11, 4, 12] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨5, m3, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨11, m12, by decide⟩)
                  (by decide)
              · exact absurd rfl hn12
              · skip
                exact fin [2, 4, 12, 13] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨13, m12, by decide⟩
                    · exact ⟨4, m13, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
          · skip
            exact fin [2, 3, 5, 13] [11, 4, 12, 6, 0, 7, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨5, m3, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨5, m13, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨9, b7_9, by decide⟩
                · exact ⟨4, m9, by decide⟩)
              (by decide)
          · exact absurd rfl hb13
          · skip
            exact fin [2, 3, 5, 13, 7] [11, 4, 12, 6, 0, 8, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨5, m3, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨7, m13, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨8, b0_8, by decide⟩
                · exact ⟨9, b8_9, by decide⟩
                · exact ⟨4, m9, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 5, 13, 8] [11, 4, 12, 6, 0, 7, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨5, m3, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨8, m13, by decide⟩
                · exact ⟨2, b8_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨9, b7_9, by decide⟩
                · exact ⟨4, m9, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 12, 6, 0, 7] [11, 5, 13, 9, 1, 10, 3] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨9, m13, by decide⟩
                · exact ⟨1, b9_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨3, b10_3, by decide⟩
                · exact ⟨11, b3_11, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 5, 13, 10] [11, 4, 12, 6, 0, 7, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨5, m3, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨10, m13, by decide⟩
                · exact ⟨2, b10_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨9, b7_9, by decide⟩
                · exact ⟨4, m9, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 12, 6, 1] [11, 5, 13] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨11, m13, by decide⟩)
              (by decide)
          · skip
            obtain ⟨w, m4, ha4, hb4⟩ := x4
            obtain ⟨hl4, hn4⟩ := r4 w m4
            interval_cases w
            · skip
              exact fin [2, 4, 0, 7] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨0, m4, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 1] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨1, m4, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨2, m4, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 4] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨3, m4, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · exact absurd rfl hn4
            · exact absurd rfl ha4
            · skip
              exact fin [2, 4, 6, 1] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨6, m4, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 7] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨7, m4, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 8] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨8, m4, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 9] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨9, m4, by decide⟩
                  · exact ⟨2, b9_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 10] [11, 5, 13, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨10, m4, by decide⟩
                  · exact ⟨2, b10_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨12, m13, by decide⟩
                  · exact ⟨5, b12_5, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 5, 6, 1] [11, 4] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨11, m4, by decide⟩)
                (by decide)
            · exact absurd rfl hb4
            · skip
              exact fin [2, 3, 5, 6, 1] [11, 4, 13, 0, 7, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨5, m3, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨13, m4, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨9, b7_9, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
          · exact absurd rfl hn13
        · skip
          exact fin [2, 3, 6, 1] [11, 4, 5, 13, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨6, m3, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b11_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨0, b13_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨4, m9, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 3, 7] [11, 4, 5, 6, 0, 8, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨7, m3, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b11_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨8, b0_8, by decide⟩
              · exact ⟨9, b8_9, by decide⟩
              · exact ⟨4, m9, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 3, 8] [11, 4, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨8, m3, by decide⟩
              · exact ⟨2, b8_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b11_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨4, m9, by decide⟩)
            (by decide)
        · skip
          obtain ⟨w, m10, ha10, hb10⟩ := x10
          obtain ⟨hl10, hn10⟩ := r10 w m10
          interval_cases w
          · skip
            exact fin [2, 3, 9] [11, 5, 6, 0, 7, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨1, b7_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨0, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 9] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨1, m10, by decide⟩)
              (by decide)
          · exact absurd rfl ha10
          · exact absurd rfl hb10
          · skip
            exact fin [2, 3, 9] [11, 4, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨5, b4_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨4, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 9] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨5, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 9] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨6, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 9] [11, 5, 6, 1, 10, 7] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨7, m10, by decide⟩
                · exact ⟨1, b7_1, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 9] [11, 5, 6, 1, 10, 8] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨8, m10, by decide⟩
                · exact ⟨1, b8_1, by decide⟩)
              (by decide)
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨2, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨9, m10, by decide⟩
                  · exact ⟨1, b9_1, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 9] [11, 4, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨9, m3, by decide⟩
                  · exact ⟨2, b9_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨5, b4_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨4, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 9] [11, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨9, m3, by decide⟩
                  · exact ⟨2, b9_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [2, 4, 12, 6, 7] [11, 5, 13, 0, 8, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨8, b0_8, by decide⟩
                  · exact ⟨1, b8_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 12, 6, 8] [11, 5, 13, 0, 7, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 12, 6, 9] [11, 5, 13, 0, 7, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨9, m6, by decide⟩
                  · exact ⟨2, b9_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m1, ha1, hb1⟩ := x1
              obtain ⟨hl1, hn1⟩ := r1 w m1
              interval_cases w
              · skip
                exact fin [2, 3, 9] [11, 5, 6, 0, 7, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨0, b6_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨0, m1, by decide⟩)
                  (by decide)
              · exact absurd rfl hn1
              · exact absurd rfl ha1
              · skip
                exact fin [2, 4, 12, 6, 10] [11, 5, 13, 0, 7, 1, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨2, b10_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨3, m1, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 9] [11, 4, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨5, b4_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 9] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨5, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 9] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨6, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 9] [11, 5, 6, 1, 7] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨7, m1, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 9] [11, 5, 6, 1, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨8, m1, by decide⟩
                    · exact ⟨1, b8_1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 6, 10] [11, 5, 13, 0, 7, 1, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨2, b10_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨9, m1, by decide⟩
                    · exact ⟨1, b9_1, by decide⟩)
                  (by decide)
              · exact absurd rfl hb1
              · skip
                exact fin [2, 3, 9] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 9] [11, 4, 12, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨12, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 9] [11, 5, 6, 1, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨9, m3, by decide⟩
                    · exact ⟨2, b9_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨13, m1, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩)
                  (by decide)
            · skip
              exact fin [2, 3, 9] [11, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨9, m3, by decide⟩
                  · exact ⟨2, b9_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨11, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 9] [11, 4, 12, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨9, m3, by decide⟩
                  · exact ⟨2, b9_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨12, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 9] [11, 5, 6, 13] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨9, m3, by decide⟩
                  · exact ⟨2, b9_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨13, m6, by decide⟩
                  · exact ⟨6, b13_6, by decide⟩)
                (by decide)
          · exact absurd rfl hn10
          · skip
            exact fin [2, 3, 9] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨11, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 9] [11, 4, 12, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨12, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 9] [11, 5, 6, 1, 10, 13] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨9, m3, by decide⟩
                · exact ⟨2, b9_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨13, m10, by decide⟩
                · exact ⟨6, b13_6, by decide⟩)
              (by decide)
        · skip
          exact fin [2, 3, 10] [11, 4, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨10, m3, by decide⟩
              · exact ⟨2, b10_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b11_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨4, m9, by decide⟩)
            (by decide)
        · exact absurd rfl hb3
        · skip
          exact fin [2, 3, 12, 6, 1] [11, 4, 5, 13, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨12, m3, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b11_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨13, b5_13, by decide⟩
              · exact ⟨0, b13_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨4, m9, by decide⟩)
            (by decide)
        · skip
          obtain ⟨w, m10, ha10, hb10⟩ := x10
          obtain ⟨hl10, hn10⟩ := r10 w m10
          interval_cases w
          · skip
            obtain ⟨w, m12, ha12, hb12⟩ := x12
            obtain ⟨hl12, hn12⟩ := r12 w m12
            interval_cases w
            · skip
              exact fin [2, 3, 13, 6, 1] [11, 4, 12, 0, 7, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨13, m3, by decide⟩
                  · exact ⟨6, b13_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨0, m12, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨9, b7_9, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m6, ha6, hb6⟩ := x6
              obtain ⟨hl6, hn6⟩ := r6 w m6
              interval_cases w
              · exact absurd rfl ha6
              · exact absurd rfl hb6
              · skip
                exact fin [2, 3, 13, 6] [11, 4, 12, 1, 10, 0, 7] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩
                    · exact ⟨2, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨1, m12, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨0, m10, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 6] [11, 4, 12, 1, 10, 0, 7] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩
                    · exact ⟨3, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨1, m12, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨0, m10, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨4, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨0, m10, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 1] [11, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨1, m12, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨5, m6, by decide⟩)
                  (by decide)
              · exact absurd rfl hn6
              · skip
                exact fin [2, 3, 13, 0, 8] [11, 4, 5, 6, 7, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨8, b0_8, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨5, b4_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨7, m6, by decide⟩
                    · exact ⟨9, b7_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 4, 5, 6, 8, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨5, b4_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨8, m6, by decide⟩
                    · exact ⟨9, b8_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 4, 5, 6, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨5, b4_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨9, m6, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 1] [11, 5, 6, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨1, m12, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 1] [11, 5, 6] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨1, m12, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨11, m6, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨12, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨0, m10, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 6] [11, 4, 12, 1, 10, 0, 7] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨1, m12, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨0, m10, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩)
                  (by decide)
            · skip
              exact fin [2, 4, 12] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨2, m12, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 4, 12] [11, 5, 6, 0, 7, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨3, m12, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨0, b6_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨0, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 12] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨4, m12, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · exact absurd rfl ha12
            · exact absurd rfl hb12
            · skip
              exact fin [2, 4, 12, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨7, m12, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 12, 8] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨8, m12, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 12, 9] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨9, m12, by decide⟩
                  · exact ⟨2, b9_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 13, 6, 1] [11, 4, 12, 10, 0, 7, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨13, m3, by decide⟩
                  · exact ⟨6, b13_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨2, b1_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨10, m12, by decide⟩
                  · exact ⟨0, m10, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨9, b7_9, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 13, 0, 7] [11, 4, 12] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨13, m3, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨11, m12, by decide⟩)
                (by decide)
            · exact absurd rfl hn12
            · skip
              exact fin [2, 4, 12, 13, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨13, m12, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨1, b6_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨3, b10_3, by decide⟩
                  · exact ⟨11, b3_11, by decide⟩)
                (by decide)
          · skip
            exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨1, m10, by decide⟩)
              (by decide)
          · exact absurd rfl ha10
          · exact absurd rfl hb10
          · skip
            exact fin [2, 3, 13, 0, 7] [11, 4, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨5, b4_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨4, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨5, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨6, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 13, 0, 8] [11, 5, 6, 1, 10, 7] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨8, b0_8, by decide⟩
                · exact ⟨2, b8_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨7, m10, by decide⟩
                · exact ⟨1, b7_1, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1, 10, 8] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨8, m10, by decide⟩
                · exact ⟨1, b8_1, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1, 10, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨9, m10, by decide⟩
                · exact ⟨1, b9_1, by decide⟩)
              (by decide)
          · exact absurd rfl hn10
          · skip
            exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨6, b5_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨11, m10, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 13, 0, 7] [11, 4, 12, 6, 1, 10] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨13, m3, by decide⟩
                · exact ⟨0, b13_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨12, b4_12, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨12, m10, by decide⟩)
              (by decide)
          · skip
            obtain ⟨w, m6, ha6, hb6⟩ := x6
            obtain ⟨hl6, hn6⟩ := r6 w m6
            interval_cases w
            · exact absurd rfl ha6
            · exact absurd rfl hb6
            · skip
              exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨2, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨13, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨4, b3_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨3, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨13, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨4, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨13, m10, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 13, 0, 7] [11, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨13, m3, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨5, m6, by decide⟩)
                (by decide)
            · exact absurd rfl hn6
            · skip
              exact fin [2, 3, 13, 0, 8] [11, 4, 5, 6, 7, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨13, m3, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨8, b0_8, by decide⟩
                  · exact ⟨2, b8_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨5, b4_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨7, m6, by decide⟩
                  · exact ⟨9, b7_9, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 13, 0, 7] [11, 4, 5, 6, 8, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨13, m3, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨5, b4_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨8, m6, by decide⟩
                  · exact ⟨9, b8_9, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 3, 13, 0, 7] [11, 4, 5, 6, 9] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨13, m3, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨4, b11_4, by decide⟩
                  · exact ⟨5, b4_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨9, m6, by decide⟩
                  · exact ⟨4, m9, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m1, ha1, hb1⟩ := x1
              obtain ⟨hl1, hn1⟩ := r1 w m1
              interval_cases w
              · skip
                exact fin [2, 4, 12, 6, 10] [11, 5, 13, 0, 7, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨2, b10_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨0, m1, by decide⟩)
                  (by decide)
              · exact absurd rfl hn1
              · exact absurd rfl ha1
              · skip
                exact fin [2, 4, 12, 6, 10] [11, 5, 13, 0, 7, 1, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨2, b10_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨3, m1, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 4, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨5, b4_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨4, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨5, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨6, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 8] [11, 5, 6, 1, 7] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨8, b0_8, by decide⟩
                    · exact ⟨2, b8_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨7, m1, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1, 8] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨8, m1, by decide⟩
                    · exact ⟨1, b8_1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨9, m1, by decide⟩
                    · exact ⟨1, b9_1, by decide⟩)
                  (by decide)
              · exact absurd rfl hb1
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 5, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨11, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 0, 7] [11, 4, 12, 6, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨12, m1, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 6, 10] [11, 5, 13, 0, 7, 1] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨6, b12_6, by decide⟩
                    · exact ⟨10, m6, by decide⟩
                    · exact ⟨2, b10_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨13, b5_13, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨1, b7_1, by decide⟩
                    · exact ⟨13, m1, by decide⟩)
                  (by decide)
            · skip
              exact fin [2, 3, 13, 0, 7] [11, 5, 6] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨3, b2_3, by decide⟩
                  · exact ⟨13, m3, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨2, b7_2, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨6, b5_6, by decide⟩
                  · exact ⟨11, m6, by decide⟩)
                (by decide)
            · skip
              exact fin [2, 4, 12, 6] [11, 5, 13, 0, 7, 1, 10] (by decide) (by decide)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl
                  · exact ⟨4, b2_4, by decide⟩
                  · exact ⟨12, b4_12, by decide⟩
                  · exact ⟨6, b12_6, by decide⟩
                  · exact ⟨12, m6, by decide⟩)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨5, b11_5, by decide⟩
                  · exact ⟨13, b5_13, by decide⟩
                  · exact ⟨0, b13_0, by decide⟩
                  · exact ⟨7, b0_7, by decide⟩
                  · exact ⟨1, b7_1, by decide⟩
                  · exact ⟨10, b1_10, by decide⟩
                  · exact ⟨13, m10, by decide⟩)
                (by decide)
            · skip
              obtain ⟨w, m12, ha12, hb12⟩ := x12
              obtain ⟨hl12, hn12⟩ := r12 w m12
              interval_cases w
              · skip
                exact fin [2, 3, 13, 6] [11, 4, 12, 0, 7, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨0, m12, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨9, b7_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 1] [11, 5, 6, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨1, m12, by decide⟩
                    · exact ⟨2, b1_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12] [11, 5, 6, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨2, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 4, 12] [11, 5, 6, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨4, b3_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨3, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12] [11, 5, 6, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨4, m12, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩)
                  (by decide)
              · exact absurd rfl ha12
              · exact absurd rfl hb12
              · skip
                exact fin [2, 3, 13, 6] [11, 4, 12, 7, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨7, m12, by decide⟩
                    · exact ⟨9, b7_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 6] [11, 4, 12, 8, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨8, m12, by decide⟩
                    · exact ⟨9, b8_9, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 6] [11, 4, 12, 9] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨9, m12, by decide⟩
                    · exact ⟨4, m9, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 4, 12, 10] [11, 5, 6, 13] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨10, m12, by decide⟩
                    · exact ⟨2, b10_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩)
                  (by decide)
              · skip
                exact fin [2, 3, 13, 6] [11, 4, 12] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact ⟨3, b2_3, by decide⟩
                    · exact ⟨13, m3, by decide⟩
                    · exact ⟨6, b13_6, by decide⟩
                    · exact ⟨13, m6, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact ⟨4, b11_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨11, m12, by decide⟩)
                  (by decide)
              · exact absurd rfl hn12
              · skip
                exact fin [2, 4, 12, 13, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨4, b2_4, by decide⟩
                    · exact ⟨12, b4_12, by decide⟩
                    · exact ⟨13, m12, by decide⟩
                    · exact ⟨0, b13_0, by decide⟩
                    · exact ⟨7, b0_7, by decide⟩
                    · exact ⟨2, b7_2, by decide⟩)
                  (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨5, b11_5, by decide⟩
                    · exact ⟨6, b5_6, by decide⟩
                    · exact ⟨1, b6_1, by decide⟩
                    · exact ⟨10, b1_10, by decide⟩
                    · exact ⟨3, b10_3, by decide⟩
                    · exact ⟨11, b3_11, by decide⟩)
                  (by decide)
      · skip
        exact fin [2, 4, 5, 6, 1] [11, 3] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b2_4, by decide⟩
            · exact ⟨5, b4_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨3, m11, by decide⟩
            · exact ⟨11, b3_11, by decide⟩)
          (by decide)
      · exact absurd rfl ha11
      · exact absurd rfl hb11
      · skip
        exact fin [2, 4, 5, 13, 0, 7] [11, 6, 1, 10, 3] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b2_4, by decide⟩
            · exact ⟨5, b4_5, by decide⟩
            · exact ⟨13, b5_13, by decide⟩
            · exact ⟨0, b13_0, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨6, m11, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨10, b1_10, by decide⟩
            · exact ⟨3, b10_3, by decide⟩
            · exact ⟨11, b3_11, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 4, 5, 6, 0, 8] [11, 7, 1, 10, 3] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b2_4, by decide⟩
            · exact ⟨5, b4_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, b6_0, by decide⟩
            · exact ⟨8, b0_8, by decide⟩
            · exact ⟨2, b8_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨7, m11, by decide⟩
            · exact ⟨1, b7_1, by decide⟩
            · exact ⟨10, b1_10, by decide⟩
            · exact ⟨3, b10_3, by decide⟩
            · exact ⟨11, b3_11, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 4, 5, 6, 0, 7] [11, 8, 1, 10, 3] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b2_4, by decide⟩
            · exact ⟨5, b4_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, b6_0, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, m11, by decide⟩
            · exact ⟨1, b8_1, by decide⟩
            · exact ⟨10, b1_10, by decide⟩
            · exact ⟨3, b10_3, by decide⟩
            · exact ⟨11, b3_11, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 4, 5, 6, 0, 7] [11, 9, 1, 10, 3] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b2_4, by decide⟩
            · exact ⟨5, b4_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨0, b6_0, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨9, m11, by decide⟩
            · exact ⟨1, b9_1, by decide⟩
            · exact ⟨10, b1_10, by decide⟩
            · exact ⟨3, b10_3, by decide⟩
            · exact ⟨11, b3_11, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 4, 5, 6, 1] [11, 10, 3] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b2_4, by decide⟩
            · exact ⟨5, b4_5, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨10, m11, by decide⟩
            · exact ⟨3, b10_3, by decide⟩
            · exact ⟨11, b3_11, by decide⟩)
          (by decide)
      · exact absurd rfl hn11
      · skip
        exact fin [2, 4, 5, 13, 0, 7] [11, 12, 6, 1, 10, 3] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b2_4, by decide⟩
            · exact ⟨5, b4_5, by decide⟩
            · exact ⟨13, b5_13, by decide⟩
            · exact ⟨0, b13_0, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨12, m11, by decide⟩
            · exact ⟨6, b12_6, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨10, b1_10, by decide⟩
            · exact ⟨3, b10_3, by decide⟩
            · exact ⟨11, b3_11, by decide⟩)
          (by decide)
      · skip
        obtain ⟨w, m5, ha5, hb5⟩ := x5
        obtain ⟨hl5, hn5⟩ := r5 w m5
        interval_cases w
        · skip
          exact fin [2, 4, 5, 0, 7] [11, 13, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨0, m5, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨13, m11, by decide⟩
              · exact ⟨6, b13_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 12, 6, 0, 7] [11, 5, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨12, b4_12, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨1, m5, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5] [11, 13, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨2, m5, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨13, m11, by decide⟩
              · exact ⟨6, b13_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 12, 6, 1] [11, 5, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨12, b4_12, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨3, m5, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5] [11, 13, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨4, m5, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨13, m11, by decide⟩
              · exact ⟨6, b13_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · exact absurd rfl hn5
        · exact absurd rfl ha5
        · skip
          exact fin [2, 4, 5, 7] [11, 13, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨7, m5, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨13, m11, by decide⟩
              · exact ⟨6, b13_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 8] [11, 13, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨8, m5, by decide⟩
              · exact ⟨2, b8_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨13, m11, by decide⟩
              · exact ⟨6, b13_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 9] [11, 13, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨9, m5, by decide⟩
              · exact ⟨2, b9_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨13, m11, by decide⟩
              · exact ⟨6, b13_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 12, 6, 1] [11, 5, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨12, b4_12, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨10, m5, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 12, 6, 1] [11, 5] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨12, b4_12, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨11, m5, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 5, 12] [11, 13, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨5, b4_5, by decide⟩
              · exact ⟨12, m5, by decide⟩
              · exact ⟨5, b12_5, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨13, m11, by decide⟩
              · exact ⟨6, b13_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · exact absurd rfl hb5
    · skip
      exact fin [2, 12, 6, 1] [11, 4, 5, 13, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨12, m2, by decide⟩
          · exact ⟨6, b12_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b11_4, by decide⟩
          · exact ⟨5, b4_5, by decide⟩
          · exact ⟨13, b5_13, by decide⟩
          · exact ⟨0, b13_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨4, m9, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 13, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨13, m2, by decide⟩
          · exact ⟨0, b13_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
  · skip
    exact fin [2, 4, 12, 6, 1] [11, 5, 13, 0, 7, 9] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, b2_4, by decide⟩
        · exact ⟨12, b4_12, by decide⟩
        · exact ⟨6, b12_6, by decide⟩
        · exact ⟨1, b6_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, b11_5, by decide⟩
        · exact ⟨13, b5_13, by decide⟩
        · exact ⟨0, b13_0, by decide⟩
        · exact ⟨7, b0_7, by decide⟩
        · exact ⟨9, b7_9, by decide⟩
        · exact ⟨5, m9, by decide⟩)
      (by decide)
  · skip
    obtain ⟨w, m12, ha12, hb12⟩ := x12
    obtain ⟨hl12, hn12⟩ := r12 w m12
    interval_cases w
    · skip
      exact fin [2, 4, 12, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨0, m12, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 12, 1] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨1, m12, by decide⟩
          · exact ⟨2, b1_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨6, m9, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 12] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨2, m12, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨6, m9, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 3, 4, 12] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨3, b2_3, by decide⟩
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨3, m12, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨6, m9, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 12] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨4, m12, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨6, m9, by decide⟩)
        (by decide)
    · exact absurd rfl ha12
    · exact absurd rfl hb12
    · skip
      exact fin [2, 4, 12, 7] [11, 5, 6, 0, 8, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨7, m12, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨8, b0_8, by decide⟩
          · exact ⟨9, b8_9, by decide⟩
          · exact ⟨6, m9, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 12, 8] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨8, m12, by decide⟩
          · exact ⟨2, b8_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨6, m9, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 12, 9] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨9, m12, by decide⟩
          · exact ⟨2, b9_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 12, 10] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨10, m12, by decide⟩
          · exact ⟨2, b10_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨6, m9, by decide⟩)
        (by decide)
    · skip
      obtain ⟨w, m3, ha3, hb3⟩ := x3
      obtain ⟨hl3, hn3⟩ := r3 w m3
      interval_cases w
      · skip
        exact fin [2, 3, 0, 7] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨0, m3, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 1] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨2, m3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · exact absurd rfl hn3
      · exact absurd rfl ha3
      · skip
        exact fin [2, 3, 5, 6, 1] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨5, m3, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 6, 1] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨6, m3, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 7] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨7, m3, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 8] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨8, m3, by decide⟩
            · exact ⟨2, b8_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 9] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨9, m3, by decide⟩
            · exact ⟨2, b9_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 10] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨10, m3, by decide⟩
            · exact ⟨2, b10_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
      · exact absurd rfl hb3
      · skip
        obtain ⟨w, m4, ha4, hb4⟩ := x4
        obtain ⟨hl4, hn4⟩ := r4 w m4
        interval_cases w
        · skip
          exact fin [2, 4, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨0, m4, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 1] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨1, m4, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨6, m9, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨2, m4, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨6, m9, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 3, 4] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨4, b3_4, by decide⟩
              · exact ⟨3, m4, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨6, m9, by decide⟩)
            (by decide)
        · exact absurd rfl hn4
        · exact absurd rfl ha4
        · skip
          obtain ⟨w, m13, ha13, hb13⟩ := x13
          obtain ⟨hl13, hn13⟩ := r13 w m13
          interval_cases w
          · exact absurd rfl ha13
          · skip
            exact fin [2, 4, 6, 0, 7] [11, 5, 13, 1, 10, 3] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨1, m13, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨3, b10_3, by decide⟩
                · exact ⟨11, b3_11, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 12, 5, 13] [11, 4, 6, 0, 7, 9] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨12, m3, by decide⟩
                · exact ⟨5, b12_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨2, m13, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨9, b7_9, by decide⟩
                · exact ⟨6, m9, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 6, 1] [11, 5, 13, 3] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨3, m13, by decide⟩
                · exact ⟨11, b3_11, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 3, 12, 6, 1] [11, 4, 5, 13] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨3, b2_3, by decide⟩
                · exact ⟨12, m3, by decide⟩
                · exact ⟨6, b12_6, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b11_4, by decide⟩
                · exact ⟨5, b4_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨4, m13, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 6, 1] [11, 5, 13] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨5, m13, by decide⟩)
              (by decide)
          · exact absurd rfl hb13
          · skip
            exact fin [2, 4, 6, 0, 8] [11, 5, 13, 7, 1, 10, 3] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨8, b0_8, by decide⟩
                · exact ⟨2, b8_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨7, m13, by decide⟩
                · exact ⟨1, b7_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨3, b10_3, by decide⟩
                · exact ⟨11, b3_11, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 6, 0, 7] [11, 5, 13, 8, 1, 10, 3] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨8, m13, by decide⟩
                · exact ⟨1, b8_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨3, b10_3, by decide⟩
                · exact ⟨11, b3_11, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 6, 0, 7] [11, 5, 13, 9, 1, 10, 3] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨0, b6_0, by decide⟩
                · exact ⟨7, b0_7, by decide⟩
                · exact ⟨2, b7_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨9, m13, by decide⟩
                · exact ⟨1, b9_1, by decide⟩
                · exact ⟨10, b1_10, by decide⟩
                · exact ⟨3, b10_3, by decide⟩
                · exact ⟨11, b3_11, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 6, 1] [11, 5, 13, 10, 3] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨10, m13, by decide⟩
                · exact ⟨3, b10_3, by decide⟩
                · exact ⟨11, b3_11, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 6, 1] [11, 5, 13] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨11, m13, by decide⟩)
              (by decide)
          · skip
            exact fin [2, 4, 6, 1] [11, 5, 13, 12] (by decide) (by decide)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨4, b2_4, by decide⟩
                · exact ⟨6, m4, by decide⟩
                · exact ⟨1, b6_1, by decide⟩
                · exact ⟨2, b1_2, by decide⟩)
              (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact ⟨5, b11_5, by decide⟩
                · exact ⟨13, b5_13, by decide⟩
                · exact ⟨12, m13, by decide⟩
                · exact ⟨5, b12_5, by decide⟩)
              (by decide)
          · exact absurd rfl hn13
        · skip
          exact fin [2, 4, 7] [11, 5, 6, 0, 8, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨7, m4, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨8, b0_8, by decide⟩
              · exact ⟨9, b8_9, by decide⟩
              · exact ⟨6, m9, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 8] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨8, m4, by decide⟩
              · exact ⟨2, b8_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨6, m9, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 9] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨9, m4, by decide⟩
              · exact ⟨2, b9_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 4, 10] [11, 5, 6, 0, 7, 9] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨10, m4, by decide⟩
              · exact ⟨2, b10_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨0, b6_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨9, b7_9, by decide⟩
              · exact ⟨6, m9, by decide⟩)
            (by decide)
        · skip
          exact fin [2, 3, 12, 6, 1] [11, 4] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨3, b2_3, by decide⟩
              · exact ⟨12, m3, by decide⟩
              · exact ⟨6, b12_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨2, b1_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨4, b11_4, by decide⟩
              · exact ⟨11, m4, by decide⟩)
            (by decide)
        · exact absurd rfl hb4
        · skip
          exact fin [2, 4, 13, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact ⟨4, b2_4, by decide⟩
              · exact ⟨13, m4, by decide⟩
              · exact ⟨0, b13_0, by decide⟩
              · exact ⟨7, b0_7, by decide⟩
              · exact ⟨2, b7_2, by decide⟩)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨5, b11_5, by decide⟩
              · exact ⟨6, b5_6, by decide⟩
              · exact ⟨1, b6_1, by decide⟩
              · exact ⟨10, b1_10, by decide⟩
              · exact ⟨3, b10_3, by decide⟩
              · exact ⟨11, b3_11, by decide⟩)
            (by decide)
      · skip
        exact fin [2, 3, 13, 0, 7] [11, 4, 12] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨13, m3, by decide⟩
            · exact ⟨0, b13_0, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨12, b4_12, by decide⟩
            · exact ⟨11, m12, by decide⟩)
          (by decide)
    · exact absurd rfl hn12
    · skip
      exact fin [2, 4, 12, 13, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨12, b4_12, by decide⟩
          · exact ⟨13, m12, by decide⟩
          · exact ⟨0, b13_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
  · skip
    exact fin [2, 4, 12, 6, 1] [11, 5, 13, 0, 7, 9] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, b2_4, by decide⟩
        · exact ⟨12, b4_12, by decide⟩
        · exact ⟨6, b12_6, by decide⟩
        · exact ⟨1, b6_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, b11_5, by decide⟩
        · exact ⟨13, b5_13, by decide⟩
        · exact ⟨0, b13_0, by decide⟩
        · exact ⟨7, b0_7, by decide⟩
        · exact ⟨9, b7_9, by decide⟩
        · exact ⟨7, m9, by decide⟩)
      (by decide)
  · skip
    exact fin [2, 4, 12, 6, 1] [11, 5, 13, 0, 8, 9] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, b2_4, by decide⟩
        · exact ⟨12, b4_12, by decide⟩
        · exact ⟨6, b12_6, by decide⟩
        · exact ⟨1, b6_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, b11_5, by decide⟩
        · exact ⟨13, b5_13, by decide⟩
        · exact ⟨0, b13_0, by decide⟩
        · exact ⟨8, b0_8, by decide⟩
        · exact ⟨9, b8_9, by decide⟩
        · exact ⟨8, m9, by decide⟩)
      (by decide)
  · exact absurd rfl hn9
  · skip
    exact fin [2, 4, 12, 6, 1] [11, 5, 13, 0, 7, 9, 10, 3] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, b2_4, by decide⟩
        · exact ⟨12, b4_12, by decide⟩
        · exact ⟨6, b12_6, by decide⟩
        · exact ⟨1, b6_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, b11_5, by decide⟩
        · exact ⟨13, b5_13, by decide⟩
        · exact ⟨0, b13_0, by decide⟩
        · exact ⟨7, b0_7, by decide⟩
        · exact ⟨9, b7_9, by decide⟩
        · exact ⟨10, m9, by decide⟩
        · exact ⟨3, b10_3, by decide⟩
        · exact ⟨11, b3_11, by decide⟩)
      (by decide)
  · skip
    exact fin [2, 4, 12, 6, 1] [11, 5, 13, 0, 7, 9] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, b2_4, by decide⟩
        · exact ⟨12, b4_12, by decide⟩
        · exact ⟨6, b12_6, by decide⟩
        · exact ⟨1, b6_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, b11_5, by decide⟩
        · exact ⟨13, b5_13, by decide⟩
        · exact ⟨0, b13_0, by decide⟩
        · exact ⟨7, b0_7, by decide⟩
        · exact ⟨9, b7_9, by decide⟩
        · exact ⟨11, m9, by decide⟩)
      (by decide)
  · skip
    obtain ⟨w, m4, ha4, hb4⟩ := x4
    obtain ⟨hl4, hn4⟩ := r4 w m4
    interval_cases w
    · skip
      exact fin [2, 4, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨0, m4, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 1] [11, 5, 6, 0, 7, 9, 12] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨1, m4, by decide⟩
          · exact ⟨2, b1_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨12, m9, by decide⟩
          · exact ⟨5, b12_5, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨2, m4, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 3, 4] [11, 5, 6, 0, 7, 9, 12] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨3, b2_3, by decide⟩
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨3, m4, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨12, m9, by decide⟩
          · exact ⟨5, b12_5, by decide⟩)
        (by decide)
    · exact absurd rfl hn4
    · exact absurd rfl ha4
    · skip
      exact fin [2, 4, 6, 1] [11, 5, 13, 0, 7, 9, 12] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨6, m4, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨13, b5_13, by decide⟩
          · exact ⟨0, b13_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨12, m9, by decide⟩
          · exact ⟨5, b12_5, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨7, m4, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 8] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨8, m4, by decide⟩
          · exact ⟨2, b8_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 9] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨9, m4, by decide⟩
          · exact ⟨2, b9_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
    · skip
      exact fin [2, 4, 10] [11, 5, 6, 0, 7, 9, 12] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨10, m4, by decide⟩
          · exact ⟨2, b10_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨0, b6_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨9, b7_9, by decide⟩
          · exact ⟨12, m9, by decide⟩
          · exact ⟨5, b12_5, by decide⟩)
        (by decide)
    · skip
      obtain ⟨w, m3, ha3, hb3⟩ := x3
      obtain ⟨hl3, hn3⟩ := r3 w m3
      interval_cases w
      · skip
        exact fin [2, 3, 0, 7] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨0, m3, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 1] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨1, m3, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨2, m3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · exact absurd rfl hn3
      · exact absurd rfl ha3
      · skip
        exact fin [2, 3, 5, 6, 1] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨5, m3, by decide⟩
            · exact ⟨6, b5_6, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 6, 1] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨6, m3, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 7] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨7, m3, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 8] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨8, m3, by decide⟩
            · exact ⟨2, b8_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 9] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨9, m3, by decide⟩
            · exact ⟨2, b9_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 10] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨10, m3, by decide⟩
            · exact ⟨2, b10_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · exact absurd rfl hb3
      · skip
        exact fin [2, 3, 12, 6, 1] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨12, m3, by decide⟩
            · exact ⟨6, b12_6, by decide⟩
            · exact ⟨1, b6_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
      · skip
        exact fin [2, 3, 13, 0, 7] [11, 4] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨3, b2_3, by decide⟩
            · exact ⟨13, m3, by decide⟩
            · exact ⟨0, b13_0, by decide⟩
            · exact ⟨7, b0_7, by decide⟩
            · exact ⟨2, b7_2, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨4, b11_4, by decide⟩
            · exact ⟨11, m4, by decide⟩)
          (by decide)
    · exact absurd rfl hb4
    · skip
      exact fin [2, 4, 13, 0, 7] [11, 5, 6, 1, 10, 3] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b2_4, by decide⟩
          · exact ⟨13, m4, by decide⟩
          · exact ⟨0, b13_0, by decide⟩
          · exact ⟨7, b0_7, by decide⟩
          · exact ⟨2, b7_2, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, b11_5, by decide⟩
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨10, b1_10, by decide⟩
          · exact ⟨3, b10_3, by decide⟩
          · exact ⟨11, b3_11, by decide⟩)
        (by decide)
  · skip
    exact fin [2, 4, 12, 6, 1] [11, 5, 13, 0, 7, 9] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, b2_4, by decide⟩
        · exact ⟨12, b4_12, by decide⟩
        · exact ⟨6, b12_6, by decide⟩
        · exact ⟨1, b6_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨5, b11_5, by decide⟩
        · exact ⟨13, b5_13, by decide⟩
        · exact ⟨0, b13_0, by decide⟩
        · exact ⟨7, b0_7, by decide⟩
        · exact ⟨9, b7_9, by decide⟩
        · exact ⟨13, m9, by decide⟩)
      (by decide)
