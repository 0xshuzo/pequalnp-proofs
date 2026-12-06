import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28959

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

end PEqualNP.Outside.L_lib_28959

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28959 : (
  let N : List (List ℕ) := [[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have b0_5 : 5 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 5 (by decide)
  have b0_6 : 6 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 6 (by decide)
  have b1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by decide)
  have b1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by decide)
  have b2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by decide)
  have b2_7 : 7 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 7 (by decide)
  have b3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by decide)
  have b3_8 : 8 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 8 (by decide)
  have b4_0 : 0 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 0 (by decide)
  have b4_9 : 9 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 9 (by decide)
  have b5_1 : 1 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 1 (by decide)
  have b5_2 : 2 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 2 (by decide)
  have b5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by decide)
  have b6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by decide)
  have b6_2 : 2 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 2 (by decide)
  have b7_3 : 3 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 3 (by decide)
  have b7_4 : 4 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 4 (by decide)
  have b8_0 : 0 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 0 (by decide)
  have b8_4 : 4 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 4 (by decide)
  have b9_0 : 0 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 0 (by decide)
  have b9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by decide)
  have x0 := PEqualNP.Outside.L_lib_28959.extra (M.getD 0 []) 5 6 (hM 0 (by norm_num)).2.2
  have r0 := (hM 0 (by norm_num)).2.1
  have x1 := PEqualNP.Outside.L_lib_28959.extra (M.getD 1 []) 2 3 (hM 1 (by norm_num)).2.2
  have r1 := (hM 1 (by norm_num)).2.1
  have x2 := PEqualNP.Outside.L_lib_28959.extra (M.getD 2 []) 3 7 (hM 2 (by norm_num)).2.2
  have r2 := (hM 2 (by norm_num)).2.1
  have x3 := PEqualNP.Outside.L_lib_28959.extra (M.getD 3 []) 4 8 (hM 3 (by norm_num)).2.2
  have r3 := (hM 3 (by norm_num)).2.1
  have x4 := PEqualNP.Outside.L_lib_28959.extra (M.getD 4 []) 0 9 (hM 4 (by norm_num)).2.2
  have r4 := (hM 4 (by norm_num)).2.1
  have x6 := PEqualNP.Outside.L_lib_28959.extra (M.getD 6 []) 1 2 (hM 6 (by norm_num)).2.2
  have r6 := (hM 6 (by norm_num)).2.1
  have x7 := PEqualNP.Outside.L_lib_28959.extra (M.getD 7 []) 3 4 (hM 7 (by norm_num)).2.2
  have r7 := (hM 7 (by norm_num)).2.1
  have x8 := PEqualNP.Outside.L_lib_28959.extra (M.getD 8 []) 0 4 (hM 8 (by norm_num)).2.2
  have r8 := (hM 8 (by norm_num)).2.1
  have x9 := PEqualNP.Outside.L_lib_28959.extra (M.getD 9 []) 0 1 (hM 9 (by norm_num)).2.2
  have r9 := (hM 9 (by norm_num)).2.1
  have fin : ∀ X Y : List ℕ, 3 ∈ X → 5 ∈ Y →
      (∀ v, v ∈ X → ∃ w, w ∈ M.getD v [] ∧ w ∈ X) → (∀ v, v ∈ Y → ∃ w, w ∈ M.getD v [] ∧ w ∈ Y) →
      (∀ z ∈ X, z ∉ Y) → ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
    intro X Y hsX htY hX hY hd
    obtain ⟨p, hp0, hp⟩ := PEqualNP.Outside.L_lib_28959.walk M X 3 hsX hX
    obtain ⟨q, hq0, hq⟩ := PEqualNP.Outside.L_lib_28959.walk M Y 5 htY hY
    exact ⟨p, q, hp0, hq0, fun i => ⟨(hp i).1, (hq i).1⟩, fun i j h => hd (p i) (hp i).2 (h ▸ (hq j).2)⟩
  clear hM hlen
  obtain ⟨w, m7, ha7, hb7⟩ := x7
  obtain ⟨hl7, hn7⟩ := r7 w m7
  interval_cases w
  · skip
    exact fin [3, 4, 9, 1] [5, 2, 7, 0] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨4, b3_4, by decide⟩
        · exact ⟨9, b4_9, by decide⟩
        · exact ⟨1, b9_1, by decide⟩
        · exact ⟨3, b1_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨2, b5_2, by decide⟩
        · exact ⟨7, b2_7, by decide⟩
        · exact ⟨0, m7, by decide⟩
        · exact ⟨5, b0_5, by decide⟩)
      (by decide)
  · skip
    obtain ⟨w, m6, ha6, hb6⟩ := x6
    obtain ⟨hl6, hn6⟩ := r6 w m6
    interval_cases w
    · skip
      exact fin [3, 4, 0, 6] [5, 1, 2, 7] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨0, b4_0, by decide⟩
          · exact ⟨6, b0_6, by decide⟩
          · exact ⟨0, m6, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨1, m7, by decide⟩)
        (by decide)
    · exact absurd rfl ha6
    · exact absurd rfl hb6
    · skip
      exact fin [3, 4, 0, 6] [5, 1, 2, 7] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨0, b4_0, by decide⟩
          · exact ⟨6, b0_6, by decide⟩
          · exact ⟨3, m6, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨1, m7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4, 0, 6] [5, 1, 2, 7] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨0, b4_0, by decide⟩
          · exact ⟨6, b0_6, by decide⟩
          · exact ⟨4, m6, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨1, m7, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4, 9, 1] [5, 6] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨9, b4_9, by decide⟩
          · exact ⟨1, b9_1, by decide⟩
          · exact ⟨3, b1_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨5, m6, by decide⟩)
        (by decide)
    · exact absurd rfl hn6
    · skip
      obtain ⟨w, m2, ha2, hb2⟩ := x2
      obtain ⟨hl2, hn2⟩ := r2 w m2
      interval_cases w
      · skip
        exact fin [3, 4, 9, 1] [5, 2, 0] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨9, b4_9, by decide⟩
            · exact ⟨1, b9_1, by decide⟩
            · exact ⟨3, b1_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨2, b5_2, by decide⟩
            · exact ⟨0, m2, by decide⟩
            · exact ⟨5, b0_5, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 0, 6, 7] [5, 1, 2] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨0, b4_0, by decide⟩
            · exact ⟨6, b0_6, by decide⟩
            · exact ⟨7, m6, by decide⟩
            · exact ⟨3, b7_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨1, b5_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨1, m2, by decide⟩)
          (by decide)
      · exact absurd rfl hn2
      · exact absurd rfl ha2
      · skip
        exact fin [3, 8, 0, 6, 7] [5, 1, 2, 4, 9] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨8, b3_8, by decide⟩
            · exact ⟨0, b8_0, by decide⟩
            · exact ⟨6, b0_6, by decide⟩
            · exact ⟨7, m6, by decide⟩
            · exact ⟨3, b7_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, b5_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨4, m2, by decide⟩
            · exact ⟨9, b4_9, by decide⟩
            · exact ⟨1, b9_1, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 9, 1] [5, 2] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨9, b4_9, by decide⟩
            · exact ⟨1, b9_1, by decide⟩
            · exact ⟨3, b1_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨2, b5_2, by decide⟩
            · exact ⟨5, m2, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 9, 1] [5, 2, 6] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨9, b4_9, by decide⟩
            · exact ⟨1, b9_1, by decide⟩
            · exact ⟨3, b1_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨2, b5_2, by decide⟩
            · exact ⟨6, m2, by decide⟩
            · exact ⟨2, b6_2, by decide⟩)
          (by decide)
      · exact absurd rfl hb2
      · skip
        exact fin [3, 4, 9, 1] [5, 2, 8, 0] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨9, b4_9, by decide⟩
            · exact ⟨1, b9_1, by decide⟩
            · exact ⟨3, b1_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨2, b5_2, by decide⟩
            · exact ⟨8, m2, by decide⟩
            · exact ⟨0, b8_0, by decide⟩
            · exact ⟨5, b0_5, by decide⟩)
          (by decide)
      · skip
        exact fin [3, 4, 0, 6, 7] [5, 1, 2, 9] (by decide) (by decide)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨4, b3_4, by decide⟩
            · exact ⟨0, b4_0, by decide⟩
            · exact ⟨6, b0_6, by decide⟩
            · exact ⟨7, m6, by decide⟩
            · exact ⟨3, b7_3, by decide⟩)
          (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨1, b5_1, by decide⟩
            · exact ⟨2, b1_2, by decide⟩
            · exact ⟨9, m2, by decide⟩
            · exact ⟨1, b9_1, by decide⟩)
          (by decide)
    · skip
      exact fin [3, 4, 9, 1] [5, 6, 8, 0] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨9, b4_9, by decide⟩
          · exact ⟨1, b9_1, by decide⟩
          · exact ⟨3, b1_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨6, b5_6, by decide⟩
          · exact ⟨8, m6, by decide⟩
          · exact ⟨0, b8_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4, 0, 6, 9] [5, 1, 2, 7] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨0, b4_0, by decide⟩
          · exact ⟨6, b0_6, by decide⟩
          · exact ⟨9, m6, by decide⟩
          · exact ⟨0, b9_0, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨1, m7, by decide⟩)
        (by decide)
  · skip
    exact fin [3, 4, 9, 1] [5, 2, 7] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨4, b3_4, by decide⟩
        · exact ⟨9, b4_9, by decide⟩
        · exact ⟨1, b9_1, by decide⟩
        · exact ⟨3, b1_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨2, b5_2, by decide⟩
        · exact ⟨7, b2_7, by decide⟩
        · exact ⟨2, m7, by decide⟩)
      (by decide)
  · exact absurd rfl ha7
  · exact absurd rfl hb7
  · skip
    exact fin [3, 4, 9, 1] [5, 2, 7] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨4, b3_4, by decide⟩
        · exact ⟨9, b4_9, by decide⟩
        · exact ⟨1, b9_1, by decide⟩
        · exact ⟨3, b1_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨2, b5_2, by decide⟩
        · exact ⟨7, b2_7, by decide⟩
        · exact ⟨5, m7, by decide⟩)
      (by decide)
  · skip
    exact fin [3, 4, 9, 1] [5, 2, 7, 6] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨4, b3_4, by decide⟩
        · exact ⟨9, b4_9, by decide⟩
        · exact ⟨1, b9_1, by decide⟩
        · exact ⟨3, b1_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨2, b5_2, by decide⟩
        · exact ⟨7, b2_7, by decide⟩
        · exact ⟨6, m7, by decide⟩
        · exact ⟨2, b6_2, by decide⟩)
      (by decide)
  · exact absurd rfl hn7
  · skip
    exact fin [3, 4, 9, 1] [5, 2, 7, 8, 0] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨4, b3_4, by decide⟩
        · exact ⟨9, b4_9, by decide⟩
        · exact ⟨1, b9_1, by decide⟩
        · exact ⟨3, b1_3, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, b5_2, by decide⟩
        · exact ⟨7, b2_7, by decide⟩
        · exact ⟨8, m7, by decide⟩
        · exact ⟨0, b8_0, by decide⟩
        · exact ⟨5, b0_5, by decide⟩)
      (by decide)
  · skip
    obtain ⟨w, m4, ha4, hb4⟩ := x4
    obtain ⟨hl4, hn4⟩ := r4 w m4
    interval_cases w
    · exact absurd rfl ha4
    · skip
      exact fin [3, 4, 1] [5, 2, 7, 9, 0] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨1, m4, by decide⟩
          · exact ⟨3, b1_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨2, b5_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨9, m7, by decide⟩
          · exact ⟨0, b9_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 8, 0, 6, 1] [5, 2, 7, 4] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨8, b3_8, by decide⟩
          · exact ⟨0, b8_0, by decide⟩
          · exact ⟨6, b0_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨3, b1_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨2, b5_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨4, b7_4, by decide⟩
          · exact ⟨2, m4, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4] [5, 1, 2, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨3, m4, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨9, m7, by decide⟩
          · exact ⟨1, b9_1, by decide⟩)
        (by decide)
    · exact absurd rfl hn4
    · skip
      exact fin [3, 8, 0, 6, 1] [5, 2, 7, 4] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨8, b3_8, by decide⟩
          · exact ⟨0, b8_0, by decide⟩
          · exact ⟨6, b0_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨3, b1_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨2, b5_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨4, b7_4, by decide⟩
          · exact ⟨5, m4, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4, 6, 1] [5, 2, 7, 9, 0] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨6, m4, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨3, b1_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨2, b5_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨9, m7, by decide⟩
          · exact ⟨0, b9_0, by decide⟩
          · exact ⟨5, b0_5, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 8, 0, 6, 1] [5, 2, 7, 4] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨8, b3_8, by decide⟩
          · exact ⟨0, b8_0, by decide⟩
          · exact ⟨6, b0_6, by decide⟩
          · exact ⟨1, b6_1, by decide⟩
          · exact ⟨3, b1_3, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨2, b5_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨4, b7_4, by decide⟩
          · exact ⟨7, m4, by decide⟩)
        (by decide)
    · skip
      exact fin [3, 4, 8] [5, 1, 2, 7, 9] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨4, b3_4, by decide⟩
          · exact ⟨8, m4, by decide⟩
          · exact ⟨4, b8_4, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, b5_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨9, m7, by decide⟩
          · exact ⟨1, b9_1, by decide⟩)
        (by decide)
    · exact absurd rfl hb4
