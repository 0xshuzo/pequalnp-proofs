import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28892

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

end PEqualNP.Outside.L_lib_28892

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28892 : (
  let N : List (List ℕ) := [[1, 6], [2, 6, 7], [3, 7], [5, 8], [2, 3], [0, 9], [4, 7], [4, 8], [4, 9], [0, 4, 8]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have b0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 1 (by decide)
  have b0_6 : 6 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 6 (by decide)
  have b1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by decide)
  have b1_6 : 6 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 6 (by decide)
  have b1_7 : 7 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 7 (by decide)
  have b2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by decide)
  have b2_7 : 7 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 7 (by decide)
  have b3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 5 (by decide)
  have b3_8 : 8 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 8 (by decide)
  have b4_2 : 2 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 2 (by decide)
  have b4_3 : 3 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 3 (by decide)
  have b5_0 : 0 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 0 (by decide)
  have b5_9 : 9 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 9 (by decide)
  have b6_4 : 4 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 4 (by decide)
  have b6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 7 (by decide)
  have b7_4 : 4 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 4 (by decide)
  have b7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by decide)
  have b8_4 : 4 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 4 (by decide)
  have b8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by decide)
  have b9_0 : 0 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 0 (by decide)
  have b9_4 : 4 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 4 (by decide)
  have b9_8 : 8 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 8 (by decide)
  have x0 := PEqualNP.Outside.L_lib_28892.extra (M.getD 0 []) 1 6 (hM 0 (by norm_num)).2.2
  have r0 := (hM 0 (by norm_num)).2.1
  have x2 := PEqualNP.Outside.L_lib_28892.extra (M.getD 2 []) 3 7 (hM 2 (by norm_num)).2.2
  have r2 := (hM 2 (by norm_num)).2.1
  have x3 := PEqualNP.Outside.L_lib_28892.extra (M.getD 3 []) 5 8 (hM 3 (by norm_num)).2.2
  have r3 := (hM 3 (by norm_num)).2.1
  have x4 := PEqualNP.Outside.L_lib_28892.extra (M.getD 4 []) 2 3 (hM 4 (by norm_num)).2.2
  have r4 := (hM 4 (by norm_num)).2.1
  have x5 := PEqualNP.Outside.L_lib_28892.extra (M.getD 5 []) 0 9 (hM 5 (by norm_num)).2.2
  have r5 := (hM 5 (by norm_num)).2.1
  have x6 := PEqualNP.Outside.L_lib_28892.extra (M.getD 6 []) 4 7 (hM 6 (by norm_num)).2.2
  have r6 := (hM 6 (by norm_num)).2.1
  have x7 := PEqualNP.Outside.L_lib_28892.extra (M.getD 7 []) 4 8 (hM 7 (by norm_num)).2.2
  have r7 := (hM 7 (by norm_num)).2.1
  have x8 := PEqualNP.Outside.L_lib_28892.extra (M.getD 8 []) 4 9 (hM 8 (by norm_num)).2.2
  have r8 := (hM 8 (by norm_num)).2.1
  have fin : ∀ X Y : List ℕ, 0 ∈ X → 4 ∈ Y →
      (∀ v, v ∈ X → ∃ w, w ∈ M.getD v [] ∧ w ∈ X) → (∀ v, v ∈ Y → ∃ w, w ∈ M.getD v [] ∧ w ∈ Y) →
      (∀ z ∈ X, z ∉ Y) → ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
    intro X Y hsX htY hX hY hd
    obtain ⟨p, hp0, hp⟩ := PEqualNP.Outside.L_lib_28892.walk M X 0 hsX hX
    obtain ⟨q, hq0, hq⟩ := PEqualNP.Outside.L_lib_28892.walk M Y 4 htY hY
    exact ⟨p, q, hp0, hq0, fun i => ⟨(hp i).1, (hq i).1⟩, fun i j h => hd (p i) (hp i).2 (h ▸ (hq j).2)⟩
  clear hM hlen
  obtain ⟨w, m2, ha2, hb2⟩ := x2
  obtain ⟨hl2, hn2⟩ := r2 w m2
  interval_cases w
  · skip
    exact fin [0, 1, 2] [4, 3, 8] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, b0_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩
        · exact ⟨0, m2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, b4_3, by decide⟩
        · exact ⟨8, b3_8, by decide⟩
        · exact ⟨4, b8_4, by decide⟩)
      (by decide)
  · skip
    exact fin [0, 1, 2] [4, 3, 8] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, b0_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩
        · exact ⟨1, m2, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, b4_3, by decide⟩
        · exact ⟨8, b3_8, by decide⟩
        · exact ⟨4, b8_4, by decide⟩)
      (by decide)
  · exact absurd rfl hn2
  · exact absurd rfl ha2
  · skip
    exact fin [0, 1, 7, 8, 9] [4, 2] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, b0_1, by decide⟩
        · exact ⟨7, b1_7, by decide⟩
        · exact ⟨8, b7_8, by decide⟩
        · exact ⟨9, b8_9, by decide⟩
        · exact ⟨0, b9_0, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨2, b4_2, by decide⟩
        · exact ⟨4, m2, by decide⟩)
      (by decide)
  · skip
    exact fin [0, 1, 2, 5] [4, 3, 8] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, b0_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩
        · exact ⟨5, m2, by decide⟩
        · exact ⟨0, b5_0, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, b4_3, by decide⟩
        · exact ⟨8, b3_8, by decide⟩
        · exact ⟨4, b8_4, by decide⟩)
      (by decide)
  · skip
    exact fin [0, 1, 7, 8, 9] [4, 2, 6] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, b0_1, by decide⟩
        · exact ⟨7, b1_7, by decide⟩
        · exact ⟨8, b7_8, by decide⟩
        · exact ⟨9, b8_9, by decide⟩
        · exact ⟨0, b9_0, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨2, b4_2, by decide⟩
        · exact ⟨6, m2, by decide⟩
        · exact ⟨4, b6_4, by decide⟩)
      (by decide)
  · exact absurd rfl hb2
  · skip
    obtain ⟨w, m7, ha7, hb7⟩ := x7
    obtain ⟨hl7, hn7⟩ := r7 w m7
    interval_cases w
    · skip
      exact fin [0, 1, 7] [4, 2, 8] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩
          · exact ⟨0, m7, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨2, b4_2, by decide⟩
          · exact ⟨8, m2, by decide⟩
          · exact ⟨4, b8_4, by decide⟩)
        (by decide)
    · skip
      exact fin [0, 1, 7] [4, 2, 8] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩
          · exact ⟨1, m7, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨2, b4_2, by decide⟩
          · exact ⟨8, m2, by decide⟩
          · exact ⟨4, b8_4, by decide⟩)
        (by decide)
    · skip
      exact fin [0, 1, 2, 7] [4, 3, 8] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨2, b1_2, by decide⟩
          · exact ⟨7, b2_7, by decide⟩
          · exact ⟨2, m7, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨3, b4_3, by decide⟩
          · exact ⟨8, b3_8, by decide⟩
          · exact ⟨4, b8_4, by decide⟩)
        (by decide)
    · skip
      exact fin [0, 1, 7, 3, 5] [4, 2, 8] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩
          · exact ⟨3, m7, by decide⟩
          · exact ⟨5, b3_5, by decide⟩
          · exact ⟨0, b5_0, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨2, b4_2, by decide⟩
          · exact ⟨8, m2, by decide⟩
          · exact ⟨4, b8_4, by decide⟩)
        (by decide)
    · exact absurd rfl ha7
    · skip
      exact fin [0, 1, 7, 5] [4, 2, 8] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩
          · exact ⟨5, m7, by decide⟩
          · exact ⟨0, b5_0, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨2, b4_2, by decide⟩
          · exact ⟨8, m2, by decide⟩
          · exact ⟨4, b8_4, by decide⟩)
        (by decide)
    · skip
      exact fin [0, 6, 7] [4, 2, 8] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨6, b0_6, by decide⟩
          · exact ⟨7, b6_7, by decide⟩
          · exact ⟨6, m7, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨2, b4_2, by decide⟩
          · exact ⟨8, m2, by decide⟩
          · exact ⟨4, b8_4, by decide⟩)
        (by decide)
    · exact absurd rfl hn7
    · exact absurd rfl hb7
    · skip
      exact fin [0, 1, 7, 9] [4, 2, 8] (by decide) (by decide)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨1, b0_1, by decide⟩
          · exact ⟨7, b1_7, by decide⟩
          · exact ⟨9, m7, by decide⟩
          · exact ⟨0, b9_0, by decide⟩)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨2, b4_2, by decide⟩
          · exact ⟨8, m2, by decide⟩
          · exact ⟨4, b8_4, by decide⟩)
        (by decide)
  · skip
    exact fin [0, 1, 2, 9] [4, 3, 8] (by decide) (by decide)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, b0_1, by decide⟩
        · exact ⟨2, b1_2, by decide⟩
        · exact ⟨9, m2, by decide⟩
        · exact ⟨0, b9_0, by decide⟩)
      (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨3, b4_3, by decide⟩
        · exact ⟨8, b3_8, by decide⟩
        · exact ⟨4, b8_4, by decide⟩)
      (by decide)
