import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27007

noncomputable def y (p q : ℕ → ℕ) (v : ℕ) : ℕ := by
  classical
  exact if ∃ i, p i = v then 1 else if ∃ j, q j = v then 2 else 0

theorem ylt (p q : ℕ → ℕ) (v : ℕ) : y p q v < 3 := by
  by_cases h1 : ∃ i, p i = v <;> by_cases h2 : ∃ j, q j = v <;> simp [y, h1, h2]

theorem y1 (p q : ℕ → ℕ) (v : ℕ) (h : ∃ i, p i = v) : y p q v = 1 := by
  simp [y, h]

theorem y2 (p q : ℕ → ℕ) (v : ℕ) (hd : ∀ i j, p i ≠ q j) (h : ∃ j, q j = v) : y p q v = 2 := by
  have h1 : ¬ ∃ i, p i = v := by
    rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := h
    exact hd i j (hi.trans hj.symm)
  simp [y, h1, h]

theorem y1' (p q : ℕ → ℕ) (v : ℕ) (h : y p q v = 1) : ∃ i, p i = v := by
  by_cases h1 : ∃ i, p i = v
  · exact h1
  · by_cases h2 : ∃ j, q j = v <;> simp [y, h1, h2] at h

theorem y2' (p q : ℕ → ℕ) (v : ℕ) (h : y p q v = 2) : ∃ j, q j = v := by
  by_cases h1 : ∃ i, p i = v
  · simp [y, h1] at h
  · by_cases h2 : ∃ j, q j = v
    · exact h2
    · simp [y, h1, h2] at h

theorem sus1 (N : List (List ℕ)) (p q : ℕ → ℕ) (hs : ∀ i, p (i + 1) ∈ N.getD (p i) []) (v : ℕ) (L : List ℕ)
    (hL : N.getD v [] = L) (h : y p q v = 1) : ∃ w ∈ L, y p q w = 1 := by
  obtain ⟨i, hi⟩ := y1' p q v h
  refine ⟨p (i + 1), ?_, y1 p q _ ⟨i + 1, rfl⟩⟩
  rw [← hL, ← hi]
  exact hs i

theorem sus2 (N : List (List ℕ)) (p q : ℕ → ℕ) (hd : ∀ i j, p i ≠ q j) (hs : ∀ i, q (i + 1) ∈ N.getD (q i) [])
    (v : ℕ) (L : List ℕ) (hL : N.getD v [] = L) (h : y p q v = 2) : ∃ w ∈ L, y p q w = 2 := by
  obtain ⟨i, hi⟩ := y2' p q v h
  refine ⟨q (i + 1), ?_, y2 p q _ hd ⟨i + 1, rfl⟩⟩
  rw [← hL, ← hi]
  exact hs i

set_option synthInstance.maxSize 10000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem key : ¬ (∃ x0, x0 < 3 ∧ x0 = 1 ∧ ∃ x4, x4 < 3 ∧ x4 = 2 ∧ ∃ x8, x8 < 3 ∧ ∃ x5, x5 < 3 ∧ ∃ x1, x1 < 3 ∧ (x0 = 1 → x1 = 1 ∨ x5 = 1 ∨ x8 = 1) ∧ (x0 = 2 → x1 = 2 ∨ x5 = 2 ∨ x8 = 2) ∧ ∃ x2, x2 < 3 ∧ (x1 = 1 → x2 = 1 ∨ x5 = 1) ∧ (x1 = 2 → x2 = 2 ∨ x5 = 2) ∧ ∃ x6, x6 < 3 ∧ (x5 = 1 → x6 = 1 ∨ x8 = 1) ∧ (x5 = 2 → x6 = 2 ∨ x8 = 2) ∧ ∃ x3, x3 < 3 ∧ (x2 = 1 → x3 = 1 ∨ x5 = 1 ∨ x6 = 1) ∧ (x2 = 2 → x3 = 2 ∨ x5 = 2 ∨ x6 = 2) ∧ (x4 = 1 → x1 = 1 ∨ x2 = 1 ∨ x3 = 1) ∧ (x4 = 2 → x1 = 2 ∨ x2 = 2 ∨ x3 = 2) ∧ ∃ x7, x7 < 3 ∧ (x3 = 1 → x0 = 1 ∨ x7 = 1) ∧ (x3 = 2 → x0 = 2 ∨ x7 = 2) ∧ ∃ x9, x9 < 3 ∧ (x6 = 1 → x7 = 1 ∨ x9 = 1) ∧ (x6 = 2 → x7 = 2 ∨ x9 = 2) ∧ (x8 = 1 → x4 = 1 ∨ x6 = 1 ∨ x9 = 1) ∧ (x8 = 2 → x4 = 2 ∨ x6 = 2 ∨ x9 = 2) ∧ ∃ x10, x10 < 3 ∧ (x7 = 1 → x0 = 1 ∨ x10 = 1) ∧ (x7 = 2 → x0 = 2 ∨ x10 = 2) ∧ (x9 = 1 → x4 = 1 ∨ x10 = 1) ∧ (x9 = 2 → x4 = 2 ∨ x10 = 2) ∧ (x10 = 1 → x0 = 1 ∨ x4 = 1) ∧ (x10 = 2 → x0 = 2 ∨ x4 = 2) ∧ True) := by
  decide +kernel

end PEqualNP.Outside.L_lib_27007

theorem PEqualNP.Outside.L_lib_27007 : (let N : List (List ℕ) := [[1, 5, 8], [2, 5], [3, 5, 6], [0, 7], [1, 2, 3], [6, 8], [7, 9], [0, 10], [4, 6, 9], [4, 10], [0, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hs, hd⟩
  have hs1 := fun i => (hs i).1
  have hs2 := fun i => (hs i).2
  have c1_0 : PEqualNP.Outside.L_lib_27007.y p q 0 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 1 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 5 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 8 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 0 [1, 5, 8] rfl
  have c2_0 : PEqualNP.Outside.L_lib_27007.y p q 0 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 1 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 5 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 8 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 0 [1, 5, 8] rfl
  have c1_1 : PEqualNP.Outside.L_lib_27007.y p q 1 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 2 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 5 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 1 [2, 5] rfl
  have c2_1 : PEqualNP.Outside.L_lib_27007.y p q 1 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 2 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 5 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 1 [2, 5] rfl
  have c1_2 : PEqualNP.Outside.L_lib_27007.y p q 2 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 3 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 5 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 6 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 2 [3, 5, 6] rfl
  have c2_2 : PEqualNP.Outside.L_lib_27007.y p q 2 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 3 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 5 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 6 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 2 [3, 5, 6] rfl
  have c1_3 : PEqualNP.Outside.L_lib_27007.y p q 3 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 0 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 7 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 3 [0, 7] rfl
  have c2_3 : PEqualNP.Outside.L_lib_27007.y p q 3 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 0 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 7 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 3 [0, 7] rfl
  have c1_4 : PEqualNP.Outside.L_lib_27007.y p q 4 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 1 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 2 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 3 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 4 [1, 2, 3] rfl
  have c2_4 : PEqualNP.Outside.L_lib_27007.y p q 4 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 1 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 2 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 3 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 4 [1, 2, 3] rfl
  have c1_5 : PEqualNP.Outside.L_lib_27007.y p q 5 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 6 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 8 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 5 [6, 8] rfl
  have c2_5 : PEqualNP.Outside.L_lib_27007.y p q 5 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 6 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 8 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 5 [6, 8] rfl
  have c1_6 : PEqualNP.Outside.L_lib_27007.y p q 6 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 7 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 9 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 6 [7, 9] rfl
  have c2_6 : PEqualNP.Outside.L_lib_27007.y p q 6 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 7 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 9 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 6 [7, 9] rfl
  have c1_7 : PEqualNP.Outside.L_lib_27007.y p q 7 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 0 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 10 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 7 [0, 10] rfl
  have c2_7 : PEqualNP.Outside.L_lib_27007.y p q 7 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 0 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 10 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 7 [0, 10] rfl
  have c1_8 : PEqualNP.Outside.L_lib_27007.y p q 8 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 4 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 6 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 9 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 8 [4, 6, 9] rfl
  have c2_8 : PEqualNP.Outside.L_lib_27007.y p q 8 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 4 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 6 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 9 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 8 [4, 6, 9] rfl
  have c1_9 : PEqualNP.Outside.L_lib_27007.y p q 9 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 4 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 10 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 9 [4, 10] rfl
  have c2_9 : PEqualNP.Outside.L_lib_27007.y p q 9 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 4 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 10 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 9 [4, 10] rfl
  have c1_10 : PEqualNP.Outside.L_lib_27007.y p q 10 = 1 → (PEqualNP.Outside.L_lib_27007.y p q 0 = 1 ∨ PEqualNP.Outside.L_lib_27007.y p q 4 = 1) := by simpa using PEqualNP.Outside.L_lib_27007.sus1 _ p q hs1 10 [0, 4] rfl
  have c2_10 : PEqualNP.Outside.L_lib_27007.y p q 10 = 2 → (PEqualNP.Outside.L_lib_27007.y p q 0 = 2 ∨ PEqualNP.Outside.L_lib_27007.y p q 4 = 2) := by simpa using PEqualNP.Outside.L_lib_27007.sus2 _ p q hd hs2 10 [0, 4] rfl
  exact PEqualNP.Outside.L_lib_27007.key ⟨PEqualNP.Outside.L_lib_27007.y p q 0, PEqualNP.Outside.L_lib_27007.ylt p q 0, PEqualNP.Outside.L_lib_27007.y1 p q 0 ⟨0, hp0⟩, PEqualNP.Outside.L_lib_27007.y p q 4, PEqualNP.Outside.L_lib_27007.ylt p q 4, PEqualNP.Outside.L_lib_27007.y2 p q 4 hd ⟨0, hq0⟩, PEqualNP.Outside.L_lib_27007.y p q 8, PEqualNP.Outside.L_lib_27007.ylt p q 8, PEqualNP.Outside.L_lib_27007.y p q 5, PEqualNP.Outside.L_lib_27007.ylt p q 5, PEqualNP.Outside.L_lib_27007.y p q 1, PEqualNP.Outside.L_lib_27007.ylt p q 1, c1_0, c2_0, PEqualNP.Outside.L_lib_27007.y p q 2, PEqualNP.Outside.L_lib_27007.ylt p q 2, c1_1, c2_1, PEqualNP.Outside.L_lib_27007.y p q 6, PEqualNP.Outside.L_lib_27007.ylt p q 6, c1_5, c2_5, PEqualNP.Outside.L_lib_27007.y p q 3, PEqualNP.Outside.L_lib_27007.ylt p q 3, c1_2, c2_2, c1_4, c2_4, PEqualNP.Outside.L_lib_27007.y p q 7, PEqualNP.Outside.L_lib_27007.ylt p q 7, c1_3, c2_3, PEqualNP.Outside.L_lib_27007.y p q 9, PEqualNP.Outside.L_lib_27007.ylt p q 9, c1_6, c2_6, c1_8, c2_8, PEqualNP.Outside.L_lib_27007.y p q 10, PEqualNP.Outside.L_lib_27007.ylt p q 10, c1_7, c2_7, c1_9, c2_9, c1_10, c2_10, trivial⟩
