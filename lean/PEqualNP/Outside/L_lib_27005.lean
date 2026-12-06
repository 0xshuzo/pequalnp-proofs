import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27005

theorem marks (N : List (List ℕ)) (a b : ℕ) (p q : ℕ → ℕ) (h0p : p 0 = a) (h0q : q 0 = b)
    (hs : ∀ i : ℕ, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) []) (hd : ∀ i j : ℕ, p i ≠ q j) :
    ∃ c : ℕ → Fin 3, c a = 1 ∧ c b = 2 ∧ ∀ v : ℕ, c v = 0 ∨ ∃ w ∈ N.getD v [], c w = c v := by
  classical
  refine ⟨fun v => if ∃ i, p i = v then 1 else if ∃ j, q j = v then 2 else 0, ?_, ?_, ?_⟩
  · simp only
    exact if_pos ⟨0, h0p⟩
  · have hb : ¬ ∃ i, p i = b := fun ⟨i, hi⟩ => hd i 0 (hi.trans h0q.symm)
    simp only
    rw [if_neg hb, if_pos ⟨0, h0q⟩]
  · intro v
    by_cases h1 : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := h1
      right
      refine ⟨p (i + 1), (hs i).1, ?_⟩
      simp only
      rw [if_pos ⟨i + 1, rfl⟩, if_pos ⟨i, rfl⟩]
    · by_cases h2 : ∃ j, q j = v
      · obtain ⟨j, rfl⟩ := h2
        right
        have h3 : ¬ ∃ i, p i = q (j + 1) := fun ⟨i, hi⟩ => hd i (j + 1) hi
        refine ⟨q (j + 1), (hs j).2, ?_⟩
        simp only
        rw [if_neg h3, if_pos ⟨j + 1, rfl⟩, if_neg h1, if_pos ⟨j, rfl⟩]
      · left
        simp only
        rw [if_neg h1, if_neg h2]

set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
set_option maxRecDepth 100000 in
theorem key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3, a0 = 1 → a1 = 2 →
    (∀ v < 10, ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : List (Fin 3)).getD v 0 = 0 ∨
      ∃ w ∈ ([[2, 6], [2, 3, 4, 5], [3, 6, 7], [4, 7, 8], [5, 8, 9], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8]] : List (List ℕ)).getD v [], ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : List (Fin 3)).getD w 0 = ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : List (Fin 3)).getD v 0) → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_27005

theorem PEqualNP.Outside.L_lib_27005 : (
  let N : List (List ℕ) := [[2, 6], [2, 3, 4, 5], [3, 6, 7], [4, 7, 8], [5, 8, 9], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N ⟨p, q, h0p, h0q, hs, hd⟩
  obtain ⟨c, ha, hb, hc⟩ := PEqualNP.Outside.L_lib_27005.marks N 0 1 p q h0p h0q hs hd
  have hl : ∀ v < 10, ([c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9] : List (Fin 3)).getD v 0 = c v := by
    intro v hv
    interval_cases v <;> rfl
  have hw : ∀ v < 10, ∀ w ∈ N.getD v [], w < 10 := by decide
  refine PEqualNP.Outside.L_lib_27005.key (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) ha hb ?_
  intro v hv
  rcases hc v with h | ⟨w, hwm, h⟩
  · left
    rw [hl v hv]
    exact h
  · right
    exact ⟨w, hwm, by rw [hl v hv, hl w (hw v hv w hwm)]; exact h⟩
