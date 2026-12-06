import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27000

theorem fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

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

end PEqualNP.Outside.L_lib_27000

theorem PEqualNP.Outside.L_lib_27000 : (
  let N : List (List ℕ) := [[2, 7], [2, 3, 4, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [1, 8], [1, 9], [1, 10], [1, 11], [0, 1, 2, 3]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N ⟨p, q, h0p, h0q, hs, hd⟩
  obtain ⟨c, ha, hb, hc⟩ := PEqualNP.Outside.L_lib_27000.marks N 0 1 p q h0p h0q hs hd
  have h0 : c 0 = 0 ∨ c 2 = c 0 ∨ c 7 = c 0 := by
    rcases hc 0 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 2 ∨ w = 7 := by simpa [N] using hw
      rcases hw2 with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (h)
  have h1 : c 1 = 0 ∨ c 2 = c 1 ∨ c 3 = c 1 ∨ c 4 = c 1 ∨ c 5 = c 1 ∨ c 6 = c 1 := by
    rcases hc 1 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by simpa [N] using hw
      rcases hw2 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (h))))
  have h2 : c 2 = 0 ∨ c 3 = c 2 ∨ c 7 = c 2 ∨ c 8 = c 2 := by
    rcases hc 2 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 3 ∨ w = 7 ∨ w = 8 := by simpa [N] using hw
      rcases hw2 with rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h))
  have h3 : c 3 = 0 ∨ c 4 = c 3 ∨ c 8 = c 3 ∨ c 9 = c 3 := by
    rcases hc 3 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 4 ∨ w = 8 ∨ w = 9 := by simpa [N] using hw
      rcases hw2 with rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h))
  have h4 : c 4 = 0 ∨ c 5 = c 4 ∨ c 9 = c 4 ∨ c 10 = c 4 := by
    rcases hc 4 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 5 ∨ w = 9 ∨ w = 10 := by simpa [N] using hw
      rcases hw2 with rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h))
  have h5 : c 5 = 0 ∨ c 6 = c 5 ∨ c 10 = c 5 ∨ c 11 = c 5 := by
    rcases hc 5 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 6 ∨ w = 10 ∨ w = 11 := by simpa [N] using hw
      rcases hw2 with rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h))
  have h6 : c 6 = 0 ∨ c 0 = c 6 ∨ c 11 = c 6 := by
    rcases hc 6 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 0 ∨ w = 11 := by simpa [N] using hw
      rcases hw2 with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (h)
  have h7 : c 7 = 0 ∨ c 1 = c 7 ∨ c 8 = c 7 := by
    rcases hc 7 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 1 ∨ w = 8 := by simpa [N] using hw
      rcases hw2 with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (h)
  have h8 : c 8 = 0 ∨ c 1 = c 8 ∨ c 9 = c 8 := by
    rcases hc 8 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 1 ∨ w = 9 := by simpa [N] using hw
      rcases hw2 with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (h)
  have h9 : c 9 = 0 ∨ c 1 = c 9 ∨ c 10 = c 9 := by
    rcases hc 9 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 1 ∨ w = 10 := by simpa [N] using hw
      rcases hw2 with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (h)
  have h10 : c 10 = 0 ∨ c 1 = c 10 ∨ c 11 = c 10 := by
    rcases hc 10 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 1 ∨ w = 11 := by simpa [N] using hw
      rcases hw2 with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (h)
  have h11 : c 11 = 0 ∨ c 0 = c 11 ∨ c 1 = c 11 ∨ c 2 = c 11 ∨ c 3 = c 11 := by
    rcases hc 11 with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · right
      have hw2 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by simpa [N] using hw
      rcases hw2 with rfl | rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (h)))
  clear hc
  generalize c 0 = a0 at *
  generalize c 1 = a1 at *
  generalize c 2 = a2 at *
  generalize c 3 = a3 at *
  generalize c 4 = a4 at *
  generalize c 5 = a5 at *
  generalize c 6 = a6 at *
  generalize c 7 = a7 at *
  generalize c 8 = a8 at *
  generalize c 9 = a9 at *
  generalize c 10 = a10 at *
  generalize c 11 = a11 at *
  subst ha
  subst hb
  rcases PEqualNP.Outside.L_lib_27000.fin3 a2 with rfl | rfl | rfl
  · rcases PEqualNP.Outside.L_lib_27000.fin3 a7 with rfl | rfl | rfl
    · exact absurd h0 (by decide)
    · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
      · exact absurd h7 (by decide)
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
        · exact absurd h8 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
          · exact absurd h9 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
            · exact absurd h10 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a3 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · exact absurd h4 (by decide)
                  · exact absurd h4 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · exact absurd h4 (by decide)
                  · exact absurd h4 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
                · exact absurd h3 (by decide)
                · exact absurd h3 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · exact absurd h4 (by decide)
                  · exact absurd h4 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
            · exact absurd h10 (by decide)
          · exact absurd h9 (by decide)
        · exact absurd h8 (by decide)
      · exact absurd h7 (by decide)
    · exact absurd h0 (by decide)
  · rcases PEqualNP.Outside.L_lib_27000.fin3 a3 with rfl | rfl | rfl
    · rcases PEqualNP.Outside.L_lib_27000.fin3 a7 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
        · exact absurd h2 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h9 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
              · exact absurd h10 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · exact absurd h4 (by decide)
                  · exact absurd h4 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
              · exact absurd h10 (by decide)
            · exact absurd h9 (by decide)
          · exact absurd h8 (by decide)
        · exact absurd h2 (by decide)
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
        · exact absurd h7 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h9 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
              · exact absurd h10 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · exact absurd h4 (by decide)
                  · exact absurd h4 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
              · exact absurd h10 (by decide)
            · exact absurd h9 (by decide)
          · exact absurd h8 (by decide)
        · exact absurd h7 (by decide)
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
        · exact absurd h2 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h9 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
              · exact absurd h10 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact absurd h6 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                  · exact absurd h4 (by decide)
                  · exact absurd h4 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
              · exact absurd h10 (by decide)
            · exact absurd h9 (by decide)
          · exact absurd h8 (by decide)
        · exact absurd h2 (by decide)
    · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
            · exact absurd h6 (by decide)
            · exact absurd h6 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
                · exact absurd h3 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
                  · exact absurd h9 (by decide)
                  · exact absurd h10 (by decide)
                  · exact absurd h9 (by decide)
                · exact absurd h3 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
                · exact absurd h8 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
                  · exact absurd h9 (by decide)
                  · exact absurd h10 (by decide)
                  · exact absurd h9 (by decide)
                · exact absurd h8 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
                · exact absurd h3 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
                  · exact absurd h9 (by decide)
                  · exact absurd h10 (by decide)
                  · exact absurd h9 (by decide)
                · exact absurd h3 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
            · exact absurd h6 (by decide)
            · exact absurd h6 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h5 (by decide)
              · exact absurd h10 (by decide)
              · exact absurd h5 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
            · exact absurd h3 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h9 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                · exact absurd h10 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                  · exact absurd h5 (by decide)
                  · exact absurd h5 (by decide)
                  · exact absurd h6 (by decide)
                · exact absurd h10 (by decide)
              · exact absurd h9 (by decide)
            · exact absurd h3 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
            · exact absurd h8 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h9 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                · exact absurd h10 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                  · exact absurd h5 (by decide)
                  · exact absurd h5 (by decide)
                  · exact absurd h6 (by decide)
                · exact absurd h10 (by decide)
              · exact absurd h9 (by decide)
            · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
            · exact absurd h3 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h9 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                · exact absurd h10 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                  · exact absurd h5 (by decide)
                  · exact absurd h5 (by decide)
                  · exact absurd h6 (by decide)
                · exact absurd h10 (by decide)
              · exact absurd h9 (by decide)
            · exact absurd h3 (by decide)
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
            · exact absurd h6 (by decide)
            · exact absurd h6 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
                · exact absurd h4 (by decide)
                · exact absurd h10 (by decide)
                · exact absurd h4 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
                · exact absurd h9 (by decide)
                · exact absurd h10 (by decide)
                · exact absurd h9 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
                · exact absurd h4 (by decide)
                · exact absurd h10 (by decide)
                · exact absurd h4 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
            · exact absurd h6 (by decide)
            · exact absurd h6 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h5 (by decide)
              · exact absurd h10 (by decide)
              · exact absurd h5 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h4 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
              · exact absurd h10 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                · exact absurd h5 (by decide)
                · exact absurd h5 (by decide)
                · exact absurd h6 (by decide)
              · exact absurd h10 (by decide)
            · exact absurd h4 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h9 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
              · exact absurd h10 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                · exact absurd h5 (by decide)
                · exact absurd h5 (by decide)
                · exact absurd h6 (by decide)
              · exact absurd h10 (by decide)
            · exact absurd h9 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h4 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
              · exact absurd h10 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                · exact absurd h5 (by decide)
                · exact absurd h5 (by decide)
                · exact absurd h6 (by decide)
              · exact absurd h10 (by decide)
            · exact absurd h4 (by decide)
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h3 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h9 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
              · exact absurd h4 (by decide)
              · exact absurd h4 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                · exact absurd h10 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                  · exact absurd h5 (by decide)
                  · exact absurd h5 (by decide)
                  · exact absurd h6 (by decide)
                · exact absurd h10 (by decide)
            · exact absurd h9 (by decide)
          · exact absurd h3 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h9 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
              · exact absurd h4 (by decide)
              · exact absurd h4 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                · exact absurd h10 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                  · exact absurd h5 (by decide)
                  · exact absurd h5 (by decide)
                  · exact absurd h6 (by decide)
                · exact absurd h10 (by decide)
            · exact absurd h9 (by decide)
          · exact absurd h8 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h3 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
            · exact absurd h9 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
              · exact absurd h4 (by decide)
              · exact absurd h4 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                · exact absurd h10 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                  · exact absurd h5 (by decide)
                  · exact absurd h5 (by decide)
                  · exact absurd h6 (by decide)
                · exact absurd h10 (by decide)
            · exact absurd h9 (by decide)
          · exact absurd h3 (by decide)
    · rcases PEqualNP.Outside.L_lib_27000.fin3 a7 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
        · exact absurd h2 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h9 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                · exact absurd h4 (by decide)
                · exact absurd h4 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                  · exact absurd h10 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                  · exact absurd h10 (by decide)
              · exact absurd h9 (by decide)
          · exact absurd h8 (by decide)
        · exact absurd h2 (by decide)
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
        · exact absurd h7 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h9 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                · exact absurd h4 (by decide)
                · exact absurd h4 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                  · exact absurd h10 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                  · exact absurd h10 (by decide)
              · exact absurd h9 (by decide)
          · exact absurd h8 (by decide)
        · exact absurd h7 (by decide)
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
        · exact absurd h2 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h9 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                · exact absurd h4 (by decide)
                · exact absurd h4 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                  · exact absurd h10 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                  · exact absurd h10 (by decide)
              · exact absurd h9 (by decide)
          · exact absurd h8 (by decide)
        · exact absurd h2 (by decide)
  · rcases PEqualNP.Outside.L_lib_27000.fin3 a7 with rfl | rfl | rfl
    · exact absurd h0 (by decide)
    · rcases PEqualNP.Outside.L_lib_27000.fin3 a8 with rfl | rfl | rfl
      · exact absurd h7 (by decide)
      · rcases PEqualNP.Outside.L_lib_27000.fin3 a3 with rfl | rfl | rfl
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · rcases PEqualNP.Outside.L_lib_27000.fin3 a9 with rfl | rfl | rfl
          · exact absurd h8 (by decide)
          · rcases PEqualNP.Outside.L_lib_27000.fin3 a4 with rfl | rfl | rfl
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
            · rcases PEqualNP.Outside.L_lib_27000.fin3 a10 with rfl | rfl | rfl
              · exact absurd h9 (by decide)
              · rcases PEqualNP.Outside.L_lib_27000.fin3 a5 with rfl | rfl | rfl
                · exact absurd h4 (by decide)
                · exact absurd h4 (by decide)
                · rcases PEqualNP.Outside.L_lib_27000.fin3 a11 with rfl | rfl | rfl
                  · exact absurd h10 (by decide)
                  · rcases PEqualNP.Outside.L_lib_27000.fin3 a6 with rfl | rfl | rfl
                    · exact absurd h5 (by decide)
                    · exact absurd h5 (by decide)
                    · exact absurd h6 (by decide)
                  · exact absurd h10 (by decide)
              · exact absurd h9 (by decide)
          · exact absurd h8 (by decide)
      · exact absurd h7 (by decide)
    · exact absurd h0 (by decide)
