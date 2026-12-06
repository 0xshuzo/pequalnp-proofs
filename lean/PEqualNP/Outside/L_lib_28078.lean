import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28078

theorem core (A B : ℕ → Prop) (ha : A 0) (hb : B 1)
    (hd : ∀ v, A v → B v → False)
    (hA : ∀ v, A v → ∃ w ∈ ([[2, 9, 16], [4, 6], [3, 9, 10], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]] : List (List ℕ)).getD v [], A w)
    (hB : ∀ v, B v → ∃ w ∈ ([[2, 9, 16], [4, 6], [3, 9, 10], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]] : List (List ℕ)).getD v [], B w) : False := by
  have cA0 : A 0 → A 2 ∨ A 9 ∨ A 16 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 0 h
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA1 : A 1 → A 4 ∨ A 6 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 1 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA2 : A 2 → A 3 ∨ A 9 ∨ A 10 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 2 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA3 : A 3 → A 4 ∨ A 10 ∨ A 11 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA4 : A 4 → A 5 ∨ A 11 ∨ A 12 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA5 : A 5 → A 6 ∨ A 12 ∨ A 13 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA6 : A 6 → A 7 ∨ A 13 ∨ A 14 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 6 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA7 : A 7 → A 8 ∨ A 14 ∨ A 15 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 7 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA8 : A 8 → A 0 ∨ A 15 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 8 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA9 : A 9 → A 10 ∨ A 16 ∨ A 17 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 9 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA10 : A 10 → A 11 ∨ A 17 ∨ A 18 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 10 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA11 : A 11 → A 12 ∨ A 18 ∨ A 19 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 11 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA12 : A 12 → A 13 ∨ A 19 ∨ A 20 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 12 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA13 : A 13 → A 14 ∨ A 20 ∨ A 21 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 13 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA14 : A 14 → A 15 ∨ A 21 ∨ A 22 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 14 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA15 : A 15 → A 0 ∨ A 22 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 15 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA16 : A 16 → A 1 ∨ A 17 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 16 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA17 : A 17 → A 1 ∨ A 18 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 17 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA18 : A 18 → A 1 ∨ A 19 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 18 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA19 : A 19 → A 1 ∨ A 20 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 19 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA20 : A 20 → A 1 ∨ A 21 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 20 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA21 : A 21 → A 1 ∨ A 22 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 21 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA22 : A 22 → A 0 ∨ A 1 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 22 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB0 : B 0 → B 2 ∨ B 9 ∨ B 16 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 0 h
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB1 : B 1 → B 4 ∨ B 6 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 1 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB2 : B 2 → B 3 ∨ B 9 ∨ B 10 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 2 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB3 : B 3 → B 4 ∨ B 10 ∨ B 11 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB4 : B 4 → B 5 ∨ B 11 ∨ B 12 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB5 : B 5 → B 6 ∨ B 12 ∨ B 13 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB6 : B 6 → B 7 ∨ B 13 ∨ B 14 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 6 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB7 : B 7 → B 8 ∨ B 14 ∨ B 15 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 7 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB8 : B 8 → B 0 ∨ B 15 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 8 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB9 : B 9 → B 10 ∨ B 16 ∨ B 17 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 9 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB10 : B 10 → B 11 ∨ B 17 ∨ B 18 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 10 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB11 : B 11 → B 12 ∨ B 18 ∨ B 19 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 11 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB12 : B 12 → B 13 ∨ B 19 ∨ B 20 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 12 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB13 : B 13 → B 14 ∨ B 20 ∨ B 21 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 13 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB14 : B 14 → B 15 ∨ B 21 ∨ B 22 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 14 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB15 : B 15 → B 0 ∨ B 22 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 15 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB16 : B 16 → B 1 ∨ B 17 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 16 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB17 : B 17 → B 1 ∨ B 18 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 17 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB18 : B 18 → B 1 ∨ B 19 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 18 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB19 : B 19 → B 1 ∨ B 20 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 19 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB20 : B 20 → B 1 ∨ B 21 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 20 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB21 : B 21 → B 1 ∨ B 22 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 21 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB22 : B 22 → B 0 ∨ B 1 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 22 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have a0 : A 0 := ha
  have b1 : B 1 := hb
  have nb0 : ¬ B 0 := fun h => hd 0 a0 h
  have na1 : ¬ A 1 := fun h => hd 1 h b1
  rcases Classical.em (A 19) with a19 | na19
  ·
    have nb19 : ¬ B 19 := fun h => hd 19 a19 h
    have a20 : A 20 := (cA19 a19).elim (fun h => (na1 h).elim) (fun h => h)
    have nb20 : ¬ B 20 := fun h => hd 20 a20 h
    have a21 : A 21 := (cA20 a20).elim (fun h => (na1 h).elim) (fun h => h)
    have nb21 : ¬ B 21 := fun h => hd 21 a21 h
    have a22 : A 22 := (cA21 a21).elim (fun h => (na1 h).elim) (fun h => h)
    have nb22 : ¬ B 22 := fun h => hd 22 a22 h
    have nb15 : ¬ B 15 := fun h => (cB15 h).elim (fun h => nb0 h) (fun h => nb22 (h))
    have nb8 : ¬ B 8 := fun h => (cB8 h).elim (fun h => nb0 h) (fun h => nb15 (h))
    have nb14 : ¬ B 14 := fun h => (cB14 h).elim (fun h => nb15 h) (fun h => (h).elim (fun h => nb21 h) (fun h => nb22 (h)))
    have nb7 : ¬ B 7 := fun h => (cB7 h).elim (fun h => nb8 h) (fun h => (h).elim (fun h => nb14 h) (fun h => nb15 (h)))
    have nb13 : ¬ B 13 := fun h => (cB13 h).elim (fun h => nb14 h) (fun h => (h).elim (fun h => nb20 h) (fun h => nb21 (h)))
    have nb6 : ¬ B 6 := fun h => (cB6 h).elim (fun h => nb7 h) (fun h => (h).elim (fun h => nb13 h) (fun h => nb14 (h)))
    have nb12 : ¬ B 12 := fun h => (cB12 h).elim (fun h => nb13 h) (fun h => (h).elim (fun h => nb19 h) (fun h => nb20 (h)))
    have b4 : B 4 := (cB1 b1).elim (fun h => h) (fun h => (nb6 (h)).elim)
    have na4 : ¬ A 4 := fun h => hd 4 h b4
    have nb5 : ¬ B 5 := fun h => (cB5 h).elim (fun h => nb6 h) (fun h => (h).elim (fun h => nb12 h) (fun h => nb13 (h)))
    have b11 : B 11 := (cB4 b4).elim (fun h => (nb5 h).elim) (fun h => (h).elim (fun h => h) (fun h => (nb12 (h)).elim))
    have na11 : ¬ A 11 := fun h => hd 11 h b11
    have b18 : B 18 := (cB11 b11).elim (fun h => (nb12 h).elim) (fun h => (h).elim (fun h => h) (fun h => (nb19 (h)).elim))
    have na18 : ¬ A 18 := fun h => hd 18 h b18
    have na17 : ¬ A 17 := fun h => (cA17 h).elim (fun h => na1 h) (fun h => na18 (h))
    have na10 : ¬ A 10 := fun h => (cA10 h).elim (fun h => na11 h) (fun h => (h).elim (fun h => na17 h) (fun h => na18 (h)))
    have na16 : ¬ A 16 := fun h => (cA16 h).elim (fun h => na1 h) (fun h => na17 (h))
    have na3 : ¬ A 3 := fun h => (cA3 h).elim (fun h => na4 h) (fun h => (h).elim (fun h => na10 h) (fun h => na11 (h)))
    have na9 : ¬ A 9 := fun h => (cA9 h).elim (fun h => na10 h) (fun h => (h).elim (fun h => na16 h) (fun h => na17 (h)))
    have a2 : A 2 := (cA0 a0).elim (fun h => h) (fun h => (h).elim (fun h => (na9 h).elim) (fun h => (na16 (h)).elim))
    have nb2 : ¬ B 2 := fun h => hd 2 a2 h
    exact (cA2 a2).elim (fun h => na3 h) (fun h => (h).elim (fun h => na9 h) (fun h => na10 (h)))
  ·
    have na18 : ¬ A 18 := fun h => (cA18 h).elim (fun h => na1 h) (fun h => na19 (h))
    have na17 : ¬ A 17 := fun h => (cA17 h).elim (fun h => na1 h) (fun h => na18 (h))
    have na16 : ¬ A 16 := fun h => (cA16 h).elim (fun h => na1 h) (fun h => na17 (h))
    rcases Classical.em (B 15) with b15 | nb15
    ·
      have na15 : ¬ A 15 := fun h => hd 15 h b15
      have b22 : B 22 := (cB15 b15).elim (fun h => (nb0 h).elim) (fun h => h)
      have na22 : ¬ A 22 := fun h => hd 22 h b22
      have na21 : ¬ A 21 := fun h => (cA21 h).elim (fun h => na1 h) (fun h => na22 (h))
      have na14 : ¬ A 14 := fun h => (cA14 h).elim (fun h => na15 h) (fun h => (h).elim (fun h => na21 h) (fun h => na22 (h)))
      have na20 : ¬ A 20 := fun h => (cA20 h).elim (fun h => na1 h) (fun h => na21 (h))
      have na13 : ¬ A 13 := fun h => (cA13 h).elim (fun h => na14 h) (fun h => (h).elim (fun h => na20 h) (fun h => na21 (h)))
      have na12 : ¬ A 12 := fun h => (cA12 h).elim (fun h => na13 h) (fun h => (h).elim (fun h => na19 h) (fun h => na20 (h)))
      have na11 : ¬ A 11 := fun h => (cA11 h).elim (fun h => na12 h) (fun h => (h).elim (fun h => na18 h) (fun h => na19 (h)))
      have na10 : ¬ A 10 := fun h => (cA10 h).elim (fun h => na11 h) (fun h => (h).elim (fun h => na17 h) (fun h => na18 (h)))
      have na9 : ¬ A 9 := fun h => (cA9 h).elim (fun h => na10 h) (fun h => (h).elim (fun h => na16 h) (fun h => na17 (h)))
      have a2 : A 2 := (cA0 a0).elim (fun h => h) (fun h => (h).elim (fun h => (na9 h).elim) (fun h => (na16 (h)).elim))
      have nb2 : ¬ B 2 := fun h => hd 2 a2 h
      have a3 : A 3 := (cA2 a2).elim (fun h => h) (fun h => (h).elim (fun h => (na9 h).elim) (fun h => (na10 (h)).elim))
      have nb3 : ¬ B 3 := fun h => hd 3 a3 h
      have a4 : A 4 := (cA3 a3).elim (fun h => h) (fun h => (h).elim (fun h => (na10 h).elim) (fun h => (na11 (h)).elim))
      have nb4 : ¬ B 4 := fun h => hd 4 a4 h
      have a5 : A 5 := (cA4 a4).elim (fun h => h) (fun h => (h).elim (fun h => (na11 h).elim) (fun h => (na12 (h)).elim))
      have nb5 : ¬ B 5 := fun h => hd 5 a5 h
      have a6 : A 6 := (cA5 a5).elim (fun h => h) (fun h => (h).elim (fun h => (na12 h).elim) (fun h => (na13 (h)).elim))
      have nb6 : ¬ B 6 := fun h => hd 6 a6 h
      have a7 : A 7 := (cA6 a6).elim (fun h => h) (fun h => (h).elim (fun h => (na13 h).elim) (fun h => (na14 (h)).elim))
      have nb7 : ¬ B 7 := fun h => hd 7 a7 h
      have a8 : A 8 := (cA7 a7).elim (fun h => h) (fun h => (h).elim (fun h => (na14 h).elim) (fun h => (na15 (h)).elim))
      have nb8 : ¬ B 8 := fun h => hd 8 a8 h
      exact (cB1 b1).elim (fun h => nb4 h) (fun h => nb6 (h))
    ·
      have nb8 : ¬ B 8 := fun h => (cB8 h).elim (fun h => nb0 h) (fun h => nb15 (h))
      rcases Classical.em (A 12) with a12 | na12
      ·
        have nb12 : ¬ B 12 := fun h => hd 12 a12 h
        rcases Classical.em (A 21) with a21 | na21
        ·
          have nb21 : ¬ B 21 := fun h => hd 21 a21 h
          have a22 : A 22 := (cA21 a21).elim (fun h => (na1 h).elim) (fun h => h)
          have nb22 : ¬ B 22 := fun h => hd 22 a22 h
          have nb14 : ¬ B 14 := fun h => (cB14 h).elim (fun h => nb15 h) (fun h => (h).elim (fun h => nb21 h) (fun h => nb22 (h)))
          have nb7 : ¬ B 7 := fun h => (cB7 h).elim (fun h => nb8 h) (fun h => (h).elim (fun h => nb14 h) (fun h => nb15 (h)))
          rcases Classical.em (A 13) with a13 | na13
          ·
            have nb13 : ¬ B 13 := fun h => hd 13 a13 h
            have nb6 : ¬ B 6 := fun h => (cB6 h).elim (fun h => nb7 h) (fun h => (h).elim (fun h => nb13 h) (fun h => nb14 (h)))
            have b4 : B 4 := (cB1 b1).elim (fun h => h) (fun h => (nb6 (h)).elim)
            have na4 : ¬ A 4 := fun h => hd 4 h b4
            have nb5 : ¬ B 5 := fun h => (cB5 h).elim (fun h => nb6 h) (fun h => (h).elim (fun h => nb12 h) (fun h => nb13 (h)))
            have b11 : B 11 := (cB4 b4).elim (fun h => (nb5 h).elim) (fun h => (h).elim (fun h => h) (fun h => (nb12 (h)).elim))
            have na11 : ¬ A 11 := fun h => hd 11 h b11
            have na10 : ¬ A 10 := fun h => (cA10 h).elim (fun h => na11 h) (fun h => (h).elim (fun h => na17 h) (fun h => na18 (h)))
            have na3 : ¬ A 3 := fun h => (cA3 h).elim (fun h => na4 h) (fun h => (h).elim (fun h => na10 h) (fun h => na11 (h)))
            have na9 : ¬ A 9 := fun h => (cA9 h).elim (fun h => na10 h) (fun h => (h).elim (fun h => na16 h) (fun h => na17 (h)))
            have a2 : A 2 := (cA0 a0).elim (fun h => h) (fun h => (h).elim (fun h => (na9 h).elim) (fun h => (na16 (h)).elim))
            have nb2 : ¬ B 2 := fun h => hd 2 a2 h
            exact (cA2 a2).elim (fun h => na3 h) (fun h => (h).elim (fun h => na9 h) (fun h => na10 (h)))
          ·
            have a20 : A 20 := (cA12 a12).elim (fun h => (na13 h).elim) (fun h => (h).elim (fun h => (na19 h).elim) (fun h => h))
            have nb20 : ¬ B 20 := fun h => hd 20 a20 h
            have nb13 : ¬ B 13 := fun h => (cB13 h).elim (fun h => nb14 h) (fun h => (h).elim (fun h => nb20 h) (fun h => nb21 (h)))
            have nb6 : ¬ B 6 := fun h => (cB6 h).elim (fun h => nb7 h) (fun h => (h).elim (fun h => nb13 h) (fun h => nb14 (h)))
            have b4 : B 4 := (cB1 b1).elim (fun h => h) (fun h => (nb6 (h)).elim)
            have na4 : ¬ A 4 := fun h => hd 4 h b4
            have nb5 : ¬ B 5 := fun h => (cB5 h).elim (fun h => nb6 h) (fun h => (h).elim (fun h => nb12 h) (fun h => nb13 (h)))
            have b11 : B 11 := (cB4 b4).elim (fun h => (nb5 h).elim) (fun h => (h).elim (fun h => h) (fun h => (nb12 (h)).elim))
            have na11 : ¬ A 11 := fun h => hd 11 h b11
            have na10 : ¬ A 10 := fun h => (cA10 h).elim (fun h => na11 h) (fun h => (h).elim (fun h => na17 h) (fun h => na18 (h)))
            have na3 : ¬ A 3 := fun h => (cA3 h).elim (fun h => na4 h) (fun h => (h).elim (fun h => na10 h) (fun h => na11 (h)))
            have na9 : ¬ A 9 := fun h => (cA9 h).elim (fun h => na10 h) (fun h => (h).elim (fun h => na16 h) (fun h => na17 (h)))
            have a2 : A 2 := (cA0 a0).elim (fun h => h) (fun h => (h).elim (fun h => (na9 h).elim) (fun h => (na16 (h)).elim))
            have nb2 : ¬ B 2 := fun h => hd 2 a2 h
            exact (cA2 a2).elim (fun h => na3 h) (fun h => (h).elim (fun h => na9 h) (fun h => na10 (h)))
        ·
          have na20 : ¬ A 20 := fun h => (cA20 h).elim (fun h => na1 h) (fun h => na21 (h))
          have a13 : A 13 := (cA12 a12).elim (fun h => h) (fun h => (h).elim (fun h => (na19 h).elim) (fun h => (na20 (h)).elim))
          have nb13 : ¬ B 13 := fun h => hd 13 a13 h
          have a14 : A 14 := (cA13 a13).elim (fun h => h) (fun h => (h).elim (fun h => (na20 h).elim) (fun h => (na21 (h)).elim))
          have nb14 : ¬ B 14 := fun h => hd 14 a14 h
          have nb7 : ¬ B 7 := fun h => (cB7 h).elim (fun h => nb8 h) (fun h => (h).elim (fun h => nb14 h) (fun h => nb15 (h)))
          have nb6 : ¬ B 6 := fun h => (cB6 h).elim (fun h => nb7 h) (fun h => (h).elim (fun h => nb13 h) (fun h => nb14 (h)))
          have b4 : B 4 := (cB1 b1).elim (fun h => h) (fun h => (nb6 (h)).elim)
          have na4 : ¬ A 4 := fun h => hd 4 h b4
          have nb5 : ¬ B 5 := fun h => (cB5 h).elim (fun h => nb6 h) (fun h => (h).elim (fun h => nb12 h) (fun h => nb13 (h)))
          have b11 : B 11 := (cB4 b4).elim (fun h => (nb5 h).elim) (fun h => (h).elim (fun h => h) (fun h => (nb12 (h)).elim))
          have na11 : ¬ A 11 := fun h => hd 11 h b11
          have na10 : ¬ A 10 := fun h => (cA10 h).elim (fun h => na11 h) (fun h => (h).elim (fun h => na17 h) (fun h => na18 (h)))
          have na3 : ¬ A 3 := fun h => (cA3 h).elim (fun h => na4 h) (fun h => (h).elim (fun h => na10 h) (fun h => na11 (h)))
          have na9 : ¬ A 9 := fun h => (cA9 h).elim (fun h => na10 h) (fun h => (h).elim (fun h => na16 h) (fun h => na17 (h)))
          have a2 : A 2 := (cA0 a0).elim (fun h => h) (fun h => (h).elim (fun h => (na9 h).elim) (fun h => (na16 (h)).elim))
          have nb2 : ¬ B 2 := fun h => hd 2 a2 h
          exact (cA2 a2).elim (fun h => na3 h) (fun h => (h).elim (fun h => na9 h) (fun h => na10 (h)))
      ·
        have na11 : ¬ A 11 := fun h => (cA11 h).elim (fun h => na12 h) (fun h => (h).elim (fun h => na18 h) (fun h => na19 (h)))
        have na10 : ¬ A 10 := fun h => (cA10 h).elim (fun h => na11 h) (fun h => (h).elim (fun h => na17 h) (fun h => na18 (h)))
        have na9 : ¬ A 9 := fun h => (cA9 h).elim (fun h => na10 h) (fun h => (h).elim (fun h => na16 h) (fun h => na17 (h)))
        have a2 : A 2 := (cA0 a0).elim (fun h => h) (fun h => (h).elim (fun h => (na9 h).elim) (fun h => (na16 (h)).elim))
        have nb2 : ¬ B 2 := fun h => hd 2 a2 h
        have a3 : A 3 := (cA2 a2).elim (fun h => h) (fun h => (h).elim (fun h => (na9 h).elim) (fun h => (na10 (h)).elim))
        have nb3 : ¬ B 3 := fun h => hd 3 a3 h
        have a4 : A 4 := (cA3 a3).elim (fun h => h) (fun h => (h).elim (fun h => (na10 h).elim) (fun h => (na11 (h)).elim))
        have nb4 : ¬ B 4 := fun h => hd 4 a4 h
        have a5 : A 5 := (cA4 a4).elim (fun h => h) (fun h => (h).elim (fun h => (na11 h).elim) (fun h => (na12 (h)).elim))
        have nb5 : ¬ B 5 := fun h => hd 5 a5 h
        have b6 : B 6 := (cB1 b1).elim (fun h => (nb4 h).elim) (fun h => h)
        have na6 : ¬ A 6 := fun h => hd 6 h b6
        have a13 : A 13 := (cA5 a5).elim (fun h => (na6 h).elim) (fun h => (h).elim (fun h => (na12 h).elim) (fun h => h))
        have nb13 : ¬ B 13 := fun h => hd 13 a13 h
        rcases Classical.em (A 21) with a21 | na21
        ·
          have nb21 : ¬ B 21 := fun h => hd 21 a21 h
          have a22 : A 22 := (cA21 a21).elim (fun h => (na1 h).elim) (fun h => h)
          have nb22 : ¬ B 22 := fun h => hd 22 a22 h
          have nb14 : ¬ B 14 := fun h => (cB14 h).elim (fun h => nb15 h) (fun h => (h).elim (fun h => nb21 h) (fun h => nb22 (h)))
          have b7 : B 7 := (cB6 b6).elim (fun h => h) (fun h => (h).elim (fun h => (nb13 h).elim) (fun h => (nb14 (h)).elim))
          have na7 : ¬ A 7 := fun h => hd 7 h b7
          exact (cB7 b7).elim (fun h => nb8 h) (fun h => (h).elim (fun h => nb14 h) (fun h => nb15 (h)))
        ·
          have na20 : ¬ A 20 := fun h => (cA20 h).elim (fun h => na1 h) (fun h => na21 (h))
          have a14 : A 14 := (cA13 a13).elim (fun h => h) (fun h => (h).elim (fun h => (na20 h).elim) (fun h => (na21 (h)).elim))
          have nb14 : ¬ B 14 := fun h => hd 14 a14 h
          have b7 : B 7 := (cB6 b6).elim (fun h => h) (fun h => (h).elim (fun h => (nb13 h).elim) (fun h => (nb14 (h)).elim))
          have na7 : ¬ A 7 := fun h => hd 7 h b7
          exact (cB7 b7).elim (fun h => nb8 h) (fun h => (h).elim (fun h => nb14 h) (fun h => nb15 (h)))

end PEqualNP.Outside.L_lib_28078

theorem PEqualNP.Outside.L_lib_28078 : (
  let N : List (List ℕ) := [[2, 9, 16], [4, 6], [3, 9, 10], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hpq⟩
  exact PEqualNP.Outside.L_lib_28078.core (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v)
    ⟨0, hp0⟩ ⟨0, hq0⟩
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hpq i j (hi.trans hj.symm))
    (fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hs i).1, i + 1, rfl⟩)
    (fun v ⟨j, hj⟩ => ⟨q (j + 1), hj ▸ (hs j).2, j + 1, rfl⟩)
