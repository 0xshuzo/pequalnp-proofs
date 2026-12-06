import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26611

theorem core (A B : ℕ → Prop) (ha : A 0) (hb : B 1)
    (hd : ∀ v, A v → B v → False)
    (hA : ∀ v, A v → ∃ w ∈ ([[2, 5], [2, 3, 4], [3, 5], [4, 6], [0, 6, 7], [1, 3, 6], [1, 4, 7], [0, 1, 2, 3, 4, 5, 6]] : List (List ℕ)).getD v [], A w)
    (hB : ∀ v, B v → ∃ w ∈ ([[2, 5], [2, 3, 4], [3, 5], [4, 6], [0, 6, 7], [1, 3, 6], [1, 4, 7], [0, 1, 2, 3, 4, 5, 6]] : List (List ℕ)).getD v [], B w) : False := by
  have cA0 : A 0 → A 2 ∨ A 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 0 h
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA1 : A 1 → A 2 ∨ A 3 ∨ A 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 1 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA2 : A 2 → A 3 ∨ A 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 2 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA3 : A 3 → A 4 ∨ A 6 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA4 : A 4 → A 0 ∨ A 6 ∨ A 7 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA5 : A 5 → A 1 ∨ A 3 ∨ A 6 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA6 : A 6 → A 1 ∨ A 4 ∨ A 7 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 6 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA7 : A 7 → A 0 ∨ A 1 ∨ A 2 ∨ A 3 ∨ A 4 ∨ A 5 ∨ A 6 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 7 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h'))))))
  have cB0 : B 0 → B 2 ∨ B 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 0 h
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB1 : B 1 → B 2 ∨ B 3 ∨ B 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 1 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB2 : B 2 → B 3 ∨ B 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 2 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB3 : B 3 → B 4 ∨ B 6 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB4 : B 4 → B 0 ∨ B 6 ∨ B 7 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB5 : B 5 → B 1 ∨ B 3 ∨ B 6 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB6 : B 6 → B 1 ∨ B 4 ∨ B 7 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 6 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB7 : B 7 → B 0 ∨ B 1 ∨ B 2 ∨ B 3 ∨ B 4 ∨ B 5 ∨ B 6 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 7 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h'))))))
  have a0 : A 0 := ha
  have b1 : B 1 := hb
  have nb0 : ¬ B 0 := fun h => hd 0 a0 h
  have na1 : ¬ A 1 := fun h => hd 1 h b1
  rcases Classical.em (B 2) with b2 | nb2
  ·
    have na2 : ¬ A 2 := fun h => hd 2 h b2
    have a5 : A 5 := (cA0 a0).elim (fun h => (na2 h).elim) (fun h => h)
    have nb5 : ¬ B 5 := fun h => hd 5 a5 h
    have b3 : B 3 := (cB2 b2).elim (fun h => h) (fun h => (nb5 (h)).elim)
    have na3 : ¬ A 3 := fun h => hd 3 h b3
    have a6 : A 6 := (cA5 a5).elim (fun h => (na1 h).elim) (fun h => (h).elim (fun h => (na3 h).elim) (fun h => h))
    have nb6 : ¬ B 6 := fun h => hd 6 a6 h
    have b4 : B 4 := (cB3 b3).elim (fun h => h) (fun h => (nb6 (h)).elim)
    have na4 : ¬ A 4 := fun h => hd 4 h b4
    have b7 : B 7 := (cB4 b4).elim (fun h => (nb0 h).elim) (fun h => (h).elim (fun h => (nb6 h).elim) (fun h => h))
    have a7 : A 7 := (cA6 a6).elim (fun h => (na1 h).elim) (fun h => (h).elim (fun h => (na4 h).elim) (fun h => h))
    exact hd 7 a7 b7
  ·
    rcases Classical.em (A 5) with a5 | na5
    ·
      have nb5 : ¬ B 5 := fun h => hd 5 a5 h
      rcases Classical.em (A 3) with a3 | na3
      ·
        have nb3 : ¬ B 3 := fun h => hd 3 a3 h
        have b4 : B 4 := (cB1 b1).elim (fun h => (nb2 h).elim) (fun h => (h).elim (fun h => (nb3 h).elim) (fun h => h))
        have na4 : ¬ A 4 := fun h => hd 4 h b4
        have a6 : A 6 := (cA3 a3).elim (fun h => (na4 h).elim) (fun h => h)
        have nb6 : ¬ B 6 := fun h => hd 6 a6 h
        have a7 : A 7 := (cA6 a6).elim (fun h => (na1 h).elim) (fun h => (h).elim (fun h => (na4 h).elim) (fun h => h))
        have nb7 : ¬ B 7 := fun h => hd 7 a7 h
        exact (cB4 b4).elim (fun h => nb0 h) (fun h => (h).elim (fun h => nb6 h) (fun h => nb7 (h)))
      ·
        have a6 : A 6 := (cA5 a5).elim (fun h => (na1 h).elim) (fun h => (h).elim (fun h => (na3 h).elim) (fun h => h))
        have nb6 : ¬ B 6 := fun h => hd 6 a6 h
        rcases Classical.em (B 3) with b3 | nb3
        ·
          have b4 : B 4 := (cB3 b3).elim (fun h => h) (fun h => (nb6 (h)).elim)
          have na4 : ¬ A 4 := fun h => hd 4 h b4
          have b7 : B 7 := (cB4 b4).elim (fun h => (nb0 h).elim) (fun h => (h).elim (fun h => (nb6 h).elim) (fun h => h))
          have a7 : A 7 := (cA6 a6).elim (fun h => (na1 h).elim) (fun h => (h).elim (fun h => (na4 h).elim) (fun h => h))
          exact hd 7 a7 b7
        ·
          have b4 : B 4 := (cB1 b1).elim (fun h => (nb2 h).elim) (fun h => (h).elim (fun h => (nb3 h).elim) (fun h => h))
          have na4 : ¬ A 4 := fun h => hd 4 h b4
          have b7 : B 7 := (cB4 b4).elim (fun h => (nb0 h).elim) (fun h => (h).elim (fun h => (nb6 h).elim) (fun h => h))
          have a7 : A 7 := (cA6 a6).elim (fun h => (na1 h).elim) (fun h => (h).elim (fun h => (na4 h).elim) (fun h => h))
          exact hd 7 a7 b7
    ·
      have a2 : A 2 := (cA0 a0).elim (fun h => h) (fun h => (na5 (h)).elim)
      have a3 : A 3 := (cA2 a2).elim (fun h => h) (fun h => (na5 (h)).elim)
      have nb3 : ¬ B 3 := fun h => hd 3 a3 h
      have b4 : B 4 := (cB1 b1).elim (fun h => (nb2 h).elim) (fun h => (h).elim (fun h => (nb3 h).elim) (fun h => h))
      have na4 : ¬ A 4 := fun h => hd 4 h b4
      have a6 : A 6 := (cA3 a3).elim (fun h => (na4 h).elim) (fun h => h)
      have nb6 : ¬ B 6 := fun h => hd 6 a6 h
      have a7 : A 7 := (cA6 a6).elim (fun h => (na1 h).elim) (fun h => (h).elim (fun h => (na4 h).elim) (fun h => h))
      have nb7 : ¬ B 7 := fun h => hd 7 a7 h
      exact (cB4 b4).elim (fun h => nb0 h) (fun h => (h).elim (fun h => nb6 h) (fun h => nb7 (h)))

end PEqualNP.Outside.L_lib_26611

theorem PEqualNP.Outside.L_lib_26611 : (let N : List (List ℕ) := [[2, 5], [2, 3, 4], [3, 5], [4, 6], [0, 6, 7], [1, 3, 6], [1, 4, 7], [0, 1, 2, 3, 4, 5, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hpq⟩
  exact PEqualNP.Outside.L_lib_26611.core (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v)
    ⟨0, hp0⟩ ⟨0, hq0⟩
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hpq i j (hi.trans hj.symm))
    (fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hs i).1, i + 1, rfl⟩)
    (fun v ⟨j, hj⟩ => ⟨q (j + 1), hj ▸ (hs j).2, j + 1, rfl⟩)
