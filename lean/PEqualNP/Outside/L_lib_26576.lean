import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26576

theorem core (A B : ℕ → Prop) (ha : A 0) (hb : B 5)
    (hd : ∀ v, A v → B v → False)
    (hA : ∀ v, A v → ∃ w ∈ ([[1, 2], [2, 3, 4], [3, 5], [0, 1, 4], [0, 2, 3], [1, 3]] : List (List ℕ)).getD v [], A w)
    (hB : ∀ v, B v → ∃ w ∈ ([[1, 2], [2, 3, 4], [3, 5], [0, 1, 4], [0, 2, 3], [1, 3]] : List (List ℕ)).getD v [], B w) : False := by
  have cA0 : A 0 → A 1 ∨ A 2 := fun h => by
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
  have cA3 : A 3 → A 0 ∨ A 1 ∨ A 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA4 : A 4 → A 0 ∨ A 2 ∨ A 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA5 : A 5 → A 1 ∨ A 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB0 : B 0 → B 1 ∨ B 2 := fun h => by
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
  have cB3 : B 3 → B 0 ∨ B 1 ∨ B 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB4 : B 4 → B 0 ∨ B 2 ∨ B 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB5 : B 5 → B 1 ∨ B 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have a0 : A 0 := ha
  have b5 : B 5 := hb
  have nb0 : ¬ B 0 := fun h => hd 0 a0 h
  have na5 : ¬ A 5 := fun h => hd 5 h b5
  rcases Classical.em (A 1) with a1 | na1
  ·
    have nb1 : ¬ B 1 := fun h => hd 1 a1 h
    have b3 : B 3 := (cB5 b5).elim (fun h => (nb1 h).elim) (fun h => h)
    have na3 : ¬ A 3 := fun h => hd 3 h b3
    have b4 : B 4 := (cB3 b3).elim (fun h => (nb0 h).elim) (fun h => (h).elim (fun h => (nb1 h).elim) (fun h => h))
    have na4 : ¬ A 4 := fun h => hd 4 h b4
    have a2 : A 2 := (cA1 a1).elim (fun h => h) (fun h => (h).elim (fun h => (na3 h).elim) (fun h => (na4 (h)).elim))
    have nb2 : ¬ B 2 := fun h => hd 2 a2 h
    exact (cA2 a2).elim (fun h => na3 h) (fun h => na5 (h))
  ·
    have a2 : A 2 := (cA0 a0).elim (fun h => (na1 h).elim) (fun h => h)
    have nb2 : ¬ B 2 := fun h => hd 2 a2 h
    have a3 : A 3 := (cA2 a2).elim (fun h => h) (fun h => (na5 (h)).elim)
    have nb3 : ¬ B 3 := fun h => hd 3 a3 h
    have nb4 : ¬ B 4 := fun h => (cB4 h).elim (fun h => nb0 h) (fun h => (h).elim (fun h => nb2 h) (fun h => nb3 (h)))
    have b1 : B 1 := (cB5 b5).elim (fun h => h) (fun h => (nb3 (h)).elim)
    exact (cB1 b1).elim (fun h => nb2 h) (fun h => (h).elim (fun h => nb3 h) (fun h => nb4 (h)))

end PEqualNP.Outside.L_lib_26576

theorem PEqualNP.Outside.L_lib_26576 : (let N : List (List ℕ) := [[1, 2], [2, 3, 4], [3, 5], [0, 1, 4], [0, 2, 3], [1, 3]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hpq⟩
  exact PEqualNP.Outside.L_lib_26576.core (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v)
    ⟨0, hp0⟩ ⟨0, hq0⟩
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hpq i j (hi.trans hj.symm))
    (fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hs i).1, i + 1, rfl⟩)
    (fun v ⟨j, hj⟩ => ⟨q (j + 1), hj ▸ (hs j).2, j + 1, rfl⟩)
