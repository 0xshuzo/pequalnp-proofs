import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26618

theorem core (A B : ℕ → Prop) (ha : A 1) (hb : B 2)
    (hd : ∀ v, A v → B v → False)
    (hA : ∀ v, A v → ∃ w ∈ ([[3, 4], [0, 4], [0, 3], [1, 4, 5], [2, 5], [1, 2, 3]] : List (List ℕ)).getD v [], A w)
    (hB : ∀ v, B v → ∃ w ∈ ([[3, 4], [0, 4], [0, 3], [1, 4, 5], [2, 5], [1, 2, 3]] : List (List ℕ)).getD v [], B w) : False := by
  have cA0 : A 0 → A 3 ∨ A 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 0 h
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA1 : A 1 → A 0 ∨ A 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 1 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA2 : A 2 → A 0 ∨ A 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 2 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA3 : A 3 → A 1 ∨ A 4 ∨ A 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA4 : A 4 → A 2 ∨ A 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA5 : A 5 → A 1 ∨ A 2 ∨ A 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB0 : B 0 → B 3 ∨ B 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 0 h
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB1 : B 1 → B 0 ∨ B 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 1 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB2 : B 2 → B 0 ∨ B 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 2 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB3 : B 3 → B 1 ∨ B 4 ∨ B 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB4 : B 4 → B 2 ∨ B 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB5 : B 5 → B 1 ∨ B 2 ∨ B 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have a1 : A 1 := ha
  have b2 : B 2 := hb
  have nb1 : ¬ B 1 := fun h => hd 1 a1 h
  have na2 : ¬ A 2 := fun h => hd 2 h b2
  rcases Classical.em (A 0) with a0 | na0
  ·
    have nb0 : ¬ B 0 := fun h => hd 0 a0 h
    have b3 : B 3 := (cB2 b2).elim (fun h => (nb0 h).elim) (fun h => h)
    have na3 : ¬ A 3 := fun h => hd 3 h b3
    have a4 : A 4 := (cA0 a0).elim (fun h => (na3 h).elim) (fun h => h)
    have nb4 : ¬ B 4 := fun h => hd 4 a4 h
    have a5 : A 5 := (cA4 a4).elim (fun h => (na2 h).elim) (fun h => h)
    have nb5 : ¬ B 5 := fun h => hd 5 a5 h
    exact (cB3 b3).elim (fun h => nb1 h) (fun h => (h).elim (fun h => nb4 h) (fun h => nb5 (h)))
  ·
    have a4 : A 4 := (cA1 a1).elim (fun h => (na0 h).elim) (fun h => h)
    have nb4 : ¬ B 4 := fun h => hd 4 a4 h
    have a5 : A 5 := (cA4 a4).elim (fun h => (na2 h).elim) (fun h => h)
    have nb5 : ¬ B 5 := fun h => hd 5 a5 h
    have nb3 : ¬ B 3 := fun h => (cB3 h).elim (fun h => nb1 h) (fun h => (h).elim (fun h => nb4 h) (fun h => nb5 (h)))
    have nb0 : ¬ B 0 := fun h => (cB0 h).elim (fun h => nb3 h) (fun h => nb4 (h))
    exact (cB2 b2).elim (fun h => nb0 h) (fun h => nb3 (h))

end PEqualNP.Outside.L_lib_26618

theorem PEqualNP.Outside.L_lib_26618 : (let N : List (List ℕ) := [[3, 4], [0, 4], [0, 3], [1, 4, 5], [2, 5], [1, 2, 3]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hpq⟩
  exact PEqualNP.Outside.L_lib_26618.core (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v)
    ⟨0, hp0⟩ ⟨0, hq0⟩
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hpq i j (hi.trans hj.symm))
    (fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hs i).1, i + 1, rfl⟩)
    (fun v ⟨j, hj⟩ => ⟨q (j + 1), hj ▸ (hs j).2, j + 1, rfl⟩)
