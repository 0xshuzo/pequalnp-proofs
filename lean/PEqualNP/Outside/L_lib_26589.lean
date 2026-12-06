import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26589

theorem core (A B : ℕ → Prop) (ha : A 1) (hb : B 5)
    (hd : ∀ v, A v → B v → False)
    (hA : ∀ v, A v → ∃ w ∈ ([[2, 3, 4], [0, 2], [3, 4, 5], [1, 4], [1, 3], [0, 3, 4]] : List (List ℕ)).getD v [], A w)
    (hB : ∀ v, B v → ∃ w ∈ ([[2, 3, 4], [0, 2], [3, 4, 5], [1, 4], [1, 3], [0, 3, 4]] : List (List ℕ)).getD v [], B w) : False := by
  have cA0 : A 0 → A 2 ∨ A 3 ∨ A 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 0 h
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA1 : A 1 → A 0 ∨ A 2 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 1 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA2 : A 2 → A 3 ∨ A 4 ∨ A 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 2 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cA3 : A 3 → A 1 ∨ A 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA4 : A 4 → A 1 ∨ A 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cA5 : A 5 → A 0 ∨ A 3 ∨ A 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hA 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB0 : B 0 → B 2 ∨ B 3 ∨ B 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 0 h
    simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB1 : B 1 → B 0 ∨ B 2 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 1 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB2 : B 2 → B 3 ∨ B 4 ∨ B 5 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 2 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have cB3 : B 3 → B 1 ∨ B 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 3 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB4 : B 4 → B 1 ∨ B 3 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 4 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (h')
  have cB5 : B 5 → B 0 ∨ B 3 ∨ B 4 := fun h => by
    obtain ⟨w, hw, h'⟩ := hB 5 h
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (h'))
  have a1 : A 1 := ha
  have b5 : B 5 := hb
  have nb1 : ¬ B 1 := fun h => hd 1 a1 h
  have na5 : ¬ A 5 := fun h => hd 5 h b5
  rcases Classical.em (B 3) with b3 | nb3
  ·
    have na3 : ¬ A 3 := fun h => hd 3 h b3
    have b4 : B 4 := (cB3 b3).elim (fun h => (nb1 h).elim) (fun h => h)
    have na4 : ¬ A 4 := fun h => hd 4 h b4
    have na2 : ¬ A 2 := fun h => (cA2 h).elim (fun h => na3 h) (fun h => (h).elim (fun h => na4 h) (fun h => na5 (h)))
    have na0 : ¬ A 0 := fun h => (cA0 h).elim (fun h => na2 h) (fun h => (h).elim (fun h => na3 h) (fun h => na4 (h)))
    exact (cA1 a1).elim (fun h => na0 h) (fun h => na2 (h))
  ·
    have nb4 : ¬ B 4 := fun h => (cB4 h).elim (fun h => nb1 h) (fun h => nb3 (h))
    have b0 : B 0 := (cB5 b5).elim (fun h => h) (fun h => (h).elim (fun h => (nb3 h).elim) (fun h => (nb4 (h)).elim))
    have na0 : ¬ A 0 := fun h => hd 0 h b0
    have b2 : B 2 := (cB0 b0).elim (fun h => h) (fun h => (h).elim (fun h => (nb3 h).elim) (fun h => (nb4 (h)).elim))
    have a2 : A 2 := (cA1 a1).elim (fun h => (na0 h).elim) (fun h => h)
    exact hd 2 a2 b2

end PEqualNP.Outside.L_lib_26589

theorem PEqualNP.Outside.L_lib_26589 : (let N : List (List ℕ) := [[2, 3, 4], [0, 2], [3, 4, 5], [1, 4], [1, 3], [0, 3, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hpq⟩
  exact PEqualNP.Outside.L_lib_26589.core (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v)
    ⟨0, hp0⟩ ⟨0, hq0⟩
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hpq i j (hi.trans hj.symm))
    (fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hs i).1, i + 1, rfl⟩)
    (fun v ⟨j, hj⟩ => ⟨q (j + 1), hj ▸ (hs j).2, j + 1, rfl⟩)
