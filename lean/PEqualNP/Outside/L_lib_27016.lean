import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27016 : let N : List (List ℕ) := [[2, 5, 8], [2, 3, 4], [3, 5], [4, 5, 6], [0, 6, 7], [6, 8], [7, 9], [0, 9, 10], [1, 6, 9], [1, 7, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  have key : ∀ A B : ℕ → Prop, A 0 → B 1 → (∀ v, A v → ∃ w ∈ N.getD v [], A w) →
      (∀ v, B v → ∃ w ∈ N.getD v [], B w) → (∀ v, A v → B v → False) → False := by
    intro A B a0 b1 hP hQ hD
    have A0 := hP 0
    have A1 := hP 1
    have A2 := hP 2
    have A3 := hP 3
    have A4 := hP 4
    have A5 := hP 5
    have A6 := hP 6
    have A7 := hP 7
    have A8 := hP 8
    have A9 := hP 9
    have A10 := hP 10
    have B0 := hQ 0
    have B1 := hQ 1
    have B2 := hQ 2
    have B3 := hQ 3
    have B4 := hQ 4
    have B5 := hQ 5
    have B6 := hQ 6
    have B7 := hQ 7
    have B8 := hQ 8
    have B9 := hQ 9
    have B10 := hQ 10
    simp only [N, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
      exists_eq_or_imp, or_false, exists_eq_left] at A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10
    have nb0 : ¬ B 0 := fun h => hD 0 a0 h
    have na1 : ¬ A 1 := fun h => hD 1 h b1
    by_cases b10 : B 10
    · have na10 : ¬ A 10 := fun h => hD 10 h b10
      by_cases a7 : A 7
      · have nb7 : ¬ B 7 := fun h => hD 7 a7 h
        by_cases b6 : B 6
        · have b9 : B 9 := by rcases B6 b6 with h | h; exacts [(nb7 h).elim, h]
          have na6 : ¬ A 6 := fun h => hD 6 h b6
          have na9 : ¬ A 9 := fun h => hD 9 h b9
          have na8 : ¬ A 8 := fun h => by rcases A8 h with h | h | h; exacts [na1 h, na6 h, na9 h]
          have na5 : ¬ A 5 := fun h => by rcases A5 h with h | h; exacts [na6 h, na8 h]
          have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na5 h).elim, (na8 h).elim]
          have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na5 h).elim]
          have a4 : A 4 := by rcases A3 a3 with h | h | h; exacts [h, (na5 h).elim, (na6 h).elim]
          have nb2 : ¬ B 2 := fun h => hD 2 a2 h
          have nb3 : ¬ B 3 := fun h => hD 3 a3 h
          have nb4 : ¬ B 4 := fun h => hD 4 a4 h
          rcases B1 b1 with h | h | h
          exacts [nb2 h, nb3 h, nb4 h]
        · have nb6 := b6
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb0 h, nb6 h, nb7 h]
          by_cases b5 : B 5
          · have b8 : B 8 := by rcases B5 b5 with h | h; exacts [(nb6 h).elim, h]
            have na5 : ¬ A 5 := fun h => hD 5 h b5
            have na8 : ¬ A 8 := fun h => hD 8 h b8
            have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na5 h).elim, (na8 h).elim]
            have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na5 h).elim]
            have nb2 : ¬ B 2 := fun h => hD 2 a2 h
            have nb3 : ¬ B 3 := fun h => hD 3 a3 h
            rcases B1 b1 with h | h | h
            exacts [nb2 h, nb3 h, nb4 h]
          · have nb5 := b5
            have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb5 h, nb6 h]
            have b2 : B 2 := by rcases B1 b1 with h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim]
            rcases B2 b2 with h | h
            exacts [nb3 h, nb5 h]
      · have na7 := a7
        have na9 : ¬ A 9 := fun h => by rcases A9 h with h | h | h; exacts [na1 h, na7 h, na10 h]
        have na6 : ¬ A 6 := fun h => by rcases A6 h with h | h; exacts [na7 h, na9 h]
        have na8 : ¬ A 8 := fun h => by rcases A8 h with h | h | h; exacts [na1 h, na6 h, na9 h]
        have na5 : ¬ A 5 := fun h => by rcases A5 h with h | h; exacts [na6 h, na8 h]
        have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na5 h).elim, (na8 h).elim]
        have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na5 h).elim]
        have a4 : A 4 := by rcases A3 a3 with h | h | h; exacts [h, (na5 h).elim, (na6 h).elim]
        have nb2 : ¬ B 2 := fun h => hD 2 a2 h
        have nb3 : ¬ B 3 := fun h => hD 3 a3 h
        have nb4 : ¬ B 4 := fun h => hD 4 a4 h
        rcases B1 b1 with h | h | h
        exacts [nb2 h, nb3 h, nb4 h]
    · have nb10 := b10
      by_cases b9 : B 9
      · have na9 : ¬ A 9 := fun h => hD 9 h b9
        by_cases a6 : A 6
        · have a7 : A 7 := by rcases A6 a6 with h | h; exacts [h, (na9 h).elim]
          have nb6 : ¬ B 6 := fun h => hD 6 a6 h
          have nb7 : ¬ B 7 := fun h => hD 7 a7 h
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb0 h, nb6 h, nb7 h]
          by_cases b5 : B 5
          · have b8 : B 8 := by rcases B5 b5 with h | h; exacts [(nb6 h).elim, h]
            have na5 : ¬ A 5 := fun h => hD 5 h b5
            have na8 : ¬ A 8 := fun h => hD 8 h b8
            have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na5 h).elim, (na8 h).elim]
            have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na5 h).elim]
            have nb2 : ¬ B 2 := fun h => hD 2 a2 h
            have nb3 : ¬ B 3 := fun h => hD 3 a3 h
            rcases B1 b1 with h | h | h
            exacts [nb2 h, nb3 h, nb4 h]
          · have nb5 := b5
            have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb5 h, nb6 h]
            have b2 : B 2 := by rcases B1 b1 with h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim]
            rcases B2 b2 with h | h
            exacts [nb3 h, nb5 h]
        · have na6 := a6
          have na8 : ¬ A 8 := fun h => by rcases A8 h with h | h | h; exacts [na1 h, na6 h, na9 h]
          have na5 : ¬ A 5 := fun h => by rcases A5 h with h | h; exacts [na6 h, na8 h]
          have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na5 h).elim, (na8 h).elim]
          have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na5 h).elim]
          have a4 : A 4 := by rcases A3 a3 with h | h | h; exacts [h, (na5 h).elim, (na6 h).elim]
          have nb2 : ¬ B 2 := fun h => hD 2 a2 h
          have nb3 : ¬ B 3 := fun h => hD 3 a3 h
          have nb4 : ¬ B 4 := fun h => hD 4 a4 h
          rcases B1 b1 with h | h | h
          exacts [nb2 h, nb3 h, nb4 h]
      · have nb9 := b9
        have nb7 : ¬ B 7 := fun h => by rcases B7 h with h | h | h; exacts [nb0 h, nb9 h, nb10 h]
        have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb7 h, nb9 h]
        have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb0 h, nb6 h, nb7 h]
        by_cases b5 : B 5
        · have b8 : B 8 := by rcases B5 b5 with h | h; exacts [(nb6 h).elim, h]
          have na5 : ¬ A 5 := fun h => hD 5 h b5
          have na8 : ¬ A 8 := fun h => hD 8 h b8
          have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na5 h).elim, (na8 h).elim]
          have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na5 h).elim]
          have nb2 : ¬ B 2 := fun h => hD 2 a2 h
          have nb3 : ¬ B 3 := fun h => hD 3 a3 h
          rcases B1 b1 with h | h | h
          exacts [nb2 h, nb3 h, nb4 h]
        · have nb5 := b5
          have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb5 h, nb6 h]
          have b2 : B 2 := by rcases B1 b1 with h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim]
          rcases B2 b2 with h | h
          exacts [nb3 h, nb5 h]
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  refine key (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v) ⟨0, hp0⟩ ⟨0, hq0⟩ ?_ ?_ ?_
  · rintro v ⟨i, rfl⟩
    exact ⟨p (i + 1), (hstep i).1, i + 1, rfl⟩
  · rintro v ⟨j, rfl⟩
    exact ⟨q (j + 1), (hstep j).2, j + 1, rfl⟩
  · rintro v ⟨i, rfl⟩ ⟨j, hj⟩
    exact hdis i j hj.symm
