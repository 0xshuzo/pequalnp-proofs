import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28207 : let N : List (List ℕ) := [[2, 7, 12], [2, 3, 4, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [1, 13], [1, 14], [1, 15], [1, 16], [0, 1, 8, 13, 14]]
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
    have A11 := hP 11
    have A12 := hP 12
    have A13 := hP 13
    have A14 := hP 14
    have A15 := hP 15
    have A16 := hP 16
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
    have B11 := hQ 11
    have B12 := hQ 12
    have B13 := hQ 13
    have B14 := hQ 14
    have B15 := hQ 15
    have B16 := hQ 16
    simp only [N, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
      exists_eq_or_imp, or_false, exists_eq_left] at A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 
    have nb0 : ¬ B 0 := fun h => hD 0 a0 h
    have na1 : ¬ A 1 := fun h => hD 1 h b1
    by_cases a15 : A 15
    · have a16 : A 16 := by rcases A15 a15 with h | h; exacts [(na1 h).elim, h]
      have nb15 : ¬ B 15 := fun h => hD 15 a15 h
      have nb16 : ¬ B 16 := fun h => hD 16 a16 h
      have nb11 : ¬ B 11 := fun h => by rcases B11 h with h | h; exacts [nb0 h, nb16 h]
      have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
      have nb10 : ¬ B 10 := fun h => by rcases B10 h with h | h | h; exacts [nb11 h, nb15 h, nb16 h]
      have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
      by_cases a14 : A 14
      · have nb14 : ¬ B 14 := fun h => hD 14 a14 h
        have nb9 : ¬ B 9 := fun h => by rcases B9 h with h | h | h; exacts [nb10 h, nb14 h, nb15 h]
        have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
        by_cases b8 : B 8
        · have b13 : B 13 := by rcases B8 b8 with h | h | h; exacts [(nb9 h).elim, h, (nb14 h).elim]
          have na8 : ¬ A 8 := fun h => hD 8 h b8
          have na13 : ¬ A 13 := fun h => hD 13 h b13
          have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h; exacts [na1 h, na13 h]
          have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
          have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na7 h).elim, (na12 h).elim]
          have a3 : A 3 := by rcases A2 a2 with h | h | h; exacts [h, (na7 h).elim, (na8 h).elim]
          have nb2 : ¬ B 2 := fun h => hD 2 a2 h
          have nb3 : ¬ B 3 := fun h => hD 3 a3 h
          rcases B1 b1 with h | h | h | h | h
          exacts [nb2 h, nb3 h, nb4 h, nb5 h, nb6 h]
        · have nb8 := b8
          have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb8 h, nb9 h]
          have b2 : B 2 := by rcases B1 b1 with h | h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb5 h).elim, (nb6 h).elim]
          have b7 : B 7 := by rcases B2 b2 with h | h | h; exacts [(nb3 h).elim, h, (nb8 h).elim]
          have na2 : ¬ A 2 := fun h => hD 2 h b2
          have na7 : ¬ A 7 := fun h => hD 7 h b7
          have a12 : A 12 := by rcases A0 a0 with h | h | h; exacts [(na2 h).elim, (na7 h).elim, h]
          have a13 : A 13 := by rcases A12 a12 with h | h; exacts [(na1 h).elim, h]
          have nb12 : ¬ B 12 := fun h => hD 12 a12 h
          have nb13 : ¬ B 13 := fun h => hD 13 a13 h
          rcases B7 b7 with h | h | h
          exacts [nb8 h, nb12 h, nb13 h]
      · have na14 := a14
        have na13 : ¬ A 13 := fun h => by rcases A13 h with h | h; exacts [na1 h, na14 h]
        have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h; exacts [na1 h, na13 h]
        by_cases a8 : A 8
        · have a9 : A 9 := by rcases A8 a8 with h | h | h; exacts [h, (na13 h).elim, (na14 h).elim]
          have nb8 : ¬ B 8 := fun h => hD 8 a8 h
          have nb9 : ¬ B 9 := fun h => hD 9 a9 h
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
          have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb8 h, nb9 h]
          have b2 : B 2 := by rcases B1 b1 with h | h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb5 h).elim, (nb6 h).elim]
          have b7 : B 7 := by rcases B2 b2 with h | h | h; exacts [(nb3 h).elim, h, (nb8 h).elim]
          have na2 : ¬ A 2 := fun h => hD 2 h b2
          have na7 : ¬ A 7 := fun h => hD 7 h b7
          rcases A0 a0 with h | h | h
          exacts [na2 h, na7 h, na12 h]
        · have na8 := a8
          have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
          have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na7 h).elim, (na12 h).elim]
          have a3 : A 3 := by rcases A2 a2 with h | h | h; exacts [h, (na7 h).elim, (na8 h).elim]
          have nb2 : ¬ B 2 := fun h => hD 2 a2 h
          have nb3 : ¬ B 3 := fun h => hD 3 a3 h
          have b4 : B 4 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, h, (nb5 h).elim, (nb6 h).elim]
          have b9 : B 9 := by rcases B4 b4 with h | h | h; exacts [(nb5 h).elim, h, (nb10 h).elim]
          have b14 : B 14 := by rcases B9 b9 with h | h | h; exacts [(nb10 h).elim, h, (nb15 h).elim]
          have na4 : ¬ A 4 := fun h => hD 4 h b4
          have na9 : ¬ A 9 := fun h => hD 9 h b9
          rcases A3 a3 with h | h | h
          exacts [na4 h, na8 h, na9 h]
    · have na15 := a15
      have na14 : ¬ A 14 := fun h => by rcases A14 h with h | h; exacts [na1 h, na15 h]
      have na13 : ¬ A 13 := fun h => by rcases A13 h with h | h; exacts [na1 h, na14 h]
      have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h; exacts [na1 h, na13 h]
      by_cases a8 : A 8
      · have a9 : A 9 := by rcases A8 a8 with h | h | h; exacts [h, (na13 h).elim, (na14 h).elim]
        have a10 : A 10 := by rcases A9 a9 with h | h | h; exacts [h, (na14 h).elim, (na15 h).elim]
        have nb8 : ¬ B 8 := fun h => hD 8 a8 h
        have nb9 : ¬ B 9 := fun h => hD 9 a9 h
        have nb10 : ¬ B 10 := fun h => hD 10 a10 h
        by_cases a11 : A 11
        · have nb11 : ¬ B 11 := fun h => hD 11 a11 h
          have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
          have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
          have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb8 h, nb9 h]
          have b2 : B 2 := by rcases B1 b1 with h | h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb5 h).elim, (nb6 h).elim]
          have b7 : B 7 := by rcases B2 b2 with h | h | h; exacts [(nb3 h).elim, h, (nb8 h).elim]
          have na2 : ¬ A 2 := fun h => hD 2 h b2
          have na7 : ¬ A 7 := fun h => hD 7 h b7
          rcases A0 a0 with h | h | h
          exacts [na2 h, na7 h, na12 h]
        · have na11 := a11
          have a16 : A 16 := by rcases A10 a10 with h | h | h; exacts [(na11 h).elim, (na15 h).elim, h]
          have nb16 : ¬ B 16 := fun h => hD 16 a16 h
          have nb11 : ¬ B 11 := fun h => by rcases B11 h with h | h; exacts [nb0 h, nb16 h]
          have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
          have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
          have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb8 h, nb9 h]
          have b2 : B 2 := by rcases B1 b1 with h | h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb5 h).elim, (nb6 h).elim]
          have b7 : B 7 := by rcases B2 b2 with h | h | h; exacts [(nb3 h).elim, h, (nb8 h).elim]
          have na2 : ¬ A 2 := fun h => hD 2 h b2
          have na7 : ¬ A 7 := fun h => hD 7 h b7
          rcases A0 a0 with h | h | h
          exacts [na2 h, na7 h, na12 h]
      · have na8 := a8
        have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
        have a2 : A 2 := by rcases A0 a0 with h | h | h; exacts [h, (na7 h).elim, (na12 h).elim]
        have a3 : A 3 := by rcases A2 a2 with h | h | h; exacts [h, (na7 h).elim, (na8 h).elim]
        have nb2 : ¬ B 2 := fun h => hD 2 a2 h
        have nb3 : ¬ B 3 := fun h => hD 3 a3 h
        by_cases a9 : A 9
        · have a10 : A 10 := by rcases A9 a9 with h | h | h; exacts [h, (na14 h).elim, (na15 h).elim]
          have nb9 : ¬ B 9 := fun h => hD 9 a9 h
          have nb10 : ¬ B 10 := fun h => hD 10 a10 h
          by_cases b16 : B 16
          · have na16 : ¬ A 16 := fun h => hD 16 h b16
            have a11 : A 11 := by rcases A10 a10 with h | h | h; exacts [h, (na15 h).elim, (na16 h).elim]
            have nb11 : ¬ B 11 := fun h => hD 11 a11 h
            have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
            have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
            have b4 : B 4 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, h, (nb5 h).elim, (nb6 h).elim]
            rcases B4 b4 with h | h | h
            exacts [nb5 h, nb9 h, nb10 h]
          · have nb16 := b16
            have nb11 : ¬ B 11 := fun h => by rcases B11 h with h | h; exacts [nb0 h, nb16 h]
            have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
            have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
            have b4 : B 4 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, h, (nb5 h).elim, (nb6 h).elim]
            rcases B4 b4 with h | h | h
            exacts [nb5 h, nb9 h, nb10 h]
        · have na9 := a9
          have a4 : A 4 := by rcases A3 a3 with h | h | h; exacts [h, (na8 h).elim, (na9 h).elim]
          have nb4 : ¬ B 4 := fun h => hD 4 a4 h
          by_cases b11 : B 11
          · have b16 : B 16 := by rcases B11 b11 with h | h; exacts [(nb0 h).elim, h]
            have na11 : ¬ A 11 := fun h => hD 11 h b11
            have na16 : ¬ A 16 := fun h => hD 16 h b16
            have na10 : ¬ A 10 := fun h => by rcases A10 h with h | h | h; exacts [na11 h, na15 h, na16 h]
            have a5 : A 5 := by rcases A4 a4 with h | h | h; exacts [h, (na9 h).elim, (na10 h).elim]
            have a6 : A 6 := by rcases A5 a5 with h | h | h; exacts [h, (na10 h).elim, (na11 h).elim]
            have nb5 : ¬ B 5 := fun h => hD 5 a5 h
            have nb6 : ¬ B 6 := fun h => hD 6 a6 h
            rcases B1 b1 with h | h | h | h | h
            exacts [nb2 h, nb3 h, nb4 h, nb5 h, nb6 h]
          · have nb11 := b11
            have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
            have b5 : B 5 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, (nb4 h).elim, h, (nb6 h).elim]
            have b10 : B 10 := by rcases B5 b5 with h | h | h; exacts [(nb6 h).elim, h, (nb11 h).elim]
            have na5 : ¬ A 5 := fun h => hD 5 h b5
            have na10 : ¬ A 10 := fun h => hD 10 h b10
            rcases A4 a4 with h | h | h
            exacts [na5 h, na9 h, na10 h]
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  refine key (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v) ⟨0, hp0⟩ ⟨0, hq0⟩ ?_ ?_ ?_
  · rintro v ⟨i, rfl⟩
    exact ⟨p (i + 1), (hstep i).1, i + 1, rfl⟩
  · rintro v ⟨j, rfl⟩
    exact ⟨q (j + 1), (hstep j).2, j + 1, rfl⟩
  · rintro v ⟨i, rfl⟩ ⟨j, hj⟩
    exact hdis i j hj.symm
