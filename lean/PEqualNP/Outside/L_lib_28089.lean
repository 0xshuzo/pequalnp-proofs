import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28089 : let N : List (List ℕ) := [[2, 8], [2, 3, 4, 6], [3, 8], [4, 9, 10], [5, 10], [6, 11, 12], [7, 12], [0, 13], [9, 14, 15], [10, 15], [11, 16, 17], [12, 17], [13, 18, 19], [0, 19], [1, 15], [1, 16], [1, 17], [1, 18], [1, 19], [0, 1]]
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
    have A17 := hP 17
    have A18 := hP 18
    have A19 := hP 19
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
    have B17 := hQ 17
    have B18 := hQ 18
    have B19 := hQ 19
    simp only [N, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
      exists_eq_or_imp, or_false, exists_eq_left] at A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 B18 B19
    have nb0 : ¬ B 0 := fun h => hD 0 a0 h
    have na1 : ¬ A 1 := fun h => hD 1 h b1
    by_cases a18 : A 18
    · have a19 : A 19 := by rcases A18 a18 with h | h; exacts [(na1 h).elim, h]
      have nb18 : ¬ B 18 := fun h => hD 18 a18 h
      have nb19 : ¬ B 19 := fun h => hD 19 a19 h
      have nb13 : ¬ B 13 := fun h => by rcases B13 h with h | h; exacts [nb0 h, nb19 h]
      have nb7 : ¬ B 7 := fun h => by rcases B7 h with h | h; exacts [nb0 h, nb13 h]
      have nb12 : ¬ B 12 := fun h => by rcases B12 h with h | h | h; exacts [nb13 h, nb18 h, nb19 h]
      have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb7 h, nb12 h]
      by_cases a17 : A 17
      · have nb17 : ¬ B 17 := fun h => hD 17 a17 h
        have nb11 : ¬ B 11 := fun h => by rcases B11 h with h | h; exacts [nb12 h, nb17 h]
        have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb11 h, nb12 h]
        by_cases a16 : A 16
        · have nb16 : ¬ B 16 := fun h => hD 16 a16 h
          have nb10 : ¬ B 10 := fun h => by rcases B10 h with h | h | h; exacts [nb11 h, nb16 h, nb17 h]
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h; exacts [nb5 h, nb10 h]
          by_cases b3 : B 3
          · have b9 : B 9 := by rcases B3 b3 with h | h | h; exacts [(nb4 h).elim, h, (nb10 h).elim]
            have b15 : B 15 := by rcases B9 b9 with h | h; exacts [(nb10 h).elim, h]
            have na3 : ¬ A 3 := fun h => hD 3 h b3
            have na9 : ¬ A 9 := fun h => hD 9 h b9
            have na15 : ¬ A 15 := fun h => hD 15 h b15
            have na14 : ¬ A 14 := fun h => by rcases A14 h with h | h; exacts [na1 h, na15 h]
            have na8 : ¬ A 8 := fun h => by rcases A8 h with h | h | h; exacts [na9 h, na14 h, na15 h]
            have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na8 h).elim]
            rcases A2 a2 with h | h
            exacts [na3 h, na8 h]
          · have nb3 := b3
            have b2 : B 2 := by rcases B1 b1 with h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb6 h).elim]
            have b8 : B 8 := by rcases B2 b2 with h | h; exacts [(nb3 h).elim, h]
            have na2 : ¬ A 2 := fun h => hD 2 h b2
            have na8 : ¬ A 8 := fun h => hD 8 h b8
            rcases A0 a0 with h | h
            exacts [na2 h, na8 h]
        · have na16 := a16
          have na15 : ¬ A 15 := fun h => by rcases A15 h with h | h; exacts [na1 h, na16 h]
          have na14 : ¬ A 14 := fun h => by rcases A14 h with h | h; exacts [na1 h, na15 h]
          by_cases a8 : A 8
          · have a9 : A 9 := by rcases A8 a8 with h | h | h; exacts [h, (na14 h).elim, (na15 h).elim]
            have a10 : A 10 := by rcases A9 a9 with h | h; exacts [h, (na15 h).elim]
            have nb8 : ¬ B 8 := fun h => hD 8 a8 h
            have nb9 : ¬ B 9 := fun h => hD 9 a9 h
            have nb10 : ¬ B 10 := fun h => hD 10 a10 h
            have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h; exacts [nb5 h, nb10 h]
            have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb9 h, nb10 h]
            have b2 : B 2 := by rcases B1 b1 with h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb6 h).elim]
            rcases B2 b2 with h | h
            exacts [nb3 h, nb8 h]
          · have na8 := a8
            have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na8 h).elim]
            have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na8 h).elim]
            have nb2 : ¬ B 2 := fun h => hD 2 a2 h
            have nb3 : ¬ B 3 := fun h => hD 3 a3 h
            have b4 : B 4 := by rcases B1 b1 with h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, h, (nb6 h).elim]
            have b10 : B 10 := by rcases B4 b4 with h | h; exacts [(nb5 h).elim, h]
            have b16 : B 16 := by rcases B10 b10 with h | h | h; exacts [(nb11 h).elim, h, (nb17 h).elim]
            have na4 : ¬ A 4 := fun h => hD 4 h b4
            have na10 : ¬ A 10 := fun h => hD 10 h b10
            have a9 : A 9 := by rcases A3 a3 with h | h | h; exacts [(na4 h).elim, h, (na10 h).elim]
            rcases A9 a9 with h | h
            exacts [na10 h, na15 h]
      · have na17 := a17
        have na16 : ¬ A 16 := fun h => by rcases A16 h with h | h; exacts [na1 h, na17 h]
        have na15 : ¬ A 15 := fun h => by rcases A15 h with h | h; exacts [na1 h, na16 h]
        have na14 : ¬ A 14 := fun h => by rcases A14 h with h | h; exacts [na1 h, na15 h]
        by_cases a9 : A 9
        · have a10 : A 10 := by rcases A9 a9 with h | h; exacts [h, (na15 h).elim]
          have a11 : A 11 := by rcases A10 a10 with h | h | h; exacts [h, (na16 h).elim, (na17 h).elim]
          have a12 : A 12 := by rcases A11 a11 with h | h; exacts [h, (na17 h).elim]
          have nb9 : ¬ B 9 := fun h => hD 9 a9 h
          have nb10 : ¬ B 10 := fun h => hD 10 a10 h
          have nb11 : ¬ B 11 := fun h => hD 11 a11 h
          have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb11 h, nb12 h]
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h; exacts [nb5 h, nb10 h]
          have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb9 h, nb10 h]
          have b2 : B 2 := by rcases B1 b1 with h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb6 h).elim]
          have b8 : B 8 := by rcases B2 b2 with h | h; exacts [(nb3 h).elim, h]
          have na2 : ¬ A 2 := fun h => hD 2 h b2
          have na8 : ¬ A 8 := fun h => hD 8 h b8
          rcases A0 a0 with h | h
          exacts [na2 h, na8 h]
        · have na9 := a9
          have na8 : ¬ A 8 := fun h => by rcases A8 h with h | h | h; exacts [na9 h, na14 h, na15 h]
          have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na8 h).elim]
          have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na8 h).elim]
          have nb2 : ¬ B 2 := fun h => hD 2 a2 h
          have nb3 : ¬ B 3 := fun h => hD 3 a3 h
          have b4 : B 4 := by rcases B1 b1 with h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, h, (nb6 h).elim]
          have na4 : ¬ A 4 := fun h => hD 4 h b4
          have a10 : A 10 := by rcases A3 a3 with h | h | h; exacts [(na4 h).elim, (na9 h).elim, h]
          have a11 : A 11 := by rcases A10 a10 with h | h | h; exacts [h, (na16 h).elim, (na17 h).elim]
          have a12 : A 12 := by rcases A11 a11 with h | h; exacts [h, (na17 h).elim]
          have nb10 : ¬ B 10 := fun h => hD 10 a10 h
          have nb11 : ¬ B 11 := fun h => hD 11 a11 h
          have b5 : B 5 := by rcases B4 b4 with h | h; exacts [h, (nb10 h).elim]
          rcases B5 b5 with h | h | h
          exacts [nb6 h, nb11 h, nb12 h]
    · have na18 := a18
      have na17 : ¬ A 17 := fun h => by rcases A17 h with h | h; exacts [na1 h, na18 h]
      have na16 : ¬ A 16 := fun h => by rcases A16 h with h | h; exacts [na1 h, na17 h]
      have na15 : ¬ A 15 := fun h => by rcases A15 h with h | h; exacts [na1 h, na16 h]
      have na14 : ¬ A 14 := fun h => by rcases A14 h with h | h; exacts [na1 h, na15 h]
      by_cases a10 : A 10
      · have a11 : A 11 := by rcases A10 a10 with h | h | h; exacts [h, (na16 h).elim, (na17 h).elim]
        have a12 : A 12 := by rcases A11 a11 with h | h; exacts [h, (na17 h).elim]
        have nb10 : ¬ B 10 := fun h => hD 10 a10 h
        have nb11 : ¬ B 11 := fun h => hD 11 a11 h
        have nb12 : ¬ B 12 := fun h => hD 12 a12 h
        by_cases a19 : A 19
        · have nb19 : ¬ B 19 := fun h => hD 19 a19 h
          have nb13 : ¬ B 13 := fun h => by rcases B13 h with h | h; exacts [nb0 h, nb19 h]
          have nb7 : ¬ B 7 := fun h => by rcases B7 h with h | h; exacts [nb0 h, nb13 h]
          have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb7 h, nb12 h]
          have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb11 h, nb12 h]
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h; exacts [nb5 h, nb10 h]
          by_cases a8 : A 8
          · have a9 : A 9 := by rcases A8 a8 with h | h | h; exacts [h, (na14 h).elim, (na15 h).elim]
            have nb8 : ¬ B 8 := fun h => hD 8 a8 h
            have nb9 : ¬ B 9 := fun h => hD 9 a9 h
            have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb9 h, nb10 h]
            have b2 : B 2 := by rcases B1 b1 with h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb6 h).elim]
            rcases B2 b2 with h | h
            exacts [nb3 h, nb8 h]
          · have na8 := a8
            have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na8 h).elim]
            have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na8 h).elim]
            have nb2 : ¬ B 2 := fun h => hD 2 a2 h
            have nb3 : ¬ B 3 := fun h => hD 3 a3 h
            rcases B1 b1 with h | h | h | h
            exacts [nb2 h, nb3 h, nb4 h, nb6 h]
        · have na19 := a19
          have a13 : A 13 := by rcases A12 a12 with h | h | h; exacts [h, (na18 h).elim, (na19 h).elim]
          have nb13 : ¬ B 13 := fun h => hD 13 a13 h
          have nb7 : ¬ B 7 := fun h => by rcases B7 h with h | h; exacts [nb0 h, nb13 h]
          have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb7 h, nb12 h]
          have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb11 h, nb12 h]
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h; exacts [nb5 h, nb10 h]
          by_cases a8 : A 8
          · have a9 : A 9 := by rcases A8 a8 with h | h | h; exacts [h, (na14 h).elim, (na15 h).elim]
            have nb8 : ¬ B 8 := fun h => hD 8 a8 h
            have nb9 : ¬ B 9 := fun h => hD 9 a9 h
            have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb9 h, nb10 h]
            have b2 : B 2 := by rcases B1 b1 with h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb6 h).elim]
            rcases B2 b2 with h | h
            exacts [nb3 h, nb8 h]
          · have na8 := a8
            have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na8 h).elim]
            have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na8 h).elim]
            have nb2 : ¬ B 2 := fun h => hD 2 a2 h
            have nb3 : ¬ B 3 := fun h => hD 3 a3 h
            rcases B1 b1 with h | h | h | h
            exacts [nb2 h, nb3 h, nb4 h, nb6 h]
      · have na10 := a10
        have na9 : ¬ A 9 := fun h => by rcases A9 h with h | h; exacts [na10 h, na15 h]
        have na8 : ¬ A 8 := fun h => by rcases A8 h with h | h | h; exacts [na9 h, na14 h, na15 h]
        have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na8 h).elim]
        have a3 : A 3 := by rcases A2 a2 with h | h; exacts [h, (na8 h).elim]
        have a4 : A 4 := by rcases A3 a3 with h | h | h; exacts [h, (na9 h).elim, (na10 h).elim]
        have a5 : A 5 := by rcases A4 a4 with h | h; exacts [h, (na10 h).elim]
        have nb2 : ¬ B 2 := fun h => hD 2 a2 h
        have nb3 : ¬ B 3 := fun h => hD 3 a3 h
        have nb4 : ¬ B 4 := fun h => hD 4 a4 h
        have nb5 : ¬ B 5 := fun h => hD 5 a5 h
        have b6 : B 6 := by rcases B1 b1 with h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, (nb4 h).elim, h]
        have na6 : ¬ A 6 := fun h => hD 6 h b6
        by_cases a11 : A 11
        · have a12 : A 12 := by rcases A11 a11 with h | h; exacts [h, (na17 h).elim]
          have nb11 : ¬ B 11 := fun h => hD 11 a11 h
          have nb12 : ¬ B 12 := fun h => hD 12 a12 h
          have b7 : B 7 := by rcases B6 b6 with h | h; exacts [h, (nb12 h).elim]
          have b13 : B 13 := by rcases B7 b7 with h | h; exacts [(nb0 h).elim, h]
          have b19 : B 19 := by rcases B13 b13 with h | h; exacts [(nb0 h).elim, h]
          have na7 : ¬ A 7 := fun h => hD 7 h b7
          have na13 : ¬ A 13 := fun h => hD 13 h b13
          have na19 : ¬ A 19 := fun h => hD 19 h b19
          rcases A12 a12 with h | h | h
          exacts [na13 h, na18 h, na19 h]
        · have na11 := a11
          have a12 : A 12 := by rcases A5 a5 with h | h | h; exacts [(na6 h).elim, (na11 h).elim, h]
          have nb12 : ¬ B 12 := fun h => hD 12 a12 h
          have b7 : B 7 := by rcases B6 b6 with h | h; exacts [h, (nb12 h).elim]
          have b13 : B 13 := by rcases B7 b7 with h | h; exacts [(nb0 h).elim, h]
          have b19 : B 19 := by rcases B13 b13 with h | h; exacts [(nb0 h).elim, h]
          have na7 : ¬ A 7 := fun h => hD 7 h b7
          have na13 : ¬ A 13 := fun h => hD 13 h b13
          have na19 : ¬ A 19 := fun h => hD 19 h b19
          rcases A12 a12 with h | h | h
          exacts [na13 h, na18 h, na19 h]
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  refine key (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v) ⟨0, hp0⟩ ⟨0, hq0⟩ ?_ ?_ ?_
  · rintro v ⟨i, rfl⟩
    exact ⟨p (i + 1), (hstep i).1, i + 1, rfl⟩
  · rintro v ⟨j, rfl⟩
    exact ⟨q (j + 1), (hstep j).2, j + 1, rfl⟩
  · rintro v ⟨i, rfl⟩ ⟨j, hj⟩
    exact hdis i j hj.symm
