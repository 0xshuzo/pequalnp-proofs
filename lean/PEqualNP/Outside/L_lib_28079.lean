import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28079 : let N : List (List ℕ) := [[2, 7], [2, 3, 4, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [1, 18], [1, 19], [1, 20], [1, 21], [0, 1]]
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
    have A20 := hP 20
    have A21 := hP 21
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
    have B20 := hQ 20
    have B21 := hQ 21
    simp only [N, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
      exists_eq_or_imp, or_false, exists_eq_left] at A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 B18 B19 B20 B21
    have nb0 : ¬ B 0 := fun h => hD 0 a0 h
    have na1 : ¬ A 1 := fun h => hD 1 h b1
    by_cases a21 : A 21
    · have nb21 : ¬ B 21 := fun h => hD 21 a21 h
      have nb16 : ¬ B 16 := fun h => by rcases B16 h with h | h; exacts [nb0 h, nb21 h]
      have nb11 : ¬ B 11 := fun h => by rcases B11 h with h | h; exacts [nb0 h, nb16 h]
      have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
      by_cases a20 : A 20
      · have nb20 : ¬ B 20 := fun h => hD 20 a20 h
        have nb15 : ¬ B 15 := fun h => by rcases B15 h with h | h | h; exacts [nb16 h, nb20 h, nb21 h]
        have nb10 : ¬ B 10 := fun h => by rcases B10 h with h | h | h; exacts [nb11 h, nb15 h, nb16 h]
        have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
        by_cases b19 : B 19
        · have na19 : ¬ A 19 := fun h => hD 19 h b19
          have na18 : ¬ A 18 := fun h => by rcases A18 h with h | h; exacts [na1 h, na19 h]
          have na17 : ¬ A 17 := fun h => by rcases A17 h with h | h; exacts [na1 h, na18 h]
          by_cases b14 : B 14
          · have na14 : ¬ A 14 := fun h => hD 14 h b14
            have na13 : ¬ A 13 := fun h => by rcases A13 h with h | h | h; exacts [na14 h, na18 h, na19 h]
            have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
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
              rcases A0 a0 with h | h
              exacts [na2 h, na7 h]
            · have na8 := a8
              have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
              have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
              have a3 : A 3 := by rcases A2 a2 with h | h | h; exacts [h, (na7 h).elim, (na8 h).elim]
              have nb2 : ¬ B 2 := fun h => hD 2 a2 h
              have nb3 : ¬ B 3 := fun h => hD 3 a3 h
              have b4 : B 4 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, h, (nb5 h).elim, (nb6 h).elim]
              have b9 : B 9 := by rcases B4 b4 with h | h | h; exacts [(nb5 h).elim, h, (nb10 h).elim]
              have na4 : ¬ A 4 := fun h => hD 4 h b4
              have na9 : ¬ A 9 := fun h => hD 9 h b9
              rcases A3 a3 with h | h | h
              exacts [na4 h, na8 h, na9 h]
          · have nb14 := b14
            have nb9 : ¬ B 9 := fun h => by rcases B9 h with h | h | h; exacts [nb10 h, nb14 h, nb15 h]
            have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
            by_cases b8 : B 8
            · have b13 : B 13 := by rcases B8 b8 with h | h | h; exacts [(nb9 h).elim, h, (nb14 h).elim]
              have na8 : ¬ A 8 := fun h => hD 8 h b8
              have na13 : ¬ A 13 := fun h => hD 13 h b13
              have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
              have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
              have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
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
              rcases A0 a0 with h | h
              exacts [na2 h, na7 h]
        · have nb19 := b19
          have nb14 : ¬ B 14 := fun h => by rcases B14 h with h | h | h; exacts [nb15 h, nb19 h, nb20 h]
          have nb9 : ¬ B 9 := fun h => by rcases B9 h with h | h | h; exacts [nb10 h, nb14 h, nb15 h]
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
          by_cases b8 : B 8
          · have b13 : B 13 := by rcases B8 b8 with h | h | h; exacts [(nb9 h).elim, h, (nb14 h).elim]
            have b18 : B 18 := by rcases B13 b13 with h | h | h; exacts [(nb14 h).elim, h, (nb19 h).elim]
            have na8 : ¬ A 8 := fun h => hD 8 h b8
            have na13 : ¬ A 13 := fun h => hD 13 h b13
            have na18 : ¬ A 18 := fun h => hD 18 h b18
            have na17 : ¬ A 17 := fun h => by rcases A17 h with h | h; exacts [na1 h, na18 h]
            have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
            have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
            have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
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
            rcases A0 a0 with h | h
            exacts [na2 h, na7 h]
      · have na20 := a20
        have na19 : ¬ A 19 := fun h => by rcases A19 h with h | h; exacts [na1 h, na20 h]
        have na18 : ¬ A 18 := fun h => by rcases A18 h with h | h; exacts [na1 h, na19 h]
        have na17 : ¬ A 17 := fun h => by rcases A17 h with h | h; exacts [na1 h, na18 h]
        by_cases a15 : A 15
        · have nb15 : ¬ B 15 := fun h => hD 15 a15 h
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
              have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
              have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
              have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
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
              rcases A0 a0 with h | h
              exacts [na2 h, na7 h]
          · have na14 := a14
            have na13 : ¬ A 13 := fun h => by rcases A13 h with h | h | h; exacts [na14 h, na18 h, na19 h]
            have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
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
              rcases A0 a0 with h | h
              exacts [na2 h, na7 h]
            · have na8 := a8
              have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
              have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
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
          have na14 : ¬ A 14 := fun h => by rcases A14 h with h | h | h; exacts [na15 h, na19 h, na20 h]
          have na13 : ¬ A 13 := fun h => by rcases A13 h with h | h | h; exacts [na14 h, na18 h, na19 h]
          have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
          by_cases a9 : A 9
          · have a10 : A 10 := by rcases A9 a9 with h | h | h; exacts [h, (na14 h).elim, (na15 h).elim]
            have nb9 : ¬ B 9 := fun h => hD 9 a9 h
            have nb10 : ¬ B 10 := fun h => hD 10 a10 h
            have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
            have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
            by_cases a2 : A 2
            · have nb2 : ¬ B 2 := fun h => hD 2 a2 h
              have b3 : B 3 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, h, (nb4 h).elim, (nb5 h).elim, (nb6 h).elim]
              have b8 : B 8 := by rcases B3 b3 with h | h | h; exacts [(nb4 h).elim, h, (nb9 h).elim]
              have na3 : ¬ A 3 := fun h => hD 3 h b3
              have na8 : ¬ A 8 := fun h => hD 8 h b8
              have a7 : A 7 := by rcases A2 a2 with h | h | h; exacts [(na3 h).elim, h, (na8 h).elim]
              rcases A7 a7 with h | h | h
              exacts [na8 h, na12 h, na13 h]
            · have na2 := a2
              have a7 : A 7 := by rcases A0 a0 with h | h; exacts [(na2 h).elim, h]
              have a8 : A 8 := by rcases A7 a7 with h | h | h; exacts [h, (na12 h).elim, (na13 h).elim]
              have nb7 : ¬ B 7 := fun h => hD 7 a7 h
              have nb8 : ¬ B 8 := fun h => hD 8 a8 h
              have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb8 h, nb9 h]
              have b2 : B 2 := by rcases B1 b1 with h | h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb5 h).elim, (nb6 h).elim]
              rcases B2 b2 with h | h | h
              exacts [nb3 h, nb7 h, nb8 h]
          · have na9 := a9
            have na8 : ¬ A 8 := fun h => by rcases A8 h with h | h | h; exacts [na9 h, na13 h, na14 h]
            have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
            have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
            have a3 : A 3 := by rcases A2 a2 with h | h | h; exacts [h, (na7 h).elim, (na8 h).elim]
            have a4 : A 4 := by rcases A3 a3 with h | h | h; exacts [h, (na8 h).elim, (na9 h).elim]
            have nb2 : ¬ B 2 := fun h => hD 2 a2 h
            have nb3 : ¬ B 3 := fun h => hD 3 a3 h
            have nb4 : ¬ B 4 := fun h => hD 4 a4 h
            have b5 : B 5 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, (nb4 h).elim, h, (nb6 h).elim]
            have b10 : B 10 := by rcases B5 b5 with h | h | h; exacts [(nb6 h).elim, h, (nb11 h).elim]
            have b15 : B 15 := by rcases B10 b10 with h | h | h; exacts [(nb11 h).elim, h, (nb16 h).elim]
            have b20 : B 20 := by rcases B15 b15 with h | h | h; exacts [(nb16 h).elim, h, (nb21 h).elim]
            have na5 : ¬ A 5 := fun h => hD 5 h b5
            have na10 : ¬ A 10 := fun h => hD 10 h b10
            rcases A4 a4 with h | h | h
            exacts [na5 h, na9 h, na10 h]
    · have na21 := a21
      have na20 : ¬ A 20 := fun h => by rcases A20 h with h | h; exacts [na1 h, na21 h]
      have na19 : ¬ A 19 := fun h => by rcases A19 h with h | h; exacts [na1 h, na20 h]
      have na18 : ¬ A 18 := fun h => by rcases A18 h with h | h; exacts [na1 h, na19 h]
      have na17 : ¬ A 17 := fun h => by rcases A17 h with h | h; exacts [na1 h, na18 h]
      by_cases a15 : A 15
      · have a16 : A 16 := by rcases A15 a15 with h | h | h; exacts [h, (na20 h).elim, (na21 h).elim]
        have nb15 : ¬ B 15 := fun h => hD 15 a15 h
        have nb16 : ¬ B 16 := fun h => hD 16 a16 h
        have nb11 : ¬ B 11 := fun h => by rcases B11 h with h | h; exacts [nb0 h, nb16 h]
        have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
        have nb10 : ¬ B 10 := fun h => by rcases B10 h with h | h | h; exacts [nb11 h, nb15 h, nb16 h]
        have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
        by_cases b14 : B 14
        · have na14 : ¬ A 14 := fun h => hD 14 h b14
          have na13 : ¬ A 13 := fun h => by rcases A13 h with h | h | h; exacts [na14 h, na18 h, na19 h]
          have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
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
            rcases A0 a0 with h | h
            exacts [na2 h, na7 h]
          · have na8 := a8
            have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
            have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
            have a3 : A 3 := by rcases A2 a2 with h | h | h; exacts [h, (na7 h).elim, (na8 h).elim]
            have nb2 : ¬ B 2 := fun h => hD 2 a2 h
            have nb3 : ¬ B 3 := fun h => hD 3 a3 h
            have b4 : B 4 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, h, (nb5 h).elim, (nb6 h).elim]
            have b9 : B 9 := by rcases B4 b4 with h | h | h; exacts [(nb5 h).elim, h, (nb10 h).elim]
            have na4 : ¬ A 4 := fun h => hD 4 h b4
            have na9 : ¬ A 9 := fun h => hD 9 h b9
            rcases A3 a3 with h | h | h
            exacts [na4 h, na8 h, na9 h]
        · have nb14 := b14
          have nb9 : ¬ B 9 := fun h => by rcases B9 h with h | h | h; exacts [nb10 h, nb14 h, nb15 h]
          have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
          by_cases b3 : B 3
          · have b8 : B 8 := by rcases B3 b3 with h | h | h; exacts [(nb4 h).elim, h, (nb9 h).elim]
            have b13 : B 13 := by rcases B8 b8 with h | h | h; exacts [(nb9 h).elim, h, (nb14 h).elim]
            have na3 : ¬ A 3 := fun h => hD 3 h b3
            have na8 : ¬ A 8 := fun h => hD 8 h b8
            have na13 : ¬ A 13 := fun h => hD 13 h b13
            have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
            have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
            have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
            rcases A2 a2 with h | h | h
            exacts [na3 h, na7 h, na8 h]
          · have nb3 := b3
            have b2 : B 2 := by rcases B1 b1 with h | h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb5 h).elim, (nb6 h).elim]
            have na2 : ¬ A 2 := fun h => hD 2 h b2
            have a7 : A 7 := by rcases A0 a0 with h | h; exacts [(na2 h).elim, h]
            have nb7 : ¬ B 7 := fun h => hD 7 a7 h
            have b8 : B 8 := by rcases B2 b2 with h | h | h; exacts [(nb3 h).elim, (nb7 h).elim, h]
            have b13 : B 13 := by rcases B8 b8 with h | h | h; exacts [(nb9 h).elim, h, (nb14 h).elim]
            have na8 : ¬ A 8 := fun h => hD 8 h b8
            have na13 : ¬ A 13 := fun h => hD 13 h b13
            have a12 : A 12 := by rcases A7 a7 with h | h | h; exacts [(na8 h).elim, h, (na13 h).elim]
            rcases A12 a12 with h | h | h
            exacts [na13 h, na17 h, na18 h]
      · have na15 := a15
        have na14 : ¬ A 14 := fun h => by rcases A14 h with h | h | h; exacts [na15 h, na19 h, na20 h]
        have na13 : ¬ A 13 := fun h => by rcases A13 h with h | h | h; exacts [na14 h, na18 h, na19 h]
        have na12 : ¬ A 12 := fun h => by rcases A12 h with h | h | h; exacts [na13 h, na17 h, na18 h]
        by_cases a8 : A 8
        · have a9 : A 9 := by rcases A8 a8 with h | h | h; exacts [h, (na13 h).elim, (na14 h).elim]
          have a10 : A 10 := by rcases A9 a9 with h | h | h; exacts [h, (na14 h).elim, (na15 h).elim]
          have nb8 : ¬ B 8 := fun h => hD 8 a8 h
          have nb9 : ¬ B 9 := fun h => hD 9 a9 h
          have nb10 : ¬ B 10 := fun h => hD 10 a10 h
          by_cases b11 : B 11
          · have b16 : B 16 := by rcases B11 b11 with h | h; exacts [(nb0 h).elim, h]
            have b21 : B 21 := by rcases B16 b16 with h | h; exacts [(nb0 h).elim, h]
            have na11 : ¬ A 11 := fun h => hD 11 h b11
            have na16 : ¬ A 16 := fun h => hD 16 h b16
            rcases A10 a10 with h | h | h
            exacts [na11 h, na15 h, na16 h]
          · have nb11 := b11
            have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
            have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
            have nb4 : ¬ B 4 := fun h => by rcases B4 h with h | h | h; exacts [nb5 h, nb9 h, nb10 h]
            have nb3 : ¬ B 3 := fun h => by rcases B3 h with h | h | h; exacts [nb4 h, nb8 h, nb9 h]
            have b2 : B 2 := by rcases B1 b1 with h | h | h | h | h; exacts [h, (nb3 h).elim, (nb4 h).elim, (nb5 h).elim, (nb6 h).elim]
            have b7 : B 7 := by rcases B2 b2 with h | h | h; exacts [(nb3 h).elim, h, (nb8 h).elim]
            have na2 : ¬ A 2 := fun h => hD 2 h b2
            have na7 : ¬ A 7 := fun h => hD 7 h b7
            rcases A0 a0 with h | h
            exacts [na2 h, na7 h]
        · have na8 := a8
          have na7 : ¬ A 7 := fun h => by rcases A7 h with h | h | h; exacts [na8 h, na12 h, na13 h]
          have a2 : A 2 := by rcases A0 a0 with h | h; exacts [h, (na7 h).elim]
          have a3 : A 3 := by rcases A2 a2 with h | h | h; exacts [h, (na7 h).elim, (na8 h).elim]
          have nb2 : ¬ B 2 := fun h => hD 2 a2 h
          have nb3 : ¬ B 3 := fun h => hD 3 a3 h
          by_cases a9 : A 9
          · have a10 : A 10 := by rcases A9 a9 with h | h | h; exacts [h, (na14 h).elim, (na15 h).elim]
            have nb9 : ¬ B 9 := fun h => hD 9 a9 h
            have nb10 : ¬ B 10 := fun h => hD 10 a10 h
            by_cases a16 : A 16
            · have nb16 : ¬ B 16 := fun h => hD 16 a16 h
              have nb11 : ¬ B 11 := fun h => by rcases B11 h with h | h; exacts [nb0 h, nb16 h]
              have nb6 : ¬ B 6 := fun h => by rcases B6 h with h | h; exacts [nb0 h, nb11 h]
              have nb5 : ¬ B 5 := fun h => by rcases B5 h with h | h | h; exacts [nb6 h, nb10 h, nb11 h]
              have b4 : B 4 := by rcases B1 b1 with h | h | h | h | h; exacts [(nb2 h).elim, (nb3 h).elim, h, (nb5 h).elim, (nb6 h).elim]
              rcases B4 b4 with h | h | h
              exacts [nb5 h, nb9 h, nb10 h]
            · have na16 := a16
              have a11 : A 11 := by rcases A10 a10 with h | h | h; exacts [h, (na15 h).elim, (na16 h).elim]
              have nb11 : ¬ B 11 := fun h => hD 11 a11 h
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
              have b21 : B 21 := by rcases B16 b16 with h | h; exacts [(nb0 h).elim, h]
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
