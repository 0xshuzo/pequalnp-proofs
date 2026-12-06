import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26873 : let N : List (List ℕ) := [[1, 2], [2, 5], [3, 4, 5], [1, 4, 5, 6, 7], [0, 1, 2, 5, 6, 7], [2, 4], [0, 1, 5, 7], [0, 1, 5]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  have key : ∀ A B : ℕ → Prop, A 0 → B 3 → (∀ v, A v → ∃ w ∈ N.getD v [], A w) →
      (∀ v, B v → ∃ w ∈ N.getD v [], B w) → (∀ v, A v → B v → False) → False := by
    intro A B a0 b3 hP hQ hD
    have A0 := hP 0; have A1 := hP 1; have A2 := hP 2; have A5 := hP 5
    have B1 := hQ 1; have B3 := hQ 3; have B4 := hQ 4; have B5 := hQ 5
    have B6 := hQ 6; have B7 := hQ 7
    simp only [N, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
      exists_eq_or_imp, or_false, exists_eq_left] at A0 A1 A2 A5 B1 B3 B4 B5 B6 B7
    have nb0 : ¬ B 0 := fun h => hD 0 a0 h
    by_cases a2 : A 2
    · have nb2 : ¬ B 2 := fun h => hD 2 a2 h
      have b54 : B 5 → B 4 := fun h => (B5 h).resolve_left nb2
      have b14 : B 1 → B 4 := fun h => b54 ((B1 h).resolve_left nb2)
      have b74 : B 7 → B 4 := fun h => by
        rcases B7 h with h | h | h
        exacts [(nb0 h).elim, b14 h, b54 h]
      have b64 : B 6 → B 4 := fun h => by
        rcases B6 h with h | h | h | h
        exacts [(nb0 h).elim, b14 h, b54 h, b74 h]
      have b4 : B 4 := by
        rcases B3 b3 with h | h | h | h | h
        exacts [b14 h, h, b54 h, b64 h, b74 h]
      have b15 : B 1 → B 5 := fun h => (B1 h).resolve_left nb2
      have b75 : B 7 → B 5 := fun h => by
        rcases B7 h with h | h | h
        exacts [(nb0 h).elim, b15 h, h]
      have b65 : B 6 → B 5 := fun h => by
        rcases B6 h with h | h | h | h
        exacts [(nb0 h).elim, b15 h, h, b75 h]
      have b5 : B 5 := by
        rcases B4 b4 with h | h | h | h | h | h
        exacts [(nb0 h).elim, b15 h, (nb2 h).elim, h, b65 h, b75 h]
      rcases A2 a2 with h | h | h
      exacts [hD 3 h b3, hD 4 h b4, hD 5 h b5]
    · have a1 : A 1 := (A0 a0).resolve_right a2
      have a5 : A 5 := (A1 a1).resolve_left a2
      have a4 : A 4 := (A5 a5).resolve_left a2
      have nb1 : ¬ B 1 := fun h => hD 1 a1 h
      have nb4 : ¬ B 4 := fun h => hD 4 a4 h
      have nb5 : ¬ B 5 := fun h => hD 5 a5 h
      have nb7 : ¬ B 7 := fun h => by
        rcases B7 h with h | h | h
        exacts [nb0 h, nb1 h, nb5 h]
      have nb6 : ¬ B 6 := fun h => by
        rcases B6 h with h | h | h | h
        exacts [nb0 h, nb1 h, nb5 h, nb7 h]
      rcases B3 b3 with h | h | h | h | h
      exacts [nb1 h, nb4 h, nb5 h, nb6 h, nb7 h]
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  refine key (fun v => ∃ i, p i = v) (fun v => ∃ j, q j = v) ⟨0, hp0⟩ ⟨0, hq0⟩ ?_ ?_ ?_
  · rintro v ⟨i, rfl⟩
    exact ⟨p (i + 1), (hstep i).1, i + 1, rfl⟩
  · rintro v ⟨j, rfl⟩
    exact ⟨q (j + 1), (hstep j).2, j + 1, rfl⟩
  · rintro v ⟨i, rfl⟩ ⟨j, hj⟩
    exact hdis i j hj.symm
