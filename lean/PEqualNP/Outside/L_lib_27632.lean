import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27632 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 29), (0, 44), (0, 46), (0, 51), (0, 52), (1, 2), (1, 22), (1, 31), (1, 33), (1, 45), (2, 18), (2, 20), (3, 10), (3, 17), (3, 29), (3, 34), (3, 41), (3, 47), (3, 51), (4, 9), (4, 14), (4, 24), (4, 36), (4, 39), (5, 26), (5, 33), (5, 45), (5, 49), (6, 13), (6, 27), (6, 28), (6, 46), (7, 8), (7, 19), (7, 21), (7, 50), (8, 10), (8, 42), (8, 47), (9, 25), (9, 43), (9, 50), (10, 11), (11, 13), (11, 17), (11, 42), (12, 23), (12, 34), (12, 35), (12, 41), (13, 15), (13, 43), (14, 28), (14, 44), (14, 46), (15, 17), (15, 46), (15, 51), (16, 20), (16, 26), (16, 49), (18, 30), (18, 33), (18, 40), (19, 23), (19, 39), (19, 48), (20, 31), (20, 38), (20, 40), (21, 23), (21, 34), (21, 47), (22, 31), (22, 41), (23, 32), (24, 45), (25, 27), (25, 32), (25, 36), (26, 38), (26, 44), (27, 43), (27, 48), (28, 39), (28, 48), (29, 37), (30, 36), (30, 45), (30, 49), (31, 52), (32, 35), (32, 48), (33, 36), (35, 36), (35, 37), (36, 52), (37, 41), (37, 44), (38, 52), (39, 50), (40, 49), (42, 43), (42, 50), (45, 52)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have fo01 : ∀ x : Fin 3, x ≠ 0 → x ≠ 1 → x = 2 := by decide
  have fo10 : ∀ x : Fin 3, x ≠ 1 → x ≠ 0 → x = 2 := by decide
  have fo02 : ∀ x : Fin 3, x ≠ 0 → x ≠ 2 → x = 1 := by decide
  have fo20 : ∀ x : Fin 3, x ≠ 2 → x ≠ 0 → x = 1 := by decide
  have fo12 : ∀ x : Fin 3, x ≠ 1 → x ≠ 2 → x = 0 := by decide
  have fo21 : ∀ x : Fin 3, x ≠ 2 → x ≠ 1 → x = 0 := by decide
  have em : ∀ x : Fin 3, x ≠ 0 → x ≠ 1 → x ≠ 2 → False := by decide
  have nq : ∀ {x y c : Fin 3}, x ≠ y → y = c → x ≠ c := fun h hy => hy ▸ h
  obtain ⟨bb, hL4, hA⟩ : ∃ bb : Fin 3 → Fin 3 → ℤ, (∀ u v v2 w : Fin 3, u ≠ v → v ≠ w → u ≠ v2 → v2 ≠ w → bb u v + bb v w = bb u v2 + bb v2 w) ∧ (∀ x y : Fin 3, x ≠ y → bb x y + bb y x = 1) := ⟨fun x y => if y = x + 1 then 1 else 0, by decide, by decide⟩
  have e0 : col 0 ≠ col 29 := h (0, 29) (.head _)
  have e1 : col 0 ≠ col 44 := h (0, 44) (.tail _ (.head _))
  have e2 : col 0 ≠ col 46 := h (0, 46) (.tail _ (.tail _ (.head _)))
  have e3 : col 0 ≠ col 51 := h (0, 51) (.tail _ (.tail _ (.tail _ (.head _))))
  have e4 : col 0 ≠ col 52 := h (0, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have e5 : col 1 ≠ col 2 := h (1, 2) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have e6 : col 1 ≠ col 22 := h (1, 22) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have e7 : col 1 ≠ col 31 := h (1, 31) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have e8 : col 1 ≠ col 33 := h (1, 33) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  have e9 : col 1 ≠ col 45 := h (1, 45) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  have e10 : col 2 ≠ col 18 := h (2, 18) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  have e11 : col 2 ≠ col 20 := h (2, 20) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  have e12 : col 3 ≠ col 10 := h (3, 10) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
  have e13 : col 3 ≠ col 17 := h (3, 17) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
  have e14 : col 3 ≠ col 29 := h (3, 29) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
  have e15 : col 3 ≠ col 34 := h (3, 34) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
  have e16 : col 3 ≠ col 41 := h (3, 41) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
  have e17 : col 3 ≠ col 47 := h (3, 47) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
  have e18 : col 3 ≠ col 51 := h (3, 51) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
  have e19 : col 4 ≠ col 9 := h (4, 9) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
  have e20 : col 4 ≠ col 14 := h (4, 14) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
  have e21 : col 4 ≠ col 24 := h (4, 24) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
  have e22 : col 4 ≠ col 36 := h (4, 36) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
  have e23 : col 4 ≠ col 39 := h (4, 39) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))
  have e24 : col 5 ≠ col 26 := h (5, 26) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
  have e25 : col 5 ≠ col 33 := h (5, 33) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))
  have e26 : col 5 ≠ col 45 := h (5, 45) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
  have e27 : col 5 ≠ col 49 := h (5, 49) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
  have e28 : col 6 ≠ col 13 := h (6, 13) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))
  have e29 : col 6 ≠ col 27 := h (6, 27) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))
  have e30 : col 6 ≠ col 28 := h (6, 28) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))
  have e31 : col 6 ≠ col 46 := h (6, 46) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))
  have e32 : col 7 ≠ col 8 := h (7, 8) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))
  have e33 : col 7 ≠ col 19 := h (7, 19) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))
  have e34 : col 7 ≠ col 21 := h (7, 21) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))
  have e35 : col 7 ≠ col 50 := h (7, 50) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))
  have e36 : col 8 ≠ col 10 := h (8, 10) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))
  have e37 : col 8 ≠ col 42 := h (8, 42) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))
  have e38 : col 8 ≠ col 47 := h (8, 47) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))
  have e39 : col 9 ≠ col 25 := h (9, 25) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))
  have e40 : col 9 ≠ col 43 := h (9, 43) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))
  have e41 : col 9 ≠ col 50 := h (9, 50) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))
  have e42 : col 10 ≠ col 11 := h (10, 11) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))
  have e43 : col 11 ≠ col 13 := h (11, 13) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))
  have e44 : col 11 ≠ col 17 := h (11, 17) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))
  have e45 : col 11 ≠ col 42 := h (11, 42) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))
  have e46 : col 12 ≠ col 23 := h (12, 23) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))
  have e47 : col 12 ≠ col 34 := h (12, 34) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))
  have e48 : col 12 ≠ col 35 := h (12, 35) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))
  have e49 : col 12 ≠ col 41 := h (12, 41) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))
  have e50 : col 13 ≠ col 15 := h (13, 15) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))
  have e51 : col 13 ≠ col 43 := h (13, 43) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e52 : col 14 ≠ col 28 := h (14, 28) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e53 : col 14 ≠ col 44 := h (14, 44) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e54 : col 14 ≠ col 46 := h (14, 46) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e55 : col 15 ≠ col 17 := h (15, 17) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e56 : col 15 ≠ col 46 := h (15, 46) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e57 : col 15 ≠ col 51 := h (15, 51) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e58 : col 16 ≠ col 20 := h (16, 20) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e59 : col 16 ≠ col 26 := h (16, 26) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e60 : col 16 ≠ col 49 := h (16, 49) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e61 : col 18 ≠ col 30 := h (18, 30) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e62 : col 18 ≠ col 33 := h (18, 33) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e63 : col 18 ≠ col 40 := h (18, 40) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e64 : col 19 ≠ col 23 := h (19, 23) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e65 : col 19 ≠ col 39 := h (19, 39) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e66 : col 19 ≠ col 48 := h (19, 48) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e67 : col 20 ≠ col 31 := h (20, 31) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e68 : col 20 ≠ col 38 := h (20, 38) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e69 : col 20 ≠ col 40 := h (20, 40) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e70 : col 21 ≠ col 23 := h (21, 23) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e71 : col 21 ≠ col 34 := h (21, 34) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e72 : col 21 ≠ col 47 := h (21, 47) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e73 : col 22 ≠ col 31 := h (22, 31) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e74 : col 22 ≠ col 41 := h (22, 41) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e75 : col 23 ≠ col 32 := h (23, 32) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e76 : col 24 ≠ col 45 := h (24, 45) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e77 : col 25 ≠ col 27 := h (25, 27) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e78 : col 25 ≠ col 32 := h (25, 32) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e79 : col 25 ≠ col 36 := h (25, 36) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e80 : col 26 ≠ col 38 := h (26, 38) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e81 : col 26 ≠ col 44 := h (26, 44) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e82 : col 27 ≠ col 43 := h (27, 43) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e83 : col 27 ≠ col 48 := h (27, 48) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e84 : col 28 ≠ col 39 := h (28, 39) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e85 : col 28 ≠ col 48 := h (28, 48) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e86 : col 29 ≠ col 37 := h (29, 37) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e87 : col 30 ≠ col 36 := h (30, 36) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e88 : col 30 ≠ col 45 := h (30, 45) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e89 : col 30 ≠ col 49 := h (30, 49) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e90 : col 31 ≠ col 52 := h (31, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e91 : col 32 ≠ col 35 := h (32, 35) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e92 : col 32 ≠ col 48 := h (32, 48) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e93 : col 33 ≠ col 36 := h (33, 36) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e94 : col 35 ≠ col 36 := h (35, 36) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e95 : col 35 ≠ col 37 := h (35, 37) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e96 : col 36 ≠ col 52 := h (36, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e97 : col 37 ≠ col 41 := h (37, 41) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e98 : col 37 ≠ col 44 := h (37, 44) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e99 : col 38 ≠ col 52 := h (38, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e100 : col 39 ≠ col 50 := h (39, 50) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e101 : col 40 ≠ col 49 := h (40, 49) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e102 : col 42 ≠ col 43 := h (42, 43) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e103 : col 42 ≠ col 50 := h (42, 50) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e104 : col 45 ≠ col 52 := h (45, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have s1 : col 36 = col 44 := by
    refine Decidable.byContradiction fun v1 => ?_
    have q1 := hL4 (col 9) (col 4) (col 50) (col 39) (Ne.symm e19) e23 e41 (Ne.symm e100)
    have q2 := hL4 (col 39) (col 28) (col 19) (col 48) (Ne.symm e84) e85 (Ne.symm e65) e66
    have q3 := hL4 (col 48) (col 27) (col 32) (col 25) (Ne.symm e83) (Ne.symm e77) (Ne.symm e92) (Ne.symm e78)
    have q4 := hL4 (col 25) (col 9) (col 36) (col 4) (Ne.symm e39) (Ne.symm e19) e79 (Ne.symm e22)
    have q5 := hL4 (col 4) (col 39) (col 14) (col 28) e23 (Ne.symm e84) e20 e52
    have q6 := hL4 (col 28) (col 48) (col 6) (col 27) e85 (Ne.symm e83) (Ne.symm e30) e29
    have q7 := hL4 (col 27) (col 25) (col 43) (col 9) (Ne.symm e77) (Ne.symm e39) e82 (Ne.symm e40)
    have q8 := hL4 (col 50) (col 39) (col 7) (col 19) (Ne.symm e100) (Ne.symm e65) (Ne.symm e35) e33
    have q9 := hL4 (col 19) (col 48) (col 23) (col 32) e66 (Ne.symm e92) e64 e75
    have q10 := hL4 (col 32) (col 25) (col 35) (col 36) (Ne.symm e78) e79 e91 e94
    have q11 := hL4 (col 36) (col 4) (col 44) (col 14) (Ne.symm e22) e20 v1 (Ne.symm e53)
    have q12 := hL4 (col 14) (col 28) (col 46) (col 6) e52 (Ne.symm e30) e54 (Ne.symm e31)
    have q13 := hL4 (col 6) (col 27) (col 13) (col 43) e29 e82 e28 e51
    have q14 := hL4 (col 43) (col 9) (col 42) (col 50) (Ne.symm e40) e41 (Ne.symm e102) e103
    have q15 := hL4 (col 42) (col 50) (col 8) (col 7) e103 (Ne.symm e35) (Ne.symm e37) (Ne.symm e32)
    have q16 := hL4 (col 7) (col 19) (col 21) (col 23) e33 e64 e34 e70
    have q17 := hL4 (col 23) (col 32) (col 12) (col 35) e75 e91 (Ne.symm e46) e48
    have q18 := hL4 (col 35) (col 36) (col 37) (col 44) e94 v1 e95 e98
    have q19 := hL4 (col 44) (col 14) (col 0) (col 46) (Ne.symm e53) e54 (Ne.symm e1) e2
    have q20 := hL4 (col 46) (col 6) (col 15) (col 13) (Ne.symm e31) e28 (Ne.symm e56) (Ne.symm e50)
    have q21 := hL4 (col 13) (col 43) (col 11) (col 42) e51 (Ne.symm e102) (Ne.symm e43) e45
    have q22 := hL4 (col 8) (col 7) (col 47) (col 21) (Ne.symm e32) e34 e38 (Ne.symm e72)
    have q23 := hL4 (col 21) (col 23) (col 34) (col 12) e70 (Ne.symm e46) e71 (Ne.symm e47)
    have q24 := hL4 (col 12) (col 35) (col 41) (col 37) e48 e95 e49 (Ne.symm e97)
    have q25 := hL4 (col 37) (col 44) (col 29) (col 0) e98 (Ne.symm e1) (Ne.symm e86) (Ne.symm e0)
    have q26 := hL4 (col 0) (col 46) (col 51) (col 15) e2 (Ne.symm e56) e3 (Ne.symm e57)
    have q27 := hL4 (col 15) (col 13) (col 17) (col 11) (Ne.symm e50) (Ne.symm e43) e55 (Ne.symm e44)
    have q28 := hL4 (col 11) (col 42) (col 10) (col 8) e45 (Ne.symm e37) (Ne.symm e42) (Ne.symm e36)
    have q29 := hL4 (col 10) (col 8) (col 3) (col 47) (Ne.symm e36) e38 (Ne.symm e12) e17
    have q30 := hL4 (col 47) (col 21) (col 3) (col 34) (Ne.symm e72) e71 (Ne.symm e17) e15
    have q31 := hL4 (col 34) (col 12) (col 3) (col 41) (Ne.symm e47) e49 (Ne.symm e15) e16
    have q32 := hL4 (col 41) (col 37) (col 3) (col 29) (Ne.symm e97) (Ne.symm e86) (Ne.symm e16) e14
    have q33 := hL4 (col 29) (col 0) (col 3) (col 51) (Ne.symm e0) e3 (Ne.symm e14) e18
    have q34 := hL4 (col 51) (col 15) (col 3) (col 17) (Ne.symm e57) e55 (Ne.symm e18) e13
    have q35 := hL4 (col 17) (col 11) (col 3) (col 10) (Ne.symm e44) (Ne.symm e42) (Ne.symm e13) e12
    have q36 := hA (col 10) (col 3) (Ne.symm e12)
    have q37 := hA (col 17) (col 3) (Ne.symm e13)
    have q38 := hA (col 29) (col 3) (Ne.symm e14)
    have q39 := hA (col 34) (col 3) (Ne.symm e15)
    have q40 := hA (col 41) (col 3) (Ne.symm e16)
    have q41 := hA (col 47) (col 3) (Ne.symm e17)
    have q42 := hA (col 51) (col 3) (Ne.symm e18)
    omega
  have s2 : col 36 = col 26 := by
    refine Decidable.byContradiction fun v2 => ?_
    rcases f3 (col 20) with a20 | a20 | a20
    · rcases f3 (col 2) with a2 | a2 | a2
      · exact (nq e11 a20) a2
      · rcases f3 (col 1) with a1 | a1 | a1
        · rcases f3 (col 18) with a18 | a18 | a18
          · rcases f3 (col 30) with a30 | a30 | a30
            · exact (nq (Ne.symm e61) a18) a30
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              rcases f3 (col 5) with a5 | a5 | a5
              · have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
                have a16 : col 16 = 1 := fo02 _ (nq e58 a20) (nq e60 a49)
                have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
                have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e87) a30) (nq v2 a26)
                have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e63) a18) (nq e101 a49)
                exact em _ (nq (Ne.symm e96) a36) (nq (Ne.symm e99) a38) (nq (Ne.symm e104) a45)
              · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
                have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
                have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e24) a5)
                have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a1) (nq e90 a52)
                exact em _ (nq (Ne.symm e68) a20) (nq e99 a52) (nq (Ne.symm e80) a26)
              · exact (nq e26 a45) a5
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              rcases f3 (col 5) with a5 | a5 | a5
              · have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
                have a16 : col 16 = 2 := fo01 _ (nq e58 a20) (nq e60 a49)
                have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
                have a36 : col 36 = 0 := fo12 _ (nq v2 a26) (nq (Ne.symm e87) a30)
                have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e63) a18) (nq e101 a49)
                exact em _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45) (nq (Ne.symm e99) a38)
              · exact (nq e26 a45) a5
              · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
                have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
                have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
                have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e24) a5)
                have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a1) (nq e90 a52)
                exact em _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26) (nq e99 a52)
          · exact (nq (Ne.symm e10) a2) a18
          · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e62) a18)
            have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e69) a20) (nq (Ne.symm e63) a18)
            rcases f3 (col 5) with a5 | a5 | a5
            · have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e101) a40)
              have a16 : col 16 = 1 := fo02 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
              have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e93) a33) (nq v2 a26)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
              have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e99) a38)
              have a30 : col 30 = 1 := fo02 _ (nq e87 a36) (nq e89 a49)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a1) (nq e90 a52)
              exact em _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30) (nq e104 a52)
            · exact (nq e25 a33) a5
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e26) a5)
              have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e27) a5)
              exact em _ (nq e89 a49) (nq e88 a45) (nq (Ne.symm e61) a18)
        · exact (nq e5 a2) a1
        · have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e7) a1)
          rcases f3 (col 18) with a18 | a18 | a18
          · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e62) a18) (nq (Ne.symm e8) a1)
            rcases f3 (col 5) with a5 | a5 | a5
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e26) a5) (nq (Ne.symm e9) a1)
              have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e61) a18) (nq e88 a45)
              have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
              have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
              have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
              have a16 : col 16 = 2 := fo01 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e59) a16)
              exact em _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26) (nq e99 a52)
            · exact (nq e25 a33) a5
            · rcases f3 (col 26) with a26 | a26 | a26
              · have a36 : col 36 = 2 := fo01 _ (nq v2 a26) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e96) a36)
                have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e61) a18) (nq e87 a36)
                exact em _ (nq e104 a52) (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              · have a16 : col 16 = 2 := fo01 _ (nq e58 a20) (nq e59 a26)
                have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e99) a38)
                have a36 : col 36 = 2 := fo01 _ (nq e96 a52) (nq (Ne.symm e93) a33)
                have a45 : col 45 = 1 := fo02 _ (nq e104 a52) (nq (Ne.symm e9) a1)
                exact em _ (nq (Ne.symm e61) a18) (nq e88 a45) (nq e87 a36)
              · exact (nq (Ne.symm e24) a5) a26
          · exact (nq (Ne.symm e10) a2) a18
          · have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e69) a20) (nq (Ne.symm e63) a18)
            rcases f3 (col 30) with a30 | a30 | a30
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e101) a40)
              have a5 : col 5 = 0 := fo12 _ (nq e26 a45) (nq e27 a49)
              have a16 : col 16 = 1 := fo02 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
              have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
              exact em _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33) (nq v2 a26)
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e90) a31)
              have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e87) a30) (nq e96 a52)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq e99 a52)
              have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm v2) a36) (nq e80 a38)
              have a33 : col 33 = 1 := fo02 _ (nq e93 a36) (nq (Ne.symm e8) a1)
              exact em _ (nq e26 a45) (nq e25 a33) (nq e24 a26)
            · exact (nq (Ne.symm e61) a18) a30
      · rcases f3 (col 1) with a1 | a1 | a1
        · rcases f3 (col 18) with a18 | a18 | a18
          · rcases f3 (col 30) with a30 | a30 | a30
            · exact (nq (Ne.symm e61) a18) a30
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              rcases f3 (col 5) with a5 | a5 | a5
              · have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
                have a16 : col 16 = 1 := fo02 _ (nq e58 a20) (nq e60 a49)
                have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
                have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e87) a30) (nq v2 a26)
                have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e63) a18) (nq e101 a49)
                exact em _ (nq (Ne.symm e96) a36) (nq (Ne.symm e99) a38) (nq (Ne.symm e104) a45)
              · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
                have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
                have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e24) a5)
                have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a1) (nq e90 a52)
                exact em _ (nq (Ne.symm e68) a20) (nq e99 a52) (nq (Ne.symm e80) a26)
              · exact (nq e26 a45) a5
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              rcases f3 (col 5) with a5 | a5 | a5
              · have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
                have a16 : col 16 = 2 := fo01 _ (nq e58 a20) (nq e60 a49)
                have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
                have a36 : col 36 = 0 := fo12 _ (nq v2 a26) (nq (Ne.symm e87) a30)
                have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e63) a18) (nq e101 a49)
                exact em _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45) (nq (Ne.symm e99) a38)
              · exact (nq e26 a45) a5
              · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
                have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
                have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
                have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e24) a5)
                have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a1) (nq e90 a52)
                exact em _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26) (nq e99 a52)
          · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e62) a18)
            have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e69) a20) (nq (Ne.symm e63) a18)
            rcases f3 (col 5) with a5 | a5 | a5
            · have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e101) a40)
              have a16 : col 16 = 2 := fo01 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
              have a36 : col 36 = 0 := fo12 _ (nq v2 a26) (nq (Ne.symm e93) a33)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
              have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e99) a38)
              have a30 : col 30 = 2 := fo01 _ (nq e87 a36) (nq e89 a49)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a1) (nq e90 a52)
              exact em _ (nq (Ne.symm e9) a1) (nq e104 a52) (nq (Ne.symm e88) a30)
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e26) a5)
              have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e101) a40)
              exact em _ (nq e89 a49) (nq (Ne.symm e61) a18) (nq e88 a45)
            · exact (nq e25 a33) a5
          · exact (nq (Ne.symm e10) a2) a18
        · have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e7) a1)
          rcases f3 (col 18) with a18 | a18 | a18
          · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e62) a18) (nq (Ne.symm e8) a1)
            rcases f3 (col 5) with a5 | a5 | a5
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e26) a5) (nq (Ne.symm e9) a1)
              have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e61) a18) (nq e88 a45)
              have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
              have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
              have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
              have a16 : col 16 = 1 := fo02 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e59) a16)
              exact em _ (nq (Ne.symm e68) a20) (nq e99 a52) (nq (Ne.symm e80) a26)
            · rcases f3 (col 26) with a26 | a26 | a26
              · have a36 : col 36 = 1 := fo02 _ (nq v2 a26) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e90) a31)
                have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e61) a18) (nq e87 a36)
                exact em _ (nq e104 a52) (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              · exact (nq (Ne.symm e24) a5) a26
              · have a16 : col 16 = 1 := fo02 _ (nq e58 a20) (nq e59 a26)
                have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e99) a38) (nq (Ne.symm e90) a31)
                have a36 : col 36 = 1 := fo02 _ (nq e96 a52) (nq (Ne.symm e93) a33)
                have a45 : col 45 = 2 := fo01 _ (nq e104 a52) (nq (Ne.symm e9) a1)
                exact em _ (nq (Ne.symm e61) a18) (nq e87 a36) (nq e88 a45)
            · exact (nq e25 a33) a5
          · have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e69) a20) (nq (Ne.symm e63) a18)
            rcases f3 (col 30) with a30 | a30 | a30
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e101) a40)
              have a5 : col 5 = 0 := fo12 _ (nq e27 a49) (nq e26 a45)
              have a16 : col 16 = 2 := fo01 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
              have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
              exact em _ (nq (Ne.symm e87) a30) (nq v2 a26) (nq (Ne.symm e93) a33)
            · exact (nq (Ne.symm e61) a18) a30
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e90) a31)
              have a36 : col 36 = 0 := fo12 _ (nq e96 a52) (nq (Ne.symm e87) a30)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq e99 a52)
              have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm v2) a36) (nq e80 a38)
              have a33 : col 33 = 2 := fo01 _ (nq e93 a36) (nq (Ne.symm e8) a1)
              exact em _ (nq e26 a45) (nq e24 a26) (nq e25 a33)
          · exact (nq (Ne.symm e10) a2) a18
        · exact (nq e5 a2) a1
    · rcases f3 (col 2) with a2 | a2 | a2
      · rcases f3 (col 1) with a1 | a1 | a1
        · exact (nq e5 a2) a1
        · rcases f3 (col 18) with a18 | a18 | a18
          · exact (nq (Ne.symm e10) a2) a18
          · rcases f3 (col 30) with a30 | a30 | a30
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              rcases f3 (col 5) with a5 | a5 | a5
              · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
                have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
                have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e24) a5) (nq (Ne.symm v2) a36)
                have a31 : col 31 = 2 := fo01 _ (nq e90 a52) (nq (Ne.symm e7) a1)
                exact em _ (nq e99 a52) (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
              · have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
                have a16 : col 16 = 0 := fo12 _ (nq e58 a20) (nq e60 a49)
                have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
                have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e87) a30) (nq v2 a26)
                have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e63) a18) (nq e101 a49)
                exact em _ (nq (Ne.symm e99) a38) (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
              · exact (nq e26 a45) a5
            · exact (nq (Ne.symm e61) a18) a30
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              rcases f3 (col 5) with a5 | a5 | a5
              · exact (nq e26 a45) a5
              · have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
                have a16 : col 16 = 2 := fo01 _ (nq e60 a49) (nq e58 a20)
                have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
                have a36 : col 36 = 1 := fo02 _ (nq v2 a26) (nq (Ne.symm e87) a30)
                have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a40 : col 40 = 2 := fo01 _ (nq e101 a49) (nq (Ne.symm e63) a18)
                exact em _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36) (nq (Ne.symm e99) a38)
              · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
                have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
                have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
                have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e24) a5)
                have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a1) (nq e90 a52)
                exact em _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20) (nq e99 a52)
          · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e62) a18)
            have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e69) a20) (nq (Ne.symm e63) a18)
            rcases f3 (col 5) with a5 | a5 | a5
            · exact (nq e25 a33) a5
            · have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e27) a5)
              have a16 : col 16 = 0 := fo12 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
              have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e93) a33) (nq v2 a26)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
              have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e99) a38) (nq (Ne.symm e96) a36)
              have a30 : col 30 = 0 := fo12 _ (nq e87 a36) (nq e89 a49)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a1) (nq e90 a52)
              exact em _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1) (nq e104 a52)
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e26) a5)
              have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e27) a5)
              exact em _ (nq e88 a45) (nq e89 a49) (nq (Ne.symm e61) a18)
        · have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e7) a1)
          rcases f3 (col 18) with a18 | a18 | a18
          · exact (nq (Ne.symm e10) a2) a18
          · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e62) a18) (nq (Ne.symm e8) a1)
            rcases f3 (col 5) with a5 | a5 | a5
            · exact (nq e25 a33) a5
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e26) a5) (nq (Ne.symm e9) a1)
              have a30 : col 30 = 2 := fo01 _ (nq e88 a45) (nq (Ne.symm e61) a18)
              have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
              have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
              have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
              have a16 : col 16 = 2 := fo01 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e59) a16)
              exact em _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20) (nq e99 a52)
            · rcases f3 (col 26) with a26 | a26 | a26
              · have a16 : col 16 = 2 := fo01 _ (nq e59 a26) (nq e58 a20)
                have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e99) a38)
                have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e93) a33) (nq e96 a52)
                have a45 : col 45 = 0 := fo12 _ (nq e104 a52) (nq (Ne.symm e9) a1)
                exact em _ (nq e88 a45) (nq (Ne.symm e61) a18) (nq e87 a36)
              · have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e93) a33) (nq v2 a26)
                have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e96) a36)
                have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e61) a18) (nq e87 a36)
                exact em _ (nq (Ne.symm e88) a30) (nq e104 a52) (nq (Ne.symm e9) a1)
              · exact (nq (Ne.symm e24) a5) a26
          · have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e69) a20) (nq (Ne.symm e63) a18)
            rcases f3 (col 30) with a30 | a30 | a30
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e104) a45)
              have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e87) a30) (nq e96 a52)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq e99 a52)
              have a26 : col 26 = 2 := fo01 _ (nq e80 a38) (nq (Ne.symm v2) a36)
              have a33 : col 33 = 0 := fo12 _ (nq e93 a36) (nq (Ne.symm e8) a1)
              exact em _ (nq e25 a33) (nq e26 a45) (nq e24 a26)
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e89) a30)
              have a5 : col 5 = 1 := fo02 _ (nq e26 a45) (nq e27 a49)
              have a16 : col 16 = 0 := fo12 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
              have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
              exact em _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30) (nq v2 a26)
            · exact (nq (Ne.symm e61) a18) a30
      · exact (nq e11 a20) a2
      · rcases f3 (col 1) with a1 | a1 | a1
        · have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a1) (nq (Ne.symm e67) a20)
          rcases f3 (col 18) with a18 | a18 | a18
          · have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e63) a18) (nq (Ne.symm e69) a20)
            rcases f3 (col 30) with a30 | a30 | a30
            · exact (nq (Ne.symm e61) a18) a30
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e101) a40)
              have a5 : col 5 = 1 := fo02 _ (nq e27 a49) (nq e26 a45)
              have a16 : col 16 = 2 := fo01 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
              have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
              exact em _ (nq v2 a26) (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e90) a31)
              have a36 : col 36 = 1 := fo02 _ (nq e96 a52) (nq (Ne.symm e87) a30)
              have a38 : col 38 = 2 := fo01 _ (nq e99 a52) (nq (Ne.symm e68) a20)
              have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm v2) a36) (nq e80 a38)
              have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e8) a1) (nq e93 a36)
              exact em _ (nq e24 a26) (nq e26 a45) (nq e25 a33)
          · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e62) a18)
            rcases f3 (col 5) with a5 | a5 | a5
            · rcases f3 (col 26) with a26 | a26 | a26
              · exact (nq (Ne.symm e24) a5) a26
              · have a36 : col 36 = 0 := fo12 _ (nq v2 a26) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e90) a31)
                have a30 : col 30 = 2 := fo01 _ (nq e87 a36) (nq (Ne.symm e61) a18)
                exact em _ (nq (Ne.symm e9) a1) (nq e104 a52) (nq (Ne.symm e88) a30)
              · have a16 : col 16 = 0 := fo12 _ (nq e58 a20) (nq e59 a26)
                have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e99) a38) (nq (Ne.symm e90) a31)
                have a36 : col 36 = 0 := fo12 _ (nq e96 a52) (nq (Ne.symm e93) a33)
                have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e9) a1) (nq e104 a52)
                exact em _ (nq e87 a36) (nq (Ne.symm e61) a18) (nq e88 a45)
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e26) a5)
              have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e61) a18) (nq e88 a45)
              have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
              have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
              have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
              have a16 : col 16 = 0 := fo12 _ (nq e58 a20) (nq e60 a49)
              have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e59) a16) (nq (Ne.symm v2) a36)
              exact em _ (nq e99 a52) (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
            · exact (nq e25 a33) a5
          · exact (nq (Ne.symm e10) a2) a18
        · rcases f3 (col 18) with a18 | a18 | a18
          · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e62) a18) (nq (Ne.symm e8) a1)
            have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e63) a18) (nq (Ne.symm e69) a20)
            rcases f3 (col 5) with a5 | a5 | a5
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e26) a5) (nq (Ne.symm e9) a1)
              have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e101) a40)
              exact em _ (nq (Ne.symm e61) a18) (nq e89 a49) (nq e88 a45)
            · have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e101) a40)
              have a16 : col 16 = 2 := fo01 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
              have a36 : col 36 = 1 := fo02 _ (nq v2 a26) (nq (Ne.symm e93) a33)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
              have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e99) a38)
              have a30 : col 30 = 2 := fo01 _ (nq e89 a49) (nq e87 a36)
              have a31 : col 31 = 2 := fo01 _ (nq e90 a52) (nq (Ne.symm e7) a1)
              exact em _ (nq e104 a52) (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
            · exact (nq e25 a33) a5
          · rcases f3 (col 30) with a30 | a30 | a30
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              rcases f3 (col 5) with a5 | a5 | a5
              · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
                have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
                have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e24) a5) (nq (Ne.symm v2) a36)
                have a31 : col 31 = 2 := fo01 _ (nq e90 a52) (nq (Ne.symm e7) a1)
                exact em _ (nq e99 a52) (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
              · have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
                have a16 : col 16 = 0 := fo12 _ (nq e58 a20) (nq e60 a49)
                have a26 : col 26 = 2 := fo01 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
                have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e87) a30) (nq v2 a26)
                have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e80) a26)
                have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e63) a18) (nq e101 a49)
                exact em _ (nq (Ne.symm e99) a38) (nq (Ne.symm e96) a36) (nq (Ne.symm e104) a45)
              · exact (nq e26 a45) a5
            · exact (nq (Ne.symm e61) a18) a30
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              rcases f3 (col 5) with a5 | a5 | a5
              · exact (nq e26 a45) a5
              · have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e89) a30)
                have a16 : col 16 = 2 := fo01 _ (nq e60 a49) (nq e58 a20)
                have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e24) a5) (nq (Ne.symm e59) a16)
                have a36 : col 36 = 1 := fo02 _ (nq v2 a26) (nq (Ne.symm e87) a30)
                have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a40 : col 40 = 2 := fo01 _ (nq e101 a49) (nq (Ne.symm e63) a18)
                exact em _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36) (nq (Ne.symm e99) a38)
              · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
                have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
                have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
                have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm v2) a36) (nq (Ne.symm e24) a5)
                have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a1) (nq e90 a52)
                exact em _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20) (nq e99 a52)
          · exact (nq (Ne.symm e10) a2) a18
        · exact (nq e5 a2) a1
    · rcases f3 (col 2) with a2 | a2 | a2
      · rcases f3 (col 1) with a1 | a1 | a1
        · exact (nq e5 a2) a1
        · have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a1) (nq (Ne.symm e67) a20)
          rcases f3 (col 18) with a18 | a18 | a18
          · exact (nq (Ne.symm e10) a2) a18
          · have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e63) a18) (nq (Ne.symm e69) a20)
            rcases f3 (col 30) with a30 | a30 | a30
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e104) a45)
              have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e87) a30) (nq e96 a52)
              have a38 : col 38 = 0 := fo12 _ (nq e99 a52) (nq (Ne.symm e68) a20)
              have a26 : col 26 = 1 := fo02 _ (nq e80 a38) (nq (Ne.symm v2) a36)
              have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e8) a1) (nq e93 a36)
              exact em _ (nq e25 a33) (nq e24 a26) (nq e26 a45)
            · exact (nq (Ne.symm e61) a18) a30
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e89) a30)
              have a5 : col 5 = 2 := fo01 _ (nq e26 a45) (nq e27 a49)
              have a16 : col 16 = 0 := fo12 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
              have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
              exact em _ (nq (Ne.symm e93) a33) (nq v2 a26) (nq (Ne.symm e87) a30)
          · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e62) a18)
            rcases f3 (col 5) with a5 | a5 | a5
            · exact (nq e25 a33) a5
            · rcases f3 (col 26) with a26 | a26 | a26
              · have a16 : col 16 = 1 := fo02 _ (nq e59 a26) (nq e58 a20)
                have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e99) a38)
                have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e93) a33) (nq e96 a52)
                have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e9) a1) (nq e104 a52)
                exact em _ (nq e88 a45) (nq e87 a36) (nq (Ne.symm e61) a18)
              · exact (nq (Ne.symm e24) a5) a26
              · have a36 : col 36 = 1 := fo02 _ (nq (Ne.symm e93) a33) (nq v2 a26)
                have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e96) a36)
                have a30 : col 30 = 0 := fo12 _ (nq e87 a36) (nq (Ne.symm e61) a18)
                exact em _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1) (nq e104 a52)
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e26) a5)
              have a30 : col 30 = 1 := fo02 _ (nq e88 a45) (nq (Ne.symm e61) a18)
              have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
              have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
              have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
              have a16 : col 16 = 1 := fo02 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e59) a16) (nq (Ne.symm v2) a36)
              exact em _ (nq (Ne.symm e80) a26) (nq e99 a52) (nq (Ne.symm e68) a20)
        · rcases f3 (col 18) with a18 | a18 | a18
          · exact (nq (Ne.symm e10) a2) a18
          · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e62) a18) (nq (Ne.symm e8) a1)
            have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e63) a18) (nq (Ne.symm e69) a20)
            rcases f3 (col 5) with a5 | a5 | a5
            · exact (nq e25 a33) a5
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e26) a5) (nq (Ne.symm e9) a1)
              have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e27) a5)
              exact em _ (nq e88 a45) (nq (Ne.symm e61) a18) (nq e89 a49)
            · have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e27) a5)
              have a16 : col 16 = 0 := fo12 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
              have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e93) a33) (nq v2 a26)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
              have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e99) a38) (nq (Ne.symm e96) a36)
              have a30 : col 30 = 0 := fo12 _ (nq e89 a49) (nq e87 a36)
              have a31 : col 31 = 0 := fo12 _ (nq e90 a52) (nq (Ne.symm e7) a1)
              exact em _ (nq (Ne.symm e88) a30) (nq e104 a52) (nq (Ne.symm e9) a1)
          · rcases f3 (col 30) with a30 | a30 | a30
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              rcases f3 (col 5) with a5 | a5 | a5
              · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
                have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
                have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e24) a5) (nq (Ne.symm v2) a36)
                have a31 : col 31 = 1 := fo02 _ (nq e90 a52) (nq (Ne.symm e7) a1)
                exact em _ (nq e99 a52) (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
              · exact (nq e26 a45) a5
              · have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
                have a16 : col 16 = 0 := fo12 _ (nq e60 a49) (nq e58 a20)
                have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
                have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e87) a30) (nq v2 a26)
                have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a40 : col 40 = 0 := fo12 _ (nq e101 a49) (nq (Ne.symm e63) a18)
                exact em _ (nq (Ne.symm e99) a38) (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              rcases f3 (col 5) with a5 | a5 | a5
              · exact (nq e26 a45) a5
              · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
                have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
                have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
                have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e24) a5) (nq (Ne.symm v2) a36)
                have a31 : col 31 = 0 := fo12 _ (nq e90 a52) (nq (Ne.symm e7) a1)
                exact em _ (nq (Ne.symm e80) a26) (nq e99 a52) (nq (Ne.symm e68) a20)
              · have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
                have a16 : col 16 = 1 := fo02 _ (nq e60 a49) (nq e58 a20)
                have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
                have a36 : col 36 = 2 := fo01 _ (nq v2 a26) (nq (Ne.symm e87) a30)
                have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a40 : col 40 = 1 := fo02 _ (nq e101 a49) (nq (Ne.symm e63) a18)
                exact em _ (nq (Ne.symm e104) a45) (nq (Ne.symm e99) a38) (nq (Ne.symm e96) a36)
            · exact (nq (Ne.symm e61) a18) a30
      · rcases f3 (col 1) with a1 | a1 | a1
        · have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a1) (nq (Ne.symm e67) a20)
          rcases f3 (col 18) with a18 | a18 | a18
          · have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e63) a18) (nq (Ne.symm e69) a20)
            rcases f3 (col 30) with a30 | a30 | a30
            · exact (nq (Ne.symm e61) a18) a30
            · have a45 : col 45 = 2 := fo01 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e90) a31) (nq (Ne.symm e104) a45)
              have a36 : col 36 = 2 := fo01 _ (nq e96 a52) (nq (Ne.symm e87) a30)
              have a38 : col 38 = 1 := fo02 _ (nq e99 a52) (nq (Ne.symm e68) a20)
              have a26 : col 26 = 0 := fo12 _ (nq e80 a38) (nq (Ne.symm v2) a36)
              have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e8) a1) (nq e93 a36)
              exact em _ (nq e24 a26) (nq e25 a33) (nq e26 a45)
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30)
              have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e89) a30)
              have a5 : col 5 = 2 := fo01 _ (nq e27 a49) (nq e26 a45)
              have a16 : col 16 = 1 := fo02 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
              have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e25) a5)
              exact em _ (nq v2 a26) (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
          · exact (nq (Ne.symm e10) a2) a18
          · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e8) a1) (nq (Ne.symm e62) a18)
            rcases f3 (col 5) with a5 | a5 | a5
            · rcases f3 (col 26) with a26 | a26 | a26
              · exact (nq (Ne.symm e24) a5) a26
              · have a16 : col 16 = 0 := fo12 _ (nq e59 a26) (nq e58 a20)
                have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e99) a38) (nq (Ne.symm e90) a31)
                have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e93) a33) (nq e96 a52)
                have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e9) a1) (nq e104 a52)
                exact em _ (nq e87 a36) (nq e88 a45) (nq (Ne.symm e61) a18)
              · have a36 : col 36 = 0 := fo12 _ (nq (Ne.symm e93) a33) (nq v2 a26)
                have a52 : col 52 = 2 := fo01 _ (nq (Ne.symm e96) a36) (nq (Ne.symm e90) a31)
                have a30 : col 30 = 1 := fo02 _ (nq e87 a36) (nq (Ne.symm e61) a18)
                exact em _ (nq (Ne.symm e9) a1) (nq (Ne.symm e88) a30) (nq e104 a52)
            · exact (nq e25 a33) a5
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e9) a1) (nq (Ne.symm e26) a5)
              have a30 : col 30 = 0 := fo12 _ (nq e88 a45) (nq (Ne.symm e61) a18)
              have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
              have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
              have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
              have a16 : col 16 = 0 := fo12 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e59) a16) (nq (Ne.symm v2) a36)
              exact em _ (nq e99 a52) (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
        · exact (nq e5 a2) a1
        · rcases f3 (col 18) with a18 | a18 | a18
          · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e62) a18) (nq (Ne.symm e8) a1)
            have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e63) a18) (nq (Ne.symm e69) a20)
            rcases f3 (col 5) with a5 | a5 | a5
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e26) a5) (nq (Ne.symm e9) a1)
              have a49 : col 49 = 2 := fo01 _ (nq (Ne.symm e27) a5) (nq (Ne.symm e101) a40)
              exact em _ (nq (Ne.symm e61) a18) (nq e88 a45) (nq e89 a49)
            · exact (nq e25 a33) a5
            · have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e101) a40) (nq (Ne.symm e27) a5)
              have a16 : col 16 = 1 := fo02 _ (nq e60 a49) (nq e58 a20)
              have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
              have a36 : col 36 = 2 := fo01 _ (nq v2 a26) (nq (Ne.symm e93) a33)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
              have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e99) a38) (nq (Ne.symm e96) a36)
              have a30 : col 30 = 1 := fo02 _ (nq e89 a49) (nq e87 a36)
              have a31 : col 31 = 1 := fo02 _ (nq e90 a52) (nq (Ne.symm e7) a1)
              exact em _ (nq e104 a52) (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
          · exact (nq (Ne.symm e10) a2) a18
          · rcases f3 (col 30) with a30 | a30 | a30
            · have a45 : col 45 = 1 := fo02 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              rcases f3 (col 5) with a5 | a5 | a5
              · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
                have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e87) a30) (nq (Ne.symm e93) a33)
                have a52 : col 52 = 0 := fo12 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
                have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e24) a5) (nq (Ne.symm v2) a36)
                have a31 : col 31 = 1 := fo02 _ (nq e90 a52) (nq (Ne.symm e7) a1)
                exact em _ (nq e99 a52) (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
              · exact (nq e26 a45) a5
              · have a49 : col 49 = 1 := fo02 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
                have a16 : col 16 = 0 := fo12 _ (nq e60 a49) (nq e58 a20)
                have a26 : col 26 = 1 := fo02 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
                have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e87) a30) (nq v2 a26)
                have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a40 : col 40 = 0 := fo12 _ (nq e101 a49) (nq (Ne.symm e63) a18)
                exact em _ (nq (Ne.symm e99) a38) (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
            · have a45 : col 45 = 0 := fo12 _ (nq (Ne.symm e88) a30) (nq (Ne.symm e9) a1)
              rcases f3 (col 5) with a5 | a5 | a5
              · exact (nq e26 a45) a5
              · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e25) a5) (nq (Ne.symm e8) a1)
                have a36 : col 36 = 2 := fo01 _ (nq (Ne.symm e93) a33) (nq (Ne.symm e87) a30)
                have a52 : col 52 = 1 := fo02 _ (nq (Ne.symm e104) a45) (nq (Ne.symm e96) a36)
                have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e24) a5) (nq (Ne.symm v2) a36)
                have a31 : col 31 = 0 := fo12 _ (nq e90 a52) (nq (Ne.symm e7) a1)
                exact em _ (nq (Ne.symm e80) a26) (nq e99 a52) (nq (Ne.symm e68) a20)
              · have a49 : col 49 = 0 := fo12 _ (nq (Ne.symm e89) a30) (nq (Ne.symm e27) a5)
                have a16 : col 16 = 1 := fo02 _ (nq e60 a49) (nq e58 a20)
                have a26 : col 26 = 0 := fo12 _ (nq (Ne.symm e59) a16) (nq (Ne.symm e24) a5)
                have a36 : col 36 = 2 := fo01 _ (nq v2 a26) (nq (Ne.symm e87) a30)
                have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e80) a26) (nq (Ne.symm e68) a20)
                have a40 : col 40 = 1 := fo02 _ (nq e101 a49) (nq (Ne.symm e63) a18)
                exact em _ (nq (Ne.symm e104) a45) (nq (Ne.symm e99) a38) (nq (Ne.symm e96) a36)
            · exact (nq (Ne.symm e61) a18) a30
      · exact (nq e11 a20) a2
  exact e81 (s2.symm.trans s1)
