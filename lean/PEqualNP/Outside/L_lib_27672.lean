import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27672 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 36), (0, 53), (1, 13), (1, 21), (1, 55), (2, 28), (2, 31), (2, 34), (2, 38), (2, 41), (3, 12), (3, 18), (3, 29), (3, 46), (4, 5), (4, 27), (4, 44), (4, 54), (5, 9), (5, 16), (5, 56), (6, 12), (6, 26), (6, 29), (7, 15), (7, 22), (7, 25), (7, 39), (8, 10), (8, 17), (8, 44), (8, 54), (9, 21), (9, 27), (9, 55), (10, 14), (10, 32), (10, 33), (10, 40), (10, 45), (11, 15), (11, 22), (11, 47), (11, 52), (12, 29), (12, 46), (13, 36), (13, 46), (14, 28), (14, 35), (14, 41), (15, 16), (15, 53), (16, 21), (16, 47), (17, 22), (17, 25), (17, 42), (18, 26), (18, 29), (19, 37), (19, 43), (19, 45), (19, 56), (20, 28), (20, 34), (20, 35), (20, 40), (21, 53), (22, 44), (23, 31), (23, 34), (23, 40), (23, 51), (24, 30), (24, 33), (24, 35), (24, 40), (25, 36), (26, 55), (27, 48), (27, 52), (30, 31), (30, 38), (30, 51), (32, 36), (32, 50), (33, 38), (33, 41), (35, 51), (36, 39), (36, 42), (36, 49), (37, 47), (37, 48), (37, 52), (39, 53), (42, 51), (43, 46), (43, 48), (43, 50), (44, 52), (45, 50), (45, 54), (46, 49), (47, 56), (48, 55), (49, 50), (54, 56)] →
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
  have e0 : col 0 ≠ col 1 := h (0, 1) (.head _)
  have e1 : col 0 ≠ col 36 := h (0, 36) (.tail _ (.head _))
  have e2 : col 0 ≠ col 53 := h (0, 53) (.tail _ (.tail _ (.head _)))
  have e3 : col 1 ≠ col 13 := h (1, 13) (.tail _ (.tail _ (.tail _ (.head _))))
  have e4 : col 1 ≠ col 21 := h (1, 21) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have e5 : col 1 ≠ col 55 := h (1, 55) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have e6 : col 2 ≠ col 28 := h (2, 28) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have e7 : col 2 ≠ col 31 := h (2, 31) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have e8 : col 2 ≠ col 34 := h (2, 34) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  have e9 : col 2 ≠ col 38 := h (2, 38) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  have e10 : col 2 ≠ col 41 := h (2, 41) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  have e11 : col 3 ≠ col 12 := h (3, 12) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  have e12 : col 3 ≠ col 18 := h (3, 18) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
  have e13 : col 3 ≠ col 29 := h (3, 29) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
  have e14 : col 3 ≠ col 46 := h (3, 46) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
  have e15 : col 4 ≠ col 5 := h (4, 5) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
  have e16 : col 4 ≠ col 27 := h (4, 27) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
  have e17 : col 4 ≠ col 44 := h (4, 44) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
  have e18 : col 4 ≠ col 54 := h (4, 54) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
  have e19 : col 5 ≠ col 9 := h (5, 9) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
  have e20 : col 5 ≠ col 16 := h (5, 16) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
  have e21 : col 5 ≠ col 56 := h (5, 56) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
  have e22 : col 6 ≠ col 12 := h (6, 12) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
  have e23 : col 6 ≠ col 26 := h (6, 26) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))
  have e24 : col 6 ≠ col 29 := h (6, 29) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
  have e25 : col 7 ≠ col 15 := h (7, 15) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))
  have e26 : col 7 ≠ col 22 := h (7, 22) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
  have e27 : col 7 ≠ col 25 := h (7, 25) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
  have e28 : col 7 ≠ col 39 := h (7, 39) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))
  have e29 : col 8 ≠ col 10 := h (8, 10) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))
  have e30 : col 8 ≠ col 17 := h (8, 17) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))
  have e31 : col 8 ≠ col 44 := h (8, 44) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))
  have e32 : col 8 ≠ col 54 := h (8, 54) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))
  have e33 : col 9 ≠ col 21 := h (9, 21) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))
  have e34 : col 9 ≠ col 27 := h (9, 27) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))
  have e35 : col 9 ≠ col 55 := h (9, 55) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))
  have e36 : col 10 ≠ col 14 := h (10, 14) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))
  have e37 : col 10 ≠ col 32 := h (10, 32) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))
  have e38 : col 10 ≠ col 33 := h (10, 33) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))
  have e39 : col 10 ≠ col 40 := h (10, 40) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))
  have e40 : col 10 ≠ col 45 := h (10, 45) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))
  have e41 : col 11 ≠ col 15 := h (11, 15) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))
  have e42 : col 11 ≠ col 22 := h (11, 22) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))
  have e43 : col 11 ≠ col 47 := h (11, 47) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))
  have e44 : col 11 ≠ col 52 := h (11, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))
  have e45 : col 12 ≠ col 29 := h (12, 29) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))
  have e46 : col 12 ≠ col 46 := h (12, 46) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))
  have e47 : col 13 ≠ col 36 := h (13, 36) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))
  have e48 : col 13 ≠ col 46 := h (13, 46) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))
  have e49 : col 14 ≠ col 28 := h (14, 28) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))
  have e50 : col 14 ≠ col 35 := h (14, 35) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))
  have e51 : col 14 ≠ col 41 := h (14, 41) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e52 : col 15 ≠ col 16 := h (15, 16) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e53 : col 15 ≠ col 53 := h (15, 53) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e54 : col 16 ≠ col 21 := h (16, 21) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e55 : col 16 ≠ col 47 := h (16, 47) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e56 : col 17 ≠ col 22 := h (17, 22) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e57 : col 17 ≠ col 25 := h (17, 25) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e58 : col 17 ≠ col 42 := h (17, 42) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e59 : col 18 ≠ col 26 := h (18, 26) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e60 : col 18 ≠ col 29 := h (18, 29) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e61 : col 19 ≠ col 37 := h (19, 37) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e62 : col 19 ≠ col 43 := h (19, 43) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e63 : col 19 ≠ col 45 := h (19, 45) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e64 : col 19 ≠ col 56 := h (19, 56) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e65 : col 20 ≠ col 28 := h (20, 28) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e66 : col 20 ≠ col 34 := h (20, 34) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e67 : col 20 ≠ col 35 := h (20, 35) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e68 : col 20 ≠ col 40 := h (20, 40) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e69 : col 21 ≠ col 53 := h (21, 53) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e70 : col 22 ≠ col 44 := h (22, 44) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e71 : col 23 ≠ col 31 := h (23, 31) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e72 : col 23 ≠ col 34 := h (23, 34) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e73 : col 23 ≠ col 40 := h (23, 40) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e74 : col 23 ≠ col 51 := h (23, 51) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e75 : col 24 ≠ col 30 := h (24, 30) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e76 : col 24 ≠ col 33 := h (24, 33) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e77 : col 24 ≠ col 35 := h (24, 35) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e78 : col 24 ≠ col 40 := h (24, 40) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e79 : col 25 ≠ col 36 := h (25, 36) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e80 : col 26 ≠ col 55 := h (26, 55) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e81 : col 27 ≠ col 48 := h (27, 48) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e82 : col 27 ≠ col 52 := h (27, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e83 : col 30 ≠ col 31 := h (30, 31) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e84 : col 30 ≠ col 38 := h (30, 38) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e85 : col 30 ≠ col 51 := h (30, 51) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e86 : col 32 ≠ col 36 := h (32, 36) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e87 : col 32 ≠ col 50 := h (32, 50) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e88 : col 33 ≠ col 38 := h (33, 38) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e89 : col 33 ≠ col 41 := h (33, 41) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e90 : col 35 ≠ col 51 := h (35, 51) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e91 : col 36 ≠ col 39 := h (36, 39) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e92 : col 36 ≠ col 42 := h (36, 42) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e93 : col 36 ≠ col 49 := h (36, 49) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e94 : col 37 ≠ col 47 := h (37, 47) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e95 : col 37 ≠ col 48 := h (37, 48) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e96 : col 37 ≠ col 52 := h (37, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e97 : col 39 ≠ col 53 := h (39, 53) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e98 : col 42 ≠ col 51 := h (42, 51) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e99 : col 43 ≠ col 46 := h (43, 46) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e100 : col 43 ≠ col 48 := h (43, 48) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e101 : col 43 ≠ col 50 := h (43, 50) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e102 : col 44 ≠ col 52 := h (44, 52) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e103 : col 45 ≠ col 50 := h (45, 50) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e104 : col 45 ≠ col 54 := h (45, 54) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e105 : col 46 ≠ col 49 := h (46, 49) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e106 : col 47 ≠ col 56 := h (47, 56) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e107 : col 48 ≠ col 55 := h (48, 55) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e108 : col 49 ≠ col 50 := h (49, 50) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have e109 : col 54 ≠ col 56 := h (54, 56) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have s1 : col 10 = col 42 := by
    refine Decidable.byContradiction fun v1 => ?_
    have s2 : col 46 = col 26 := by
      refine Decidable.byContradiction fun v2 => ?_
      rcases f3 (col 3) with a3 | a3 | a3
      · rcases f3 (col 12) with a12 | a12 | a12
        · exact (nq (Ne.symm e11) a3) a12
        · have a29 : col 29 = 2 := fo01 _ (nq (Ne.symm e13) a3) (nq (Ne.symm e45) a12)
          have a46 : col 46 = 2 := fo01 _ (nq (Ne.symm e14) a3) (nq (Ne.symm e46) a12)
          have a6 : col 6 = 0 := fo12 _ (nq e22 a12) (nq e24 a29)
          have a18 : col 18 = 1 := fo02 _ (nq (Ne.symm e12) a3) (nq e60 a29)
          exact em _ (nq (Ne.symm e23) a6) (nq (Ne.symm e59) a18) (nq (Ne.symm v2) a46)
        · have a29 : col 29 = 1 := fo02 _ (nq (Ne.symm e13) a3) (nq (Ne.symm e45) a12)
          have a46 : col 46 = 1 := fo02 _ (nq (Ne.symm e14) a3) (nq (Ne.symm e46) a12)
          have a6 : col 6 = 0 := fo12 _ (nq e24 a29) (nq e22 a12)
          have a18 : col 18 = 2 := fo01 _ (nq (Ne.symm e12) a3) (nq e60 a29)
          exact em _ (nq (Ne.symm e23) a6) (nq (Ne.symm v2) a46) (nq (Ne.symm e59) a18)
      · rcases f3 (col 12) with a12 | a12 | a12
        · have a29 : col 29 = 2 := fo01 _ (nq (Ne.symm e45) a12) (nq (Ne.symm e13) a3)
          have a46 : col 46 = 2 := fo01 _ (nq (Ne.symm e46) a12) (nq (Ne.symm e14) a3)
          have a6 : col 6 = 1 := fo02 _ (nq e22 a12) (nq e24 a29)
          have a18 : col 18 = 0 := fo12 _ (nq (Ne.symm e12) a3) (nq e60 a29)
          exact em _ (nq (Ne.symm e59) a18) (nq (Ne.symm e23) a6) (nq (Ne.symm v2) a46)
        · exact (nq (Ne.symm e11) a3) a12
        · have a29 : col 29 = 0 := fo12 _ (nq (Ne.symm e13) a3) (nq (Ne.symm e45) a12)
          have a46 : col 46 = 0 := fo12 _ (nq (Ne.symm e14) a3) (nq (Ne.symm e46) a12)
          have a6 : col 6 = 1 := fo02 _ (nq e24 a29) (nq e22 a12)
          have a18 : col 18 = 2 := fo01 _ (nq e60 a29) (nq (Ne.symm e12) a3)
          exact em _ (nq (Ne.symm v2) a46) (nq (Ne.symm e23) a6) (nq (Ne.symm e59) a18)
      · rcases f3 (col 12) with a12 | a12 | a12
        · have a29 : col 29 = 1 := fo02 _ (nq (Ne.symm e45) a12) (nq (Ne.symm e13) a3)
          have a46 : col 46 = 1 := fo02 _ (nq (Ne.symm e46) a12) (nq (Ne.symm e14) a3)
          have a6 : col 6 = 2 := fo01 _ (nq e22 a12) (nq e24 a29)
          have a18 : col 18 = 0 := fo12 _ (nq e60 a29) (nq (Ne.symm e12) a3)
          exact em _ (nq (Ne.symm e59) a18) (nq (Ne.symm v2) a46) (nq (Ne.symm e23) a6)
        · have a29 : col 29 = 0 := fo12 _ (nq (Ne.symm e45) a12) (nq (Ne.symm e13) a3)
          have a46 : col 46 = 0 := fo12 _ (nq (Ne.symm e46) a12) (nq (Ne.symm e14) a3)
          have a6 : col 6 = 2 := fo01 _ (nq e24 a29) (nq e22 a12)
          have a18 : col 18 = 1 := fo02 _ (nq e60 a29) (nq (Ne.symm e12) a3)
          exact em _ (nq (Ne.symm v2) a46) (nq (Ne.symm e59) a18) (nq (Ne.symm e23) a6)
        · exact (nq (Ne.symm e11) a3) a12
    have s3 : col 46 = col 55 := by
      refine Decidable.byContradiction fun v3 => ?_
      have q1 := hL4 (col 27) (col 4) (col 9) (col 5) (Ne.symm e16) e15 (Ne.symm e34) (Ne.symm e19)
      have q2 := hL4 (col 5) (col 56) (col 16) (col 47) e21 (Ne.symm e106) e20 e55
      have q3 := hL4 (col 47) (col 37) (col 11) (col 52) (Ne.symm e94) e96 (Ne.symm e43) e44
      have q4 := hL4 (col 52) (col 27) (col 44) (col 4) (Ne.symm e82) (Ne.symm e16) (Ne.symm e102) (Ne.symm e17)
      have q5 := hL4 (col 4) (col 5) (col 54) (col 56) e15 e21 e18 e109
      have q6 := hL4 (col 56) (col 47) (col 19) (col 37) (Ne.symm e106) (Ne.symm e94) (Ne.symm e64) e61
      have q7 := hL4 (col 37) (col 52) (col 48) (col 27) e96 (Ne.symm e82) e95 (Ne.symm e81)
      have q8 := hL4 (col 9) (col 5) (col 21) (col 16) (Ne.symm e19) e20 e33 (Ne.symm e54)
      have q9 := hL4 (col 16) (col 47) (col 15) (col 11) e55 (Ne.symm e43) (Ne.symm e52) (Ne.symm e41)
      have q10 := hL4 (col 11) (col 52) (col 22) (col 44) e44 (Ne.symm e102) e42 e70
      have q11 := hL4 (col 44) (col 4) (col 8) (col 54) (Ne.symm e17) e18 (Ne.symm e31) e32
      have q12 := hL4 (col 54) (col 56) (col 45) (col 19) e109 (Ne.symm e64) (Ne.symm e104) (Ne.symm e63)
      have q13 := hL4 (col 19) (col 37) (col 43) (col 48) e61 e95 e62 e100
      have q14 := hL4 (col 48) (col 27) (col 55) (col 9) (Ne.symm e81) (Ne.symm e34) e107 (Ne.symm e35)
      have q15 := hL4 (col 55) (col 9) (col 1) (col 21) (Ne.symm e35) e33 (Ne.symm e5) e4
      have q16 := hL4 (col 21) (col 16) (col 53) (col 15) (Ne.symm e54) (Ne.symm e52) e69 (Ne.symm e53)
      have q17 := hL4 (col 15) (col 11) (col 7) (col 22) (Ne.symm e41) e42 (Ne.symm e25) e26
      have q18 := hL4 (col 22) (col 44) (col 17) (col 8) e70 (Ne.symm e31) (Ne.symm e56) (Ne.symm e30)
      have q19 := hL4 (col 8) (col 54) (col 10) (col 45) e32 (Ne.symm e104) e29 e40
      have q20 := hL4 (col 45) (col 19) (col 50) (col 43) (Ne.symm e63) e62 e103 (Ne.symm e101)
      have q21 := hL4 (col 43) (col 48) (col 46) (col 55) e100 e107 e99 v3
      have q22 := hL4 (col 1) (col 21) (col 0) (col 53) e4 e69 (Ne.symm e0) e2
      have q23 := hL4 (col 53) (col 15) (col 39) (col 7) (Ne.symm e53) (Ne.symm e25) (Ne.symm e97) (Ne.symm e28)
      have q24 := hL4 (col 7) (col 22) (col 25) (col 17) e26 (Ne.symm e56) e27 (Ne.symm e57)
      have q25 := hL4 (col 17) (col 8) (col 42) (col 10) (Ne.symm e30) e29 e58 (Ne.symm v1)
      have q26 := hL4 (col 10) (col 45) (col 32) (col 50) e40 e103 e37 e87
      have q27 := hL4 (col 50) (col 43) (col 49) (col 46) (Ne.symm e101) e99 (Ne.symm e108) (Ne.symm e105)
      have q28 := hL4 (col 46) (col 55) (col 13) (col 1) v3 (Ne.symm e5) (Ne.symm e48) (Ne.symm e3)
      have q29 := hL4 (col 13) (col 1) (col 36) (col 0) (Ne.symm e3) (Ne.symm e0) e47 (Ne.symm e1)
      have q30 := hL4 (col 0) (col 53) (col 36) (col 39) e2 (Ne.symm e97) e1 e91
      have q31 := hL4 (col 39) (col 7) (col 36) (col 25) (Ne.symm e28) e27 (Ne.symm e91) (Ne.symm e79)
      have q32 := hL4 (col 25) (col 17) (col 36) (col 42) (Ne.symm e57) e58 e79 e92
      have q33 := hL4 (col 42) (col 10) (col 36) (col 32) (Ne.symm v1) e37 (Ne.symm e92) (Ne.symm e86)
      have q34 := hL4 (col 32) (col 50) (col 36) (col 49) e87 (Ne.symm e108) e86 e93
      have q35 := hL4 (col 49) (col 46) (col 36) (col 13) (Ne.symm e105) (Ne.symm e48) (Ne.symm e93) (Ne.symm e47)
      have q36 := hA (col 0) (col 36) e1
      have q37 := hA (col 13) (col 36) e47
      have q38 := hA (col 25) (col 36) e79
      have q39 := hA (col 32) (col 36) e86
      have q40 := hA (col 39) (col 36) (Ne.symm e91)
      have q41 := hA (col 42) (col 36) (Ne.symm e92)
      have q42 := hA (col 49) (col 36) (Ne.symm e93)
      omega
    exact e80 (s2.symm.trans s3)
  have s4 : col 10 = col 51 := by
    refine Decidable.byContradiction fun v4 => ?_
    rcases f3 (col 2) with a2 | a2 | a2
    · rcases f3 (col 28) with a28 | a28 | a28
      · exact (nq (Ne.symm e6) a2) a28
      · rcases f3 (col 14) with a14 | a14 | a14
        · rcases f3 (col 10) with a10 | a10 | a10
          · exact (nq e36 a14) a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              rcases f3 (col 23) with a23 | a23 | a23
              · have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
                have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq e90 a51)
                have a24 : col 24 = 0 := fo12 _ (nq e77 a35) (nq e78 a40)
                have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e75) a24) (nq e85 a51)
                have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
                have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                exact em _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30) (nq (Ne.symm e88) a33)
              · have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
                have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e72) a23)
                rcases f3 (col 24) with a24 | a24 | a24
                · have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                  exact em _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30) (nq (Ne.symm e88) a33)
                · have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
                  exact em _ (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
                · exact (nq e78 a40) a24
              · exact (nq e73 a40) a23
            · exact (nq e65 a28) a20
            · have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a23 : col 23 = 2 := fo01 _ (nq e73 a40) (nq e72 a34)
              have a24 : col 24 = 2 := fo01 _ (nq e78 a40) (nq e77 a35)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
              exact em _ (nq e85 a51) (nq e83 a31) (nq (Ne.symm e75) a24)
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              rcases f3 (col 23) with a23 | a23 | a23
              · have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
                have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq e90 a51)
                have a24 : col 24 = 0 := fo12 _ (nq e78 a40) (nq e77 a35)
                have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e75) a24) (nq e85 a51)
                have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
                have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                exact em _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33) (nq (Ne.symm e84) a30)
              · exact (nq e73 a40) a23
              · have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
                have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e72) a23)
                rcases f3 (col 24) with a24 | a24 | a24
                · have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                  exact em _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33) (nq (Ne.symm e84) a30)
                · exact (nq e78 a40) a24
                · have a30 : col 30 = 0 := fo12 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
                  exact em _ (nq (Ne.symm e85) a30) (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
            · exact (nq e65 a28) a20
            · have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
              have a23 : col 23 = 2 := fo01 _ (nq e74 a51) (nq e72 a34)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a30 : col 30 = 2 := fo01 _ (nq e85 a51) (nq e83 a31)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
              have a24 : col 24 = 0 := fo12 _ (nq e77 a35) (nq e75 a30)
              exact em _ (nq (Ne.symm e76) a24) (nq e88 a38) (nq (Ne.symm e38) a10)
        · exact (nq e49 a28) a14
        · have a41 : col 41 = 1 := fo02 _ (nq (Ne.symm e10) a2) (nq (Ne.symm e51) a14)
          rcases f3 (col 10) with a10 | a10 | a10
          · have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e38) a10) (nq e89 a41)
            have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
            rcases f3 (col 20) with a20 | a20 | a20
            · have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
              have a24 : col 24 = 0 := fo12 _ (nq e77 a35) (nq e76 a33)
              exact em _ (nq (Ne.symm e75) a24) (nq e84 a38) (nq e85 a51)
            · exact (nq e65 a28) a20
            · have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a24 : col 24 = 0 := fo12 _ (nq e78 a40) (nq e76 a33)
              have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e75) a24) (nq e84 a38)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
              have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
              exact em _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35) (nq (Ne.symm e85) a30)
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a24 : col 24 = 0 := fo12 _ (nq e77 a35) (nq e78 a40)
              have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e76) a24) (nq e89 a41)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
              have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e75) a24) (nq e84 a38)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30)
              exact em _ (nq e74 a51) (nq e71 a31) (nq e73 a40)
            · exact (nq e65 a28) a20
            · have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a23 : col 23 = 2 := fo01 _ (nq e73 a40) (nq e72 a34)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
              have a30 : col 30 = 2 := fo01 _ (nq e85 a51) (nq e83 a31)
              have a35 : col 35 = 1 := fo02 _ (nq e90 a51) (nq (Ne.symm e67) a20)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
              exact em _ (nq e78 a40) (nq e77 a35) (nq e75 a30)
          · exact (nq e36 a14) a10
      · rcases f3 (col 14) with a14 | a14 | a14
        · rcases f3 (col 10) with a10 | a10 | a10
          · exact (nq e36 a14) a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              rcases f3 (col 23) with a23 | a23 | a23
              · have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
                have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq e90 a51)
                have a24 : col 24 = 0 := fo12 _ (nq e77 a35) (nq e78 a40)
                have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e75) a24) (nq e85 a51)
                have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
                have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                exact em _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30) (nq (Ne.symm e88) a33)
              · have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
                have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e72) a23)
                rcases f3 (col 24) with a24 | a24 | a24
                · have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                  exact em _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30) (nq (Ne.symm e88) a33)
                · have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
                  exact em _ (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
                · exact (nq e78 a40) a24
              · exact (nq e73 a40) a23
            · have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
              have a23 : col 23 = 1 := fo02 _ (nq e74 a51) (nq e72 a34)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a30 : col 30 = 1 := fo02 _ (nq e85 a51) (nq e83 a31)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
              have a24 : col 24 = 0 := fo12 _ (nq e75 a30) (nq e77 a35)
              exact em _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10) (nq e88 a38)
            · exact (nq e65 a28) a20
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              rcases f3 (col 23) with a23 | a23 | a23
              · have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
                have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq e90 a51)
                have a24 : col 24 = 0 := fo12 _ (nq e78 a40) (nq e77 a35)
                have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e75) a24) (nq e85 a51)
                have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
                have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                exact em _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33) (nq (Ne.symm e84) a30)
              · exact (nq e73 a40) a23
              · have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
                have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e72) a23)
                rcases f3 (col 24) with a24 | a24 | a24
                · have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                  exact em _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33) (nq (Ne.symm e84) a30)
                · exact (nq e78 a40) a24
                · have a30 : col 30 = 0 := fo12 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
                  exact em _ (nq (Ne.symm e85) a30) (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
            · have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a23 : col 23 = 1 := fo02 _ (nq e73 a40) (nq e72 a34)
              have a24 : col 24 = 1 := fo02 _ (nq e78 a40) (nq e77 a35)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
              exact em _ (nq e85 a51) (nq (Ne.symm e75) a24) (nq e83 a31)
            · exact (nq e65 a28) a20
        · have a41 : col 41 = 2 := fo01 _ (nq (Ne.symm e10) a2) (nq (Ne.symm e51) a14)
          rcases f3 (col 10) with a10 | a10 | a10
          · have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e38) a10) (nq e89 a41)
            have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
            rcases f3 (col 20) with a20 | a20 | a20
            · have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
              have a24 : col 24 = 0 := fo12 _ (nq e76 a33) (nq e77 a35)
              exact em _ (nq (Ne.symm e75) a24) (nq e85 a51) (nq e84 a38)
            · have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a24 : col 24 = 0 := fo12 _ (nq e76 a33) (nq e78 a40)
              have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e75) a24) (nq e84 a38)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
              have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
              exact em _ (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30) (nq (Ne.symm e90) a35)
            · exact (nq e65 a28) a20
          · exact (nq e36 a14) a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a24 : col 24 = 0 := fo12 _ (nq e78 a40) (nq e77 a35)
              have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e76) a24) (nq e89 a41)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
              have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e75) a24) (nq e84 a38)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10)
              exact em _ (nq e74 a51) (nq e73 a40) (nq e71 a31)
            · have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a23 : col 23 = 1 := fo02 _ (nq e73 a40) (nq e72 a34)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
              have a30 : col 30 = 1 := fo02 _ (nq e85 a51) (nq e83 a31)
              have a35 : col 35 = 2 := fo01 _ (nq e90 a51) (nq (Ne.symm e67) a20)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
              exact em _ (nq e78 a40) (nq e75 a30) (nq e77 a35)
            · exact (nq e65 a28) a20
        · exact (nq e49 a28) a14
    · rcases f3 (col 28) with a28 | a28 | a28
      · rcases f3 (col 14) with a14 | a14 | a14
        · exact (nq e49 a28) a14
        · rcases f3 (col 10) with a10 | a10 | a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · exact (nq e65 a28) a20
            · have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              rcases f3 (col 23) with a23 | a23 | a23
              · have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
                have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e72) a23) (nq (Ne.symm e8) a2)
                rcases f3 (col 24) with a24 | a24 | a24
                · have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
                  exact em _ (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30) (nq (Ne.symm e90) a35)
                · have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                  exact em _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
                · exact (nq e78 a40) a24
              · have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
                have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq e90 a51)
                have a24 : col 24 = 1 := fo02 _ (nq e77 a35) (nq e78 a40)
                have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e75) a24) (nq e85 a51)
                have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
                have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                exact em _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
              · exact (nq e73 a40) a23
            · have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a23 : col 23 = 2 := fo01 _ (nq e72 a34) (nq e73 a40)
              have a24 : col 24 = 2 := fo01 _ (nq e77 a35) (nq e78 a40)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
              exact em _ (nq e83 a31) (nq e85 a51) (nq (Ne.symm e75) a24)
          · exact (nq e36 a14) a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · exact (nq e65 a28) a20
            · have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              rcases f3 (col 23) with a23 | a23 | a23
              · exact (nq e73 a40) a23
              · have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
                have a35 : col 35 = 2 := fo01 _ (nq e90 a51) (nq (Ne.symm e67) a20)
                have a24 : col 24 = 1 := fo02 _ (nq e78 a40) (nq e77 a35)
                have a30 : col 30 = 2 := fo01 _ (nq e85 a51) (nq (Ne.symm e75) a24)
                have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
                have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                exact em _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
              · have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
                have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e72) a23)
                rcases f3 (col 24) with a24 | a24 | a24
                · exact (nq e78 a40) a24
                · have a30 : col 30 = 2 := fo01 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                  exact em _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
                · have a30 : col 30 = 1 := fo02 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
                  exact em _ (nq (Ne.symm e90) a35) (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10)
            · have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
              have a23 : col 23 = 2 := fo01 _ (nq e72 a34) (nq e74 a51)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a30 : col 30 = 2 := fo01 _ (nq e83 a31) (nq e85 a51)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
              have a24 : col 24 = 1 := fo02 _ (nq e77 a35) (nq e75 a30)
              exact em _ (nq e88 a38) (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
        · have a41 : col 41 = 0 := fo12 _ (nq (Ne.symm e10) a2) (nq (Ne.symm e51) a14)
          rcases f3 (col 10) with a10 | a10 | a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · exact (nq e65 a28) a20
            · have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a24 : col 24 = 1 := fo02 _ (nq e77 a35) (nq e78 a40)
              have a33 : col 33 = 2 := fo01 _ (nq e89 a41) (nq (Ne.symm e76) a24)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
              have a30 : col 30 = 2 := fo01 _ (nq e84 a38) (nq (Ne.symm e75) a24)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30)
              exact em _ (nq e71 a31) (nq e74 a51) (nq e73 a40)
            · have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a23 : col 23 = 2 := fo01 _ (nq e72 a34) (nq e73 a40)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
              have a30 : col 30 = 2 := fo01 _ (nq e83 a31) (nq e85 a51)
              have a35 : col 35 = 0 := fo12 _ (nq e90 a51) (nq (Ne.symm e67) a20)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
              exact em _ (nq e77 a35) (nq e78 a40) (nq e75 a30)
          · have a33 : col 33 = 2 := fo01 _ (nq e89 a41) (nq (Ne.symm e38) a10)
            have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
            rcases f3 (col 20) with a20 | a20 | a20
            · exact (nq e65 a28) a20
            · have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
              have a24 : col 24 = 1 := fo02 _ (nq e77 a35) (nq e76 a33)
              exact em _ (nq e84 a38) (nq (Ne.symm e75) a24) (nq e85 a51)
            · have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e66) a20)
              have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a24 : col 24 = 1 := fo02 _ (nq e78 a40) (nq e76 a33)
              have a30 : col 30 = 2 := fo01 _ (nq e84 a38) (nq (Ne.symm e75) a24)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
              have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
              exact em _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30)
          · exact (nq e36 a14) a10
      · exact (nq (Ne.symm e6) a2) a28
      · rcases f3 (col 14) with a14 | a14 | a14
        · have a41 : col 41 = 2 := fo01 _ (nq (Ne.symm e51) a14) (nq (Ne.symm e10) a2)
          rcases f3 (col 10) with a10 | a10 | a10
          · exact (nq e36 a14) a10
          · have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e38) a10) (nq e89 a41)
            have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
            rcases f3 (col 20) with a20 | a20 | a20
            · have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a24 : col 24 = 1 := fo02 _ (nq e76 a33) (nq e78 a40)
              have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e75) a24) (nq e84 a38)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
              have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
              exact em _ (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
            · have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
              have a24 : col 24 = 1 := fo02 _ (nq e76 a33) (nq e77 a35)
              exact em _ (nq e85 a51) (nq (Ne.symm e75) a24) (nq e84 a38)
            · exact (nq e65 a28) a20
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a23 : col 23 = 0 := fo12 _ (nq e73 a40) (nq e72 a34)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
              have a30 : col 30 = 0 := fo12 _ (nq e85 a51) (nq e83 a31)
              have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq e90 a51)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
              exact em _ (nq e75 a30) (nq e78 a40) (nq e77 a35)
            · have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a24 : col 24 = 1 := fo02 _ (nq e78 a40) (nq e77 a35)
              have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e76) a24) (nq e89 a41)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
              have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e75) a24) (nq e84 a38)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10)
              exact em _ (nq e73 a40) (nq e74 a51) (nq e71 a31)
            · exact (nq e65 a28) a20
        · rcases f3 (col 10) with a10 | a10 | a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
              have a23 : col 23 = 0 := fo12 _ (nq e74 a51) (nq e72 a34)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a30 : col 30 = 0 := fo12 _ (nq e85 a51) (nq e83 a31)
              have a38 : col 38 = 2 := fo01 _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
              have a24 : col 24 = 1 := fo02 _ (nq e75 a30) (nq e77 a35)
              exact em _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24) (nq e88 a38)
            · have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              rcases f3 (col 23) with a23 | a23 | a23
              · have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
                have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e72) a23) (nq (Ne.symm e8) a2)
                rcases f3 (col 24) with a24 | a24 | a24
                · have a30 : col 30 = 1 := fo02 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
                  exact em _ (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30) (nq (Ne.symm e90) a35)
                · have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                  exact em _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
                · exact (nq e78 a40) a24
              · have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
                have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq e90 a51)
                have a24 : col 24 = 1 := fo02 _ (nq e77 a35) (nq e78 a40)
                have a30 : col 30 = 0 := fo12 _ (nq (Ne.symm e75) a24) (nq e85 a51)
                have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
                have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                exact em _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2) (nq (Ne.symm e88) a33)
              · exact (nq e73 a40) a23
            · exact (nq e65 a28) a20
          · exact (nq e36 a14) a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a34 : col 34 = 2 := fo01 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a35 : col 35 = 2 := fo01 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a23 : col 23 = 0 := fo12 _ (nq e73 a40) (nq e72 a34)
              have a24 : col 24 = 0 := fo12 _ (nq e78 a40) (nq e77 a35)
              have a31 : col 31 = 2 := fo01 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
              exact em _ (nq (Ne.symm e75) a24) (nq e85 a51) (nq e83 a31)
            · have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              rcases f3 (col 23) with a23 | a23 | a23
              · exact (nq e73 a40) a23
              · have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
                have a35 : col 35 = 2 := fo01 _ (nq e90 a51) (nq (Ne.symm e67) a20)
                have a24 : col 24 = 1 := fo02 _ (nq e78 a40) (nq e77 a35)
                have a30 : col 30 = 2 := fo01 _ (nq e85 a51) (nq (Ne.symm e75) a24)
                have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e83) a30)
                have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                exact em _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
              · have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e7) a2) (nq (Ne.symm e71) a23)
                have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e8) a2) (nq (Ne.symm e72) a23)
                rcases f3 (col 24) with a24 | a24 | a24
                · exact (nq e78 a40) a24
                · have a30 : col 30 = 2 := fo01 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
                  exact em _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2) (nq (Ne.symm e84) a30)
                · have a30 : col 30 = 1 := fo02 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
                  exact em _ (nq (Ne.symm e90) a35) (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10)
            · exact (nq e65 a28) a20
        · exact (nq e49 a28) a14
    · rcases f3 (col 28) with a28 | a28 | a28
      · rcases f3 (col 14) with a14 | a14 | a14
        · exact (nq e49 a28) a14
        · have a41 : col 41 = 0 := fo12 _ (nq (Ne.symm e51) a14) (nq (Ne.symm e10) a2)
          rcases f3 (col 10) with a10 | a10 | a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · exact (nq e65 a28) a20
            · have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a23 : col 23 = 1 := fo02 _ (nq e72 a34) (nq e73 a40)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
              have a30 : col 30 = 1 := fo02 _ (nq e83 a31) (nq e85 a51)
              have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq e90 a51)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
              exact em _ (nq e77 a35) (nq e75 a30) (nq e78 a40)
            · have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a24 : col 24 = 2 := fo01 _ (nq e77 a35) (nq e78 a40)
              have a33 : col 33 = 1 := fo02 _ (nq e89 a41) (nq (Ne.symm e76) a24)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
              have a30 : col 30 = 1 := fo02 _ (nq e84 a38) (nq (Ne.symm e75) a24)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30)
              exact em _ (nq e71 a31) (nq e73 a40) (nq e74 a51)
          · exact (nq e36 a14) a10
          · have a33 : col 33 = 1 := fo02 _ (nq e89 a41) (nq (Ne.symm e38) a10)
            have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
            rcases f3 (col 20) with a20 | a20 | a20
            · exact (nq e65 a28) a20
            · have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a24 : col 24 = 2 := fo01 _ (nq e78 a40) (nq e76 a33)
              have a30 : col 30 = 1 := fo02 _ (nq e84 a38) (nq (Ne.symm e75) a24)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
              have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
              exact em _ (nq (Ne.symm e90) a35) (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10)
            · have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
              have a24 : col 24 = 2 := fo01 _ (nq e77 a35) (nq e76 a33)
              exact em _ (nq e84 a38) (nq e85 a51) (nq (Ne.symm e75) a24)
        · rcases f3 (col 10) with a10 | a10 | a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · exact (nq e65 a28) a20
            · have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a23 : col 23 = 1 := fo02 _ (nq e72 a34) (nq e73 a40)
              have a24 : col 24 = 1 := fo02 _ (nq e77 a35) (nq e78 a40)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
              exact em _ (nq e83 a31) (nq (Ne.symm e75) a24) (nq e85 a51)
            · have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              rcases f3 (col 23) with a23 | a23 | a23
              · have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
                have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e72) a23) (nq (Ne.symm e8) a2)
                rcases f3 (col 24) with a24 | a24 | a24
                · have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
                  exact em _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35) (nq (Ne.symm e85) a30)
                · exact (nq e78 a40) a24
                · have a30 : col 30 = 0 := fo12 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                  exact em _ (nq (Ne.symm e84) a30) (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
              · exact (nq e73 a40) a23
              · have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
                have a35 : col 35 = 0 := fo12 _ (nq e90 a51) (nq (Ne.symm e67) a20)
                have a24 : col 24 = 2 := fo01 _ (nq e77 a35) (nq e78 a40)
                have a30 : col 30 = 0 := fo12 _ (nq e85 a51) (nq (Ne.symm e75) a24)
                have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
                have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                exact em _ (nq (Ne.symm e84) a30) (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
          · rcases f3 (col 20) with a20 | a20 | a20
            · exact (nq e65 a28) a20
            · have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
              have a23 : col 23 = 1 := fo02 _ (nq e72 a34) (nq e74 a51)
              have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a30 : col 30 = 1 := fo02 _ (nq e83 a31) (nq e85 a51)
              have a38 : col 38 = 0 := fo12 _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
              have a24 : col 24 = 2 := fo01 _ (nq e77 a35) (nq e75 a30)
              exact em _ (nq e88 a38) (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
            · have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              rcases f3 (col 23) with a23 | a23 | a23
              · exact (nq e73 a40) a23
              · have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
                have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e72) a23) (nq (Ne.symm e8) a2)
                rcases f3 (col 24) with a24 | a24 | a24
                · exact (nq e78 a40) a24
                · have a30 : col 30 = 2 := fo01 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
                  exact em _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30)
                · have a30 : col 30 = 1 := fo02 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                  exact em _ (nq (Ne.symm e88) a33) (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
              · have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
                have a35 : col 35 = 1 := fo02 _ (nq e90 a51) (nq (Ne.symm e67) a20)
                have a24 : col 24 = 2 := fo01 _ (nq e78 a40) (nq e77 a35)
                have a30 : col 30 = 1 := fo02 _ (nq e85 a51) (nq (Ne.symm e75) a24)
                have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
                have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                exact em _ (nq (Ne.symm e88) a33) (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
          · exact (nq e36 a14) a10
      · rcases f3 (col 14) with a14 | a14 | a14
        · have a41 : col 41 = 1 := fo02 _ (nq (Ne.symm e51) a14) (nq (Ne.symm e10) a2)
          rcases f3 (col 10) with a10 | a10 | a10
          · exact (nq e36 a14) a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a23 : col 23 = 0 := fo12 _ (nq e72 a34) (nq e73 a40)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
              have a30 : col 30 = 0 := fo12 _ (nq e83 a31) (nq e85 a51)
              have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq e90 a51)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
              exact em _ (nq e75 a30) (nq e77 a35) (nq e78 a40)
            · exact (nq e65 a28) a20
            · have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              have a24 : col 24 = 2 := fo01 _ (nq e78 a40) (nq e77 a35)
              have a33 : col 33 = 0 := fo12 _ (nq e89 a41) (nq (Ne.symm e76) a24)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
              have a30 : col 30 = 0 := fo12 _ (nq e84 a38) (nq (Ne.symm e75) a24)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm e85) a30) (nq (Ne.symm v4) a10)
              exact em _ (nq e73 a40) (nq e71 a31) (nq e74 a51)
          · have a33 : col 33 = 0 := fo12 _ (nq e89 a41) (nq (Ne.symm e38) a10)
            have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
            rcases f3 (col 20) with a20 | a20 | a20
            · have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a24 : col 24 = 2 := fo01 _ (nq e76 a33) (nq e78 a40)
              have a30 : col 30 = 0 := fo12 _ (nq e84 a38) (nq (Ne.symm e75) a24)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
              have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e77) a24)
              exact em _ (nq (Ne.symm e85) a30) (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
            · exact (nq e65 a28) a20
            · have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e50) a14) (nq (Ne.symm e67) a20)
              have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10)
              have a24 : col 24 = 2 := fo01 _ (nq e76 a33) (nq e77 a35)
              exact em _ (nq e85 a51) (nq e84 a38) (nq (Ne.symm e75) a24)
        · exact (nq e49 a28) a14
        · rcases f3 (col 10) with a10 | a10 | a10
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35)
              have a23 : col 23 = 0 := fo12 _ (nq e72 a34) (nq e74 a51)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a30 : col 30 = 0 := fo12 _ (nq e83 a31) (nq e85 a51)
              have a38 : col 38 = 1 := fo02 _ (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
              have a24 : col 24 = 2 := fo01 _ (nq e75 a30) (nq e77 a35)
              exact em _ (nq (Ne.symm e38) a10) (nq e88 a38) (nq (Ne.symm e76) a24)
            · exact (nq e65 a28) a20
            · have a40 : col 40 = 1 := fo02 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              rcases f3 (col 23) with a23 | a23 | a23
              · have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
                have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e72) a23) (nq (Ne.symm e8) a2)
                rcases f3 (col 24) with a24 | a24 | a24
                · have a30 : col 30 = 2 := fo01 _ (nq (Ne.symm e75) a24) (nq e83 a31)
                  have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
                  exact em _ (nq (Ne.symm v4) a10) (nq (Ne.symm e90) a35) (nq (Ne.symm e85) a30)
                · exact (nq e78 a40) a24
                · have a30 : col 30 = 0 := fo12 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                  exact em _ (nq (Ne.symm e84) a30) (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
              · exact (nq e73 a40) a23
              · have a51 : col 51 = 1 := fo02 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
                have a35 : col 35 = 0 := fo12 _ (nq e90 a51) (nq (Ne.symm e67) a20)
                have a24 : col 24 = 2 := fo01 _ (nq e77 a35) (nq e78 a40)
                have a30 : col 30 = 0 := fo12 _ (nq e85 a51) (nq (Ne.symm e75) a24)
                have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
                have a33 : col 33 = 1 := fo02 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                exact em _ (nq (Ne.symm e84) a30) (nq (Ne.symm e88) a33) (nq (Ne.symm e9) a2)
          · rcases f3 (col 20) with a20 | a20 | a20
            · have a34 : col 34 = 1 := fo02 _ (nq (Ne.symm e66) a20) (nq (Ne.symm e8) a2)
              have a35 : col 35 = 1 := fo02 _ (nq (Ne.symm e67) a20) (nq (Ne.symm e50) a14)
              have a40 : col 40 = 2 := fo01 _ (nq (Ne.symm e68) a20) (nq (Ne.symm e39) a10)
              have a23 : col 23 = 0 := fo12 _ (nq e72 a34) (nq e73 a40)
              have a24 : col 24 = 0 := fo12 _ (nq e77 a35) (nq e78 a40)
              have a31 : col 31 = 1 := fo02 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
              have a33 : col 33 = 2 := fo01 _ (nq (Ne.symm e76) a24) (nq (Ne.symm e38) a10)
              have a51 : col 51 = 2 := fo01 _ (nq (Ne.symm e74) a23) (nq (Ne.symm v4) a10)
              exact em _ (nq (Ne.symm e75) a24) (nq e83 a31) (nq e85 a51)
            · exact (nq e65 a28) a20
            · have a40 : col 40 = 0 := fo12 _ (nq (Ne.symm e39) a10) (nq (Ne.symm e68) a20)
              rcases f3 (col 23) with a23 | a23 | a23
              · exact (nq e73 a40) a23
              · have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e71) a23) (nq (Ne.symm e7) a2)
                have a34 : col 34 = 0 := fo12 _ (nq (Ne.symm e72) a23) (nq (Ne.symm e8) a2)
                rcases f3 (col 24) with a24 | a24 | a24
                · exact (nq e78 a40) a24
                · have a30 : col 30 = 2 := fo01 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a35 : col 35 = 0 := fo12 _ (nq (Ne.symm e77) a24) (nq (Ne.symm e67) a20)
                  exact em _ (nq (Ne.symm e90) a35) (nq (Ne.symm v4) a10) (nq (Ne.symm e85) a30)
                · have a30 : col 30 = 1 := fo02 _ (nq e83 a31) (nq (Ne.symm e75) a24)
                  have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                  exact em _ (nq (Ne.symm e88) a33) (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
              · have a51 : col 51 = 0 := fo12 _ (nq (Ne.symm v4) a10) (nq (Ne.symm e74) a23)
                have a35 : col 35 = 1 := fo02 _ (nq e90 a51) (nq (Ne.symm e67) a20)
                have a24 : col 24 = 2 := fo01 _ (nq e78 a40) (nq e77 a35)
                have a30 : col 30 = 1 := fo02 _ (nq e85 a51) (nq (Ne.symm e75) a24)
                have a31 : col 31 = 0 := fo12 _ (nq (Ne.symm e83) a30) (nq (Ne.symm e7) a2)
                have a33 : col 33 = 0 := fo12 _ (nq (Ne.symm e38) a10) (nq (Ne.symm e76) a24)
                exact em _ (nq (Ne.symm e88) a33) (nq (Ne.symm e84) a30) (nq (Ne.symm e9) a2)
          · exact (nq e36 a14) a10
      · exact (nq (Ne.symm e6) a2) a28
  exact e98 (s1.symm.trans s4)
