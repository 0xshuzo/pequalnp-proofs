import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27369

set_option synthInstance.maxSize 4096 in
private theorem leftSide :
    ∀ x14 x7 : Fin 3, x7 ≠ x14 →
    ∀ x16 : Fin 3, x7 ≠ x16 → x14 ≠ x16 →
    ∀ x18 : Fin 3, x14 ≠ x18 → x16 ≠ x18 →
    ∀ x19 : Fin 3, x7 ≠ x19 → x14 ≠ x19 →
    ∀ x11 : Fin 3, x7 ≠ x11 → x11 ≠ x16 →
    ∀ x9 : Fin 3, x9 ≠ x11 → x9 ≠ x18 →
    ∀ x8 : Fin 3, x8 ≠ x11 → x8 ≠ x19 →
    ∀ x15 : Fin 3, x8 ≠ x15 → x9 ≠ x15 →
    ∀ x0 : Fin 3, x0 ≠ x18 → x0 ≠ x19 →
    ∀ x3 : Fin 3, x0 ≠ x3 → x3 ≠ x8 →
    ∀ x27 : Fin 3, x0 ≠ x27 → x9 ≠ x27 →
    ∀ x5 : Fin 3, x3 ≠ x5 → x5 ≠ x15 → x5 ≠ x27 → False := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
private theorem rightSide :
    ∀ x28 x23 : Fin 3, x23 ≠ x28 →
    ∀ x30 : Fin 3, x28 ≠ x30 →
    ∀ x11 : Fin 3, x11 ≠ x23 → x11 ≠ x30 →
    ∀ x25 : Fin 3, x11 ≠ x25 →
    ∀ x1 : Fin 3, x1 ≠ x25 → x1 ≠ x28 →
    ∀ x26 : Fin 3, x1 ≠ x26 → x11 ≠ x26 →
    ∀ x2 : Fin 3, x1 ≠ x2 → x2 ≠ x30 →
    ∀ x12 : Fin 3, x12 ≠ x25 → x12 ≠ x28 →
    ∀ x20 : Fin 3, x11 ≠ x20 → x12 ≠ x20 →
    ∀ x4 : Fin 3, x4 ≠ x12 → x4 ≠ x23 →
    ∀ x24 : Fin 3, x4 ≠ x24 → x11 ≠ x24 →
    ∀ x21 : Fin 3, x4 ≠ x21 → x20 ≠ x21 →
    ∀ x10 : Fin 3, x2 ≠ x10 → x10 ≠ x11 →
    ∀ x29 : Fin 3, x21 ≠ x29 → x24 ≠ x29 →
    ∀ x6 : Fin 3, x6 ≠ x10 → x6 ≠ x29 →
    ∀ x17 : Fin 3, x2 ≠ x17 → x6 ≠ x17 → x17 ≠ x26 →
    ∀ x13 : Fin 3, x11 ≠ x13 → x13 ≠ x17 → x13 ≠ x29 →
    ∀ x22 : Fin 3, x6 ≠ x22 → x11 ≠ x22 → x21 ≠ x22 → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_27369

theorem PEqualNP.Outside.L_lib_27369 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 18), (0, 19), (0, 27), (1, 2), (1, 25), (1, 26), (1, 28), (2, 10), (2, 17), (2, 30), (3, 5), (3, 8), (4, 12), (4, 21), (4, 23), (4, 24), (5, 15), (5, 27), (6, 10), (6, 17), (6, 22), (6, 29), (7, 11), (7, 14), (7, 16), (7, 19), (8, 11), (8, 15), (8, 19), (9, 11), (9, 15), (9, 18), (9, 27), (10, 11), (11, 13), (11, 20), (11, 22), (11, 23), (11, 24), (11, 25), (11, 26), (12, 20), (12, 25), (12, 28), (13, 17), (13, 29), (14, 16), (14, 18), (14, 19), (16, 18), (16, 30), (17, 26), (20, 21), (21, 22), (21, 29), (23, 28), (24, 29), (28, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E rfl ⟨col, h⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42,
    h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56,
    h57, h58⟩ := h

  by_cases hl : col 11 = col 16
  · have hn : col 11 ≠ col 30 := hl ▸ h51
    exact L_lib_27369.rightSide (col 28) (col 23) h56 (col 30) h58
      (col 11) h38 hn (col 25) h40 (col 1) h5 h7 (col 26) h6 h41
      (col 2) h4 h10 (col 12) h43 h44 (col 20) h36 h42 (col 4) h13 h15
      (col 24) h16 h39 (col 21) h14 h53 (col 10) h8 h34 (col 29) h55 h57
      (col 6) h19 h22 (col 17) h9 h20 h52 (col 13) h35 h45 h46 (col 22) h21 h37 h54
  · exact L_lib_27369.leftSide (col 14) (col 7) h24 (col 16) h25 h47
      (col 18) h48 h50 (col 19) h26 h49 (col 11) h23 hl (col 9) h30 h32
      (col 8) h27 h29 (col 15) h28 h31 (col 0) h1 h2 (col 3) h0 h12
      (col 27) h3 h33 (col 5) h11 h17 h18
