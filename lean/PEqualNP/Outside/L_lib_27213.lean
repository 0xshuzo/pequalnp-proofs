import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27213

private def perm (a b x : Fin 3) : Fin 3 :=
  if x = a then 0 else if x = b then 1 else 2

private theorem perm_inj :
    ∀ a b : Fin 3, a ≠ b → ∀ x y : Fin 3, perm a b x = perm a b y → x = y := by
  decide

private theorem perm_left : ∀ a b : Fin 3, perm a b a = 0 := by
  decide

private theorem perm_right : ∀ a b : Fin 3, a ≠ b → perm a b b = 1 := by
  decide

private theorem peel {α : Type} {P : α → Prop} {a : α} {l : List α}
    (h : ∀ x ∈ a :: l, P x) : P a ∧ ∀ x ∈ l, P x :=
  ⟨h a (List.Mem.head l), fun x hx => h x (List.Mem.tail a hx)⟩

private theorem fc {P : Prop} (x : Fin 3)
    (h0 : x = 0 → P) (h1 : x = 1 → P) (h2 : x = 2 → P) : P :=
  match x with
  | ⟨0, _⟩ => h0 rfl
  | ⟨1, _⟩ => h1 rfl
  | ⟨2, _⟩ => h2 rfl

end PEqualNP.Outside.L_lib_27213

open PEqualNP.Outside.L_lib_27213 in
theorem PEqualNP.Outside.L_lib_27213 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 7), (0, 19), (1, 3), (1, 6), (1, 11), (1, 15), (1, 18), (2, 6), (2, 15), (2, 17), (3, 5), (3, 17), (3, 18), (4, 5), (4, 10), (4, 12), (4, 16), (5, 9), (5, 11), (5, 17), (6, 15), (7, 10), (7, 13), (7, 14), (7, 20), (8, 14), (8, 15), (8, 17), (9, 15), (9, 19), (10, 11), (10, 16), (11, 16), (11, 18), (11, 20), (12, 18), (12, 19), (12, 20), (13, 19), (13, 20), (14, 18), (15, 18), (16, 20)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 1) (col0 18) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 7), (0, 19), (1, 3), (1, 6), (1, 11), (1, 15), (1, 18), (2, 6), (2, 15), (2, 17), (3, 5), (3, 17), (3, 18), (4, 5), (4, 10), (4, 12), (4, 16), (5, 9), (5, 11), (5, 17), (6, 15), (7, 10), (7, 13), (7, 14), (7, 20), (8, 14), (8, 15), (8, 17), (9, 15), (9, 19), (10, 11), (10, 16), (11, 16), (11, 18), (11, 20), (12, 18), (12, 19), (12, 20), (13, 19), (13, 20), (14, 18), (15, 18), (16, 20)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 18) h_uv (col0 e.1) (col0 e.2) heq)
  have c1 : col 1 = 0 := perm_left (col0 1) (col0 18)
  have c18 : col 18 = 1 := perm_right (col0 1) (col0 18) h_uv
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e8, h⟩ := peel h
  have ⟨e9, h⟩ := peel h
  have ⟨e10, h⟩ := peel h
  have ⟨e11, h⟩ := peel h
  have ⟨e12, h⟩ := peel h
  have ⟨e13, h⟩ := peel h
  have ⟨e14, h⟩ := peel h
  have ⟨e15, h⟩ := peel h
  have ⟨e16, h⟩ := peel h
  have ⟨e17, h⟩ := peel h
  have ⟨e18, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e20, h⟩ := peel h
  have ⟨e21, h⟩ := peel h
  have ⟨e22, h⟩ := peel h
  have ⟨e23, h⟩ := peel h
  have ⟨e24, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e26, h⟩ := peel h
  have ⟨e27, h⟩ := peel h
  have ⟨e28, h⟩ := peel h
  have ⟨e29, h⟩ := peel h
  have ⟨e30, h⟩ := peel h
  have ⟨e31, h⟩ := peel h
  have ⟨e32, h⟩ := peel h
  have ⟨e33, h⟩ := peel h
  have ⟨e34, h⟩ := peel h
  have ⟨e35, h⟩ := peel h
  have ⟨e36, h⟩ := peel h
  have ⟨e37, h⟩ := peel h
  have ⟨e38, h⟩ := peel h
  have ⟨e39, h⟩ := peel h
  have ⟨e40, h⟩ := peel h
  have ⟨e41, h⟩ := peel h
  have ⟨e42, h⟩ := peel h
  have e43 := (peel h).1
  exact
    fc (col 11)
    (fun c11 => e5 (c1.trans c11.symm))
    (fun c11 => e34 (c11.trans c18.symm))
    (fun c11 =>
      fc (col 15)
      (fun c15 => e6 (c1.trans c15.symm))
      (fun c15 => e42 (c15.trans c18.symm))
      (fun c15 =>
        fc (col 3)
        (fun c3 => e3 (c1.trans c3.symm))
        (fun c3 => e13 (c3.trans c18.symm))
        (fun c3 =>
          fc (col 6)
          (fun c6 => e4 (c1.trans c6.symm))
          (fun c6 =>
            fc (col 2)
            (fun c2 =>
              fc (col 17)
              (fun c17 => e10 (c2.trans c17.symm))
              (fun c17 =>
                fc (col 5)
                (fun c5 =>
                  fc (col 8)
                  (fun c8 =>
                    fc (col 9)
                    (fun c9 => e18 (c5.trans c9.symm))
                    (fun c9 =>
                      fc (col 14)
                      (fun c14 => e26 (c8.trans c14.symm))
                      (fun c14 => e41 (c14.trans c18.symm))
                      (fun c14 =>
                        fc (col 4)
                        (fun c4 => e14 (c4.trans c5.symm))
                        (fun c4 =>
                          fc (col 10)
                          (fun c10 =>
                            fc (col 16) (fun c16 => e32 (c10.trans c16.symm)) (fun c16 => e17 (c4.trans c16.symm)) (fun c16 => e33 (c11.trans c16.symm)))
                          (fun c10 => e15 (c4.trans c10.symm))
                          (fun c10 => e31 (c10.trans c11.symm)))
                        (fun c4 =>
                          fc (col 12)
                          (fun c12 =>
                            fc (col 20)
                            (fun c20 => e38 (c12.trans c20.symm))
                            (fun c20 =>
                              fc (col 16)
                              (fun c16 =>
                                fc (col 10)
                                (fun c10 => e32 (c10.trans c16.symm))
                                (fun c10 =>
                                  fc (col 7)
                                  (fun c7 =>
                                    fc (col 19)
                                    (fun c19 => e37 (c12.trans c19.symm))
                                    (fun c19 => e30 (c9.trans c19.symm))
                                    (fun c19 =>
                                      fc (col 13) (fun c13 => e23 (c7.trans c13.symm)) (fun c13 => e40 (c13.trans c20.symm)) (fun c13 => e39 (c13.trans c19.symm))))
                                  (fun c7 => e22 (c7.trans c10.symm))
                                  (fun c7 => e24 (c7.trans c14.symm)))
                                (fun c10 => e15 (c4.trans c10.symm)))
                              (fun c16 => e43 (c16.trans c20.symm))
                              (fun c16 => e17 (c4.trans c16.symm)))
                            (fun c20 => e35 (c11.trans c20.symm)))
                          (fun c12 => e36 (c12.trans c18.symm))
                          (fun c12 => e16 (c4.trans c12.symm)))))
                    (fun c9 => e29 (c9.trans c15.symm)))
                  (fun c8 => e28 (c8.trans c17.symm))
                  (fun c8 => e27 (c8.trans c15.symm)))
                (fun c5 => e20 (c5.trans c17.symm))
                (fun c5 => e11 (c3.trans c5.symm)))
              (fun c17 => e12 (c3.trans c17.symm)))
            (fun c2 => e8 (c2.trans c6.symm))
            (fun c2 => e9 (c2.trans c15.symm)))
          (fun c6 => e21 (c6.trans c15.symm)))))
