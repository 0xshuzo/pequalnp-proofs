import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27199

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

end PEqualNP.Outside.L_lib_27199

open PEqualNP.Outside.L_lib_27199 in
theorem PEqualNP.Outside.L_lib_27199 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 13), (0, 15), (0, 16), (0, 18), (1, 3), (1, 8), (1, 13), (1, 15), (1, 18), (1, 19), (2, 5), (2, 10), (2, 13), (2, 16), (3, 10), (3, 16), (4, 5), (4, 10), (4, 11), (5, 6), (5, 7), (5, 9), (5, 12), (5, 14), (5, 15), (5, 19), (6, 11), (6, 17), (7, 8), (7, 13), (7, 16), (8, 10), (8, 12), (9, 10), (9, 18), (10, 17), (10, 19), (11, 16), (11, 18), (12, 17), (13, 17), (14, 16), (14, 18), (17, 18)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 2) (col0 5) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 13), (0, 15), (0, 16), (0, 18), (1, 3), (1, 8), (1, 13), (1, 15), (1, 18), (1, 19), (2, 5), (2, 10), (2, 13), (2, 16), (3, 10), (3, 16), (4, 5), (4, 10), (4, 11), (5, 6), (5, 7), (5, 9), (5, 12), (5, 14), (5, 15), (5, 19), (6, 11), (6, 17), (7, 8), (7, 13), (7, 16), (8, 10), (8, 12), (9, 10), (9, 18), (10, 17), (10, 19), (11, 16), (11, 18), (12, 17), (13, 17), (14, 16), (14, 18), (17, 18)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 5) h_uv (col0 e.1) (col0 e.2) heq)
  have c2 : col 2 = 0 := perm_left (col0 2) (col0 5)
  have c5 : col 5 = 1 := perm_right (col0 2) (col0 5) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨e8, h⟩ := peel h
  have ⟨e9, h⟩ := peel h
  have ⟨e10, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e12, h⟩ := peel h
  have ⟨e13, h⟩ := peel h
  have ⟨e14, h⟩ := peel h
  have ⟨e15, h⟩ := peel h
  have ⟨e16, h⟩ := peel h
  have ⟨e17, h⟩ := peel h
  have ⟨e18, h⟩ := peel h
  have ⟨e19, h⟩ := peel h
  have ⟨e20, h⟩ := peel h
  have ⟨e21, h⟩ := peel h
  have ⟨e22, h⟩ := peel h
  have ⟨e23, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e25, h⟩ := peel h
  have ⟨e26, h⟩ := peel h
  have ⟨e27, h⟩ := peel h
  have ⟨e28, h⟩ := peel h
  have ⟨e29, h⟩ := peel h
  have ⟨e30, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have e44 := (peel h).1
  exact
    fc (col 10)
    (fun c10 => e12 (c2.trans c10.symm))
    (fun c10 =>
      fc (col 4)
      (fun c4 =>
        fc (col 9)
        (fun c9 =>
          fc (col 19)
          (fun c19 =>
            fc (col 1)
            (fun c1 => e10 (c1.trans c19.symm))
            (fun c1 =>
              fc (col 18)
              (fun c18 => e35 (c9.trans c18.symm))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 =>
                fc (col 0)
                (fun c0 => e0 (c0.trans c4.symm))
                (fun c0 =>
                  fc (col 13)
                  (fun c13 => e13 (c2.trans c13.symm))
                  (fun c13 => e1 (c0.trans c13.symm))
                  (fun c13 =>
                    fc (col 17)
                    (fun c17 =>
                      fc (col 16)
                      (fun c16 => e14 (c2.trans c16.symm))
                      (fun c16 => e3 (c0.trans c16.symm))
                      (fun c16 =>
                        fc (col 7)
                        (fun c7 =>
                          fc (col 8)
                          (fun c8 => e29 (c7.trans c8.symm))
                          (fun c8 => e6 (c1.trans c8.symm))
                          (fun c8 =>
                            fc (col 12) (fun c12 => e40 (c12.trans c17.symm)) (fun c12 => e23 (c5.trans c12.symm)) (fun c12 => e33 (c8.trans c12.symm))))
                        (fun c7 => e21 (c5.trans c7.symm))
                        (fun c7 => e30 (c7.trans c13.symm))))
                    (fun c17 => e36 (c10.trans c17.symm))
                    (fun c17 => e41 (c13.trans c17.symm))))
                (fun c0 => e4 (c0.trans c18.symm))))
            (fun c1 =>
              fc (col 18)
              (fun c18 => e35 (c9.trans c18.symm))
              (fun c18 =>
                fc (col 0)
                (fun c0 => e0 (c0.trans c4.symm))
                (fun c0 => e4 (c0.trans c18.symm))
                (fun c0 =>
                  fc (col 13)
                  (fun c13 => e13 (c2.trans c13.symm))
                  (fun c13 =>
                    fc (col 15)
                    (fun c15 =>
                      fc (col 16)
                      (fun c16 => e14 (c2.trans c16.symm))
                      (fun c16 =>
                        fc (col 11)
                        (fun c11 => e19 (c4.trans c11.symm))
                        (fun c11 => e38 (c11.trans c16.symm))
                        (fun c11 =>
                          fc (col 3)
                          (fun c3 =>
                            fc (col 8)
                            (fun c8 =>
                              fc (col 7)
                              (fun c7 => e29 (c7.trans c8.symm))
                              (fun c7 => e21 (c5.trans c7.symm))
                              (fun c7 =>
                                fc (col 6)
                                (fun c6 =>
                                  fc (col 17)
                                  (fun c17 => e28 (c6.trans c17.symm))
                                  (fun c17 => e36 (c10.trans c17.symm))
                                  (fun c17 =>
                                    fc (col 12) (fun c12 => e33 (c8.trans c12.symm)) (fun c12 => e23 (c5.trans c12.symm)) (fun c12 => e40 (c12.trans c17.symm))))
                                (fun c6 => e20 (c5.trans c6.symm))
                                (fun c6 => e27 (c6.trans c11.symm))))
                            (fun c8 => e32 (c8.trans c10.symm))
                            (fun c8 => e6 (c1.trans c8.symm)))
                          (fun c3 => e15 (c3.trans c10.symm))
                          (fun c3 => e5 (c1.trans c3.symm))))
                      (fun c16 => e3 (c0.trans c16.symm)))
                    (fun c15 => e25 (c5.trans c15.symm))
                    (fun c15 => e2 (c0.trans c15.symm)))
                  (fun c13 => e1 (c0.trans c13.symm))))
              (fun c18 => e9 (c1.trans c18.symm))))
          (fun c19 => e26 (c5.trans c19.symm))
          (fun c19 =>
            fc (col 1)
            (fun c1 =>
              fc (col 8)
              (fun c8 => e6 (c1.trans c8.symm))
              (fun c8 => e32 (c8.trans c10.symm))
              (fun c8 =>
                fc (col 7)
                (fun c7 =>
                  fc (col 3)
                  (fun c3 => e5 (c1.trans c3.symm))
                  (fun c3 => e15 (c3.trans c10.symm))
                  (fun c3 =>
                    fc (col 16)
                    (fun c16 => e14 (c2.trans c16.symm))
                    (fun c16 =>
                      fc (col 0)
                      (fun c0 => e0 (c0.trans c4.symm))
                      (fun c0 => e3 (c0.trans c16.symm))
                      (fun c0 =>
                        fc (col 15) (fun c15 => e8 (c1.trans c15.symm)) (fun c15 => e25 (c5.trans c15.symm)) (fun c15 => e2 (c0.trans c15.symm))))
                    (fun c16 => e16 (c3.trans c16.symm))))
                (fun c7 => e21 (c5.trans c7.symm))
                (fun c7 => e29 (c7.trans c8.symm))))
            (fun c1 =>
              fc (col 18)
              (fun c18 => e35 (c9.trans c18.symm))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 =>
                fc (col 0)
                (fun c0 => e0 (c0.trans c4.symm))
                (fun c0 =>
                  fc (col 13)
                  (fun c13 => e13 (c2.trans c13.symm))
                  (fun c13 => e1 (c0.trans c13.symm))
                  (fun c13 =>
                    fc (col 17)
                    (fun c17 =>
                      fc (col 16)
                      (fun c16 => e14 (c2.trans c16.symm))
                      (fun c16 => e3 (c0.trans c16.symm))
                      (fun c16 =>
                        fc (col 7)
                        (fun c7 =>
                          fc (col 8)
                          (fun c8 => e29 (c7.trans c8.symm))
                          (fun c8 => e6 (c1.trans c8.symm))
                          (fun c8 =>
                            fc (col 12) (fun c12 => e40 (c12.trans c17.symm)) (fun c12 => e23 (c5.trans c12.symm)) (fun c12 => e33 (c8.trans c12.symm))))
                        (fun c7 => e21 (c5.trans c7.symm))
                        (fun c7 => e30 (c7.trans c13.symm))))
                    (fun c17 => e36 (c10.trans c17.symm))
                    (fun c17 => e41 (c13.trans c17.symm))))
                (fun c0 => e4 (c0.trans c18.symm))))
            (fun c1 => e10 (c1.trans c19.symm))))
        (fun c9 => e22 (c5.trans c9.symm))
        (fun c9 =>
          fc (col 19)
          (fun c19 =>
            fc (col 1)
            (fun c1 => e10 (c1.trans c19.symm))
            (fun c1 =>
              fc (col 18)
              (fun c18 =>
                fc (col 13)
                (fun c13 => e13 (c2.trans c13.symm))
                (fun c13 => e7 (c1.trans c13.symm))
                (fun c13 =>
                  fc (col 17) (fun c17 => e44 (c17.trans c18.symm)) (fun c17 => e36 (c10.trans c17.symm)) (fun c17 => e41 (c13.trans c17.symm))))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 => e35 (c9.trans c18.symm)))
            (fun c1 =>
              fc (col 13)
              (fun c13 => e13 (c2.trans c13.symm))
              (fun c13 =>
                fc (col 0)
                (fun c0 => e0 (c0.trans c4.symm))
                (fun c0 => e1 (c0.trans c13.symm))
                (fun c0 =>
                  fc (col 15)
                  (fun c15 =>
                    fc (col 16)
                    (fun c16 => e14 (c2.trans c16.symm))
                    (fun c16 =>
                      fc (col 3)
                      (fun c3 =>
                        fc (col 8)
                        (fun c8 =>
                          fc (col 7)
                          (fun c7 => e29 (c7.trans c8.symm))
                          (fun c7 => e21 (c5.trans c7.symm))
                          (fun c7 =>
                            fc (col 11)
                            (fun c11 => e19 (c4.trans c11.symm))
                            (fun c11 => e38 (c11.trans c16.symm))
                            (fun c11 =>
                              fc (col 6)
                              (fun c6 =>
                                fc (col 17)
                                (fun c17 => e28 (c6.trans c17.symm))
                                (fun c17 => e36 (c10.trans c17.symm))
                                (fun c17 =>
                                  fc (col 12) (fun c12 => e33 (c8.trans c12.symm)) (fun c12 => e23 (c5.trans c12.symm)) (fun c12 => e40 (c12.trans c17.symm))))
                              (fun c6 => e20 (c5.trans c6.symm))
                              (fun c6 => e27 (c6.trans c11.symm)))))
                        (fun c8 => e32 (c8.trans c10.symm))
                        (fun c8 => e6 (c1.trans c8.symm)))
                      (fun c3 => e15 (c3.trans c10.symm))
                      (fun c3 => e5 (c1.trans c3.symm)))
                    (fun c16 => e3 (c0.trans c16.symm)))
                  (fun c15 => e25 (c5.trans c15.symm))
                  (fun c15 => e2 (c0.trans c15.symm))))
              (fun c13 => e7 (c1.trans c13.symm))))
          (fun c19 => e26 (c5.trans c19.symm))
          (fun c19 =>
            fc (col 1)
            (fun c1 =>
              fc (col 18)
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 =>
                fc (col 0)
                (fun c0 => e0 (c0.trans c4.symm))
                (fun c0 => e4 (c0.trans c18.symm))
                (fun c0 =>
                  fc (col 15) (fun c15 => e8 (c1.trans c15.symm)) (fun c15 => e25 (c5.trans c15.symm)) (fun c15 => e2 (c0.trans c15.symm))))
              (fun c18 => e35 (c9.trans c18.symm)))
            (fun c1 =>
              fc (col 18)
              (fun c18 =>
                fc (col 13)
                (fun c13 => e13 (c2.trans c13.symm))
                (fun c13 => e7 (c1.trans c13.symm))
                (fun c13 =>
                  fc (col 17) (fun c17 => e44 (c17.trans c18.symm)) (fun c17 => e36 (c10.trans c17.symm)) (fun c17 => e41 (c13.trans c17.symm))))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 => e35 (c9.trans c18.symm)))
            (fun c1 => e10 (c1.trans c19.symm)))))
      (fun c4 => e17 (c4.trans c5.symm))
      (fun c4 =>
        fc (col 9)
        (fun c9 =>
          fc (col 19)
          (fun c19 =>
            fc (col 1)
            (fun c1 => e10 (c1.trans c19.symm))
            (fun c1 =>
              fc (col 18)
              (fun c18 => e35 (c9.trans c18.symm))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 =>
                fc (col 13)
                (fun c13 => e13 (c2.trans c13.symm))
                (fun c13 => e7 (c1.trans c13.symm))
                (fun c13 =>
                  fc (col 17)
                  (fun c17 =>
                    fc (col 7)
                    (fun c7 =>
                      fc (col 8)
                      (fun c8 => e29 (c7.trans c8.symm))
                      (fun c8 => e6 (c1.trans c8.symm))
                      (fun c8 =>
                        fc (col 12) (fun c12 => e40 (c12.trans c17.symm)) (fun c12 => e23 (c5.trans c12.symm)) (fun c12 => e33 (c8.trans c12.symm))))
                    (fun c7 => e21 (c5.trans c7.symm))
                    (fun c7 => e30 (c7.trans c13.symm)))
                  (fun c17 => e36 (c10.trans c17.symm))
                  (fun c17 => e41 (c13.trans c17.symm)))))
            (fun c1 =>
              fc (col 18)
              (fun c18 => e35 (c9.trans c18.symm))
              (fun c18 =>
                fc (col 0)
                (fun c0 =>
                  fc (col 15) (fun c15 => e2 (c0.trans c15.symm)) (fun c15 => e25 (c5.trans c15.symm)) (fun c15 => e8 (c1.trans c15.symm)))
                (fun c0 => e4 (c0.trans c18.symm))
                (fun c0 => e0 (c0.trans c4.symm)))
              (fun c18 => e9 (c1.trans c18.symm))))
          (fun c19 => e26 (c5.trans c19.symm))
          (fun c19 =>
            fc (col 1)
            (fun c1 =>
              fc (col 8)
              (fun c8 => e6 (c1.trans c8.symm))
              (fun c8 => e32 (c8.trans c10.symm))
              (fun c8 =>
                fc (col 7)
                (fun c7 =>
                  fc (col 3)
                  (fun c3 => e5 (c1.trans c3.symm))
                  (fun c3 => e15 (c3.trans c10.symm))
                  (fun c3 =>
                    fc (col 16)
                    (fun c16 => e14 (c2.trans c16.symm))
                    (fun c16 =>
                      fc (col 0)
                      (fun c0 =>
                        fc (col 15)
                        (fun c15 => e2 (c0.trans c15.symm))
                        (fun c15 => e25 (c5.trans c15.symm))
                        (fun c15 =>
                          fc (col 11)
                          (fun c11 =>
                            fc (col 6)
                            (fun c6 => e27 (c6.trans c11.symm))
                            (fun c6 => e20 (c5.trans c6.symm))
                            (fun c6 =>
                              fc (col 17)
                              (fun c17 =>
                                fc (col 12) (fun c12 => e40 (c12.trans c17.symm)) (fun c12 => e23 (c5.trans c12.symm)) (fun c12 => e33 (c8.trans c12.symm)))
                              (fun c17 => e36 (c10.trans c17.symm))
                              (fun c17 => e28 (c6.trans c17.symm))))
                          (fun c11 => e38 (c11.trans c16.symm))
                          (fun c11 => e19 (c4.trans c11.symm))))
                      (fun c0 => e3 (c0.trans c16.symm))
                      (fun c0 => e0 (c0.trans c4.symm)))
                    (fun c16 => e16 (c3.trans c16.symm))))
                (fun c7 => e21 (c5.trans c7.symm))
                (fun c7 => e29 (c7.trans c8.symm))))
            (fun c1 =>
              fc (col 18)
              (fun c18 => e35 (c9.trans c18.symm))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 =>
                fc (col 13)
                (fun c13 => e13 (c2.trans c13.symm))
                (fun c13 => e7 (c1.trans c13.symm))
                (fun c13 =>
                  fc (col 17)
                  (fun c17 =>
                    fc (col 7)
                    (fun c7 =>
                      fc (col 8)
                      (fun c8 => e29 (c7.trans c8.symm))
                      (fun c8 => e6 (c1.trans c8.symm))
                      (fun c8 =>
                        fc (col 12) (fun c12 => e40 (c12.trans c17.symm)) (fun c12 => e23 (c5.trans c12.symm)) (fun c12 => e33 (c8.trans c12.symm))))
                    (fun c7 => e21 (c5.trans c7.symm))
                    (fun c7 => e30 (c7.trans c13.symm)))
                  (fun c17 => e36 (c10.trans c17.symm))
                  (fun c17 => e41 (c13.trans c17.symm)))))
            (fun c1 => e10 (c1.trans c19.symm))))
        (fun c9 => e22 (c5.trans c9.symm))
        (fun c9 =>
          fc (col 19)
          (fun c19 =>
            fc (col 1)
            (fun c1 => e10 (c1.trans c19.symm))
            (fun c1 =>
              fc (col 18)
              (fun c18 =>
                fc (col 0)
                (fun c0 => e4 (c0.trans c18.symm))
                (fun c0 =>
                  fc (col 13)
                  (fun c13 => e13 (c2.trans c13.symm))
                  (fun c13 => e1 (c0.trans c13.symm))
                  (fun c13 =>
                    fc (col 17) (fun c17 => e44 (c17.trans c18.symm)) (fun c17 => e36 (c10.trans c17.symm)) (fun c17 => e41 (c13.trans c17.symm))))
                (fun c0 => e0 (c0.trans c4.symm)))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 => e35 (c9.trans c18.symm)))
            (fun c1 =>
              fc (col 13)
              (fun c13 => e13 (c2.trans c13.symm))
              (fun c13 =>
                fc (col 0)
                (fun c0 =>
                  fc (col 15) (fun c15 => e2 (c0.trans c15.symm)) (fun c15 => e25 (c5.trans c15.symm)) (fun c15 => e8 (c1.trans c15.symm)))
                (fun c0 => e1 (c0.trans c13.symm))
                (fun c0 => e0 (c0.trans c4.symm)))
              (fun c13 => e7 (c1.trans c13.symm))))
          (fun c19 => e26 (c5.trans c19.symm))
          (fun c19 =>
            fc (col 1)
            (fun c1 =>
              fc (col 18)
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 =>
                fc (col 0)
                (fun c0 =>
                  fc (col 15)
                  (fun c15 => e2 (c0.trans c15.symm))
                  (fun c15 => e25 (c5.trans c15.symm))
                  (fun c15 =>
                    fc (col 8)
                    (fun c8 => e6 (c1.trans c8.symm))
                    (fun c8 => e32 (c8.trans c10.symm))
                    (fun c8 =>
                      fc (col 7)
                      (fun c7 =>
                        fc (col 11)
                        (fun c11 =>
                          fc (col 3)
                          (fun c3 => e5 (c1.trans c3.symm))
                          (fun c3 => e15 (c3.trans c10.symm))
                          (fun c3 =>
                            fc (col 16)
                            (fun c16 => e3 (c0.trans c16.symm))
                            (fun c16 =>
                              fc (col 6)
                              (fun c6 => e27 (c6.trans c11.symm))
                              (fun c6 => e20 (c5.trans c6.symm))
                              (fun c6 =>
                                fc (col 17)
                                (fun c17 =>
                                  fc (col 12) (fun c12 => e40 (c12.trans c17.symm)) (fun c12 => e23 (c5.trans c12.symm)) (fun c12 => e33 (c8.trans c12.symm)))
                                (fun c17 => e36 (c10.trans c17.symm))
                                (fun c17 => e28 (c6.trans c17.symm))))
                            (fun c16 => e16 (c3.trans c16.symm))))
                        (fun c11 => e39 (c11.trans c18.symm))
                        (fun c11 => e19 (c4.trans c11.symm)))
                      (fun c7 => e21 (c5.trans c7.symm))
                      (fun c7 => e29 (c7.trans c8.symm)))))
                (fun c0 => e4 (c0.trans c18.symm))
                (fun c0 => e0 (c0.trans c4.symm)))
              (fun c18 => e35 (c9.trans c18.symm)))
            (fun c1 =>
              fc (col 18)
              (fun c18 =>
                fc (col 0)
                (fun c0 => e4 (c0.trans c18.symm))
                (fun c0 =>
                  fc (col 13)
                  (fun c13 => e13 (c2.trans c13.symm))
                  (fun c13 => e1 (c0.trans c13.symm))
                  (fun c13 =>
                    fc (col 17) (fun c17 => e44 (c17.trans c18.symm)) (fun c17 => e36 (c10.trans c17.symm)) (fun c17 => e41 (c13.trans c17.symm))))
                (fun c0 => e0 (c0.trans c4.symm)))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 => e35 (c9.trans c18.symm)))
            (fun c1 => e10 (c1.trans c19.symm))))))
    (fun c10 =>
      fc (col 4)
      (fun c4 =>
        fc (col 9)
        (fun c9 =>
          fc (col 19)
          (fun c19 =>
            fc (col 1)
            (fun c1 => e10 (c1.trans c19.symm))
            (fun c1 =>
              fc (col 18)
              (fun c18 => e35 (c9.trans c18.symm))
              (fun c18 => e9 (c1.trans c18.symm))
              (fun c18 =>
                fc (col 0)
                (fun c0 => e0 (c0.trans c4.symm))
                (fun c0 =>
                  fc (col 13)
                  (fun c13 => e13 (c2.trans c13.symm))
                  (fun c13 => e1 (c0.trans c13.symm))
                  (fun c13 =>
                    fc (col 16)
                    (fun c16 => e14 (c2.trans c16.symm))
                    (fun c16 => e3 (c0.trans c16.symm))
                    (fun c16 =>
                      fc (col 7)
                      (fun c7 =>
                        fc (col 8) (fun c8 => e29 (c7.trans c8.symm)) (fun c8 => e6 (c1.trans c8.symm)) (fun c8 => e32 (c8.trans c10.symm)))
                      (fun c7 => e21 (c5.trans c7.symm))
                      (fun c7 => e30 (c7.trans c13.symm)))))
                (fun c0 => e4 (c0.trans c18.symm))))
            (fun c1 =>
              fc (col 18)
              (fun c18 => e35 (c9.trans c18.symm))
              (fun c18 =>
                fc (col 0)
                (fun c0 => e0 (c0.trans c4.symm))
                (fun c0 => e4 (c0.trans c18.symm))
                (fun c0 =>
                  fc (col 13)
                  (fun c13 => e13 (c2.trans c13.symm))
                  (fun c13 =>
                    fc (col 17)
                    (fun c17 =>
                      fc (col 15)
                      (fun c15 =>
                        fc (col 16)
                        (fun c16 => e14 (c2.trans c16.symm))
                        (fun c16 =>
                          fc (col 11)
                          (fun c11 => e19 (c4.trans c11.symm))
                          (fun c11 => e38 (c11.trans c16.symm))
                          (fun c11 =>
                            fc (col 6) (fun c6 => e28 (c6.trans c17.symm)) (fun c6 => e20 (c5.trans c6.symm)) (fun c6 => e27 (c6.trans c11.symm))))
                        (fun c16 => e3 (c0.trans c16.symm)))
                      (fun c15 => e25 (c5.trans c15.symm))
                      (fun c15 => e2 (c0.trans c15.symm)))
                    (fun c17 => e41 (c13.trans c17.symm))
                    (fun c17 => e36 (c10.trans c17.symm)))
                  (fun c13 => e1 (c0.trans c13.symm))))
              (fun c18 => e9 (c1.trans c18.symm))))
          (fun c19 => e26 (c5.trans c19.symm))
          (fun c19 => e37 (c10.trans c19.symm)))
        (fun c9 => e22 (c5.trans c9.symm))
        (fun c9 => e34 (c9.trans c10.symm)))
      (fun c4 => e17 (c4.trans c5.symm))
      (fun c4 => e18 (c4.trans c10.symm)))
