import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27188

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

end PEqualNP.Outside.L_lib_27188

open PEqualNP.Outside.L_lib_27188 in
theorem PEqualNP.Outside.L_lib_27188 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 6), (0, 10), (1, 11), (1, 13), (1, 15), (2, 8), (2, 11), (2, 13), (2, 18), (3, 6), (3, 9), (3, 12), (3, 16), (3, 17), (4, 5), (4, 12), (4, 17), (5, 6), (5, 10), (5, 16), (6, 9), (6, 16), (7, 11), (7, 14), (7, 18), (7, 19), (8, 14), (8, 15), (9, 11), (10, 12), (13, 14), (13, 19), (14, 17), (15, 17), (15, 18), (15, 19)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 3) (col0 6) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 6), (0, 10), (1, 11), (1, 13), (1, 15), (2, 8), (2, 11), (2, 13), (2, 18), (3, 6), (3, 9), (3, 12), (3, 16), (3, 17), (4, 5), (4, 12), (4, 17), (5, 6), (5, 10), (5, 16), (6, 9), (6, 16), (7, 11), (7, 14), (7, 18), (7, 19), (8, 14), (8, 15), (9, 11), (10, 12), (13, 14), (13, 19), (14, 17), (15, 17), (15, 18), (15, 19)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 6) h_uv (col0 e.1) (col0 e.2) heq)
  have c3 : col 3 = 0 := perm_left (col0 3) (col0 6)
  have c6 : col 6 = 1 := perm_right (col0 3) (col0 6) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e11, h⟩ := peel h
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
  have ⟨e24, h⟩ := peel h
  have ⟨e25, h⟩ := peel h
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
  have e36 := (peel h).1
  exact
    fc (col 0)
    (fun c0 => e0 (c0.trans c3.symm))
    (fun c0 => e1 (c0.trans c6.symm))
    (fun c0 =>
      fc (col 9)
      (fun c9 => e11 (c3.trans c9.symm))
      (fun c9 => e21 (c6.trans c9.symm))
      (fun c9 =>
        fc (col 16)
        (fun c16 => e13 (c3.trans c16.symm))
        (fun c16 => e22 (c6.trans c16.symm))
        (fun c16 =>
          fc (col 5)
          (fun c5 =>
            fc (col 10)
            (fun c10 => e19 (c5.trans c10.symm))
            (fun c10 =>
              fc (col 12)
              (fun c12 => e12 (c3.trans c12.symm))
              (fun c12 => e30 (c10.trans c12.symm))
              (fun c12 =>
                fc (col 4)
                (fun c4 => e15 (c4.trans c5.symm))
                (fun c4 =>
                  fc (col 17)
                  (fun c17 => e14 (c3.trans c17.symm))
                  (fun c17 => e17 (c4.trans c17.symm))
                  (fun c17 =>
                    fc (col 15)
                    (fun c15 =>
                      fc (col 11)
                      (fun c11 =>
                        fc (col 1)
                        (fun c1 => e3 (c1.trans c11.symm))
                        (fun c1 =>
                          fc (col 2)
                          (fun c2 => e7 (c2.trans c11.symm))
                          (fun c2 =>
                            fc (col 8)
                            (fun c8 => e28 (c8.trans c15.symm))
                            (fun c8 => e6 (c2.trans c8.symm))
                            (fun c8 =>
                              fc (col 18)
                              (fun c18 => e35 (c15.trans c18.symm))
                              (fun c18 => e9 (c2.trans c18.symm))
                              (fun c18 =>
                                fc (col 7)
                                (fun c7 => e23 (c7.trans c11.symm))
                                (fun c7 =>
                                  fc (col 14)
                                  (fun c14 =>
                                    fc (col 13)
                                    (fun c13 => e31 (c13.trans c14.symm))
                                    (fun c13 => e4 (c1.trans c13.symm))
                                    (fun c13 =>
                                      fc (col 19) (fun c19 => e36 (c15.trans c19.symm)) (fun c19 => e26 (c7.trans c19.symm)) (fun c19 => e32 (c13.trans c19.symm))))
                                  (fun c14 => e24 (c7.trans c14.symm))
                                  (fun c14 => e27 (c8.trans c14.symm)))
                                (fun c7 => e25 (c7.trans c18.symm)))))
                          (fun c2 =>
                            fc (col 13)
                            (fun c13 =>
                              fc (col 14)
                              (fun c14 => e31 (c13.trans c14.symm))
                              (fun c14 =>
                                fc (col 8) (fun c8 => e28 (c8.trans c15.symm)) (fun c8 => e27 (c8.trans c14.symm)) (fun c8 => e6 (c2.trans c8.symm)))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c13 => e4 (c1.trans c13.symm))
                            (fun c13 => e8 (c2.trans c13.symm))))
                        (fun c1 =>
                          fc (col 2)
                          (fun c2 => e7 (c2.trans c11.symm))
                          (fun c2 =>
                            fc (col 13)
                            (fun c13 =>
                              fc (col 14)
                              (fun c14 => e31 (c13.trans c14.symm))
                              (fun c14 =>
                                fc (col 8)
                                (fun c8 => e28 (c8.trans c15.symm))
                                (fun c8 => e6 (c2.trans c8.symm))
                                (fun c8 =>
                                  fc (col 7)
                                  (fun c7 => e23 (c7.trans c11.symm))
                                  (fun c7 => e24 (c7.trans c14.symm))
                                  (fun c7 =>
                                    fc (col 18) (fun c18 => e35 (c15.trans c18.symm)) (fun c18 => e9 (c2.trans c18.symm)) (fun c18 => e25 (c7.trans c18.symm)))))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c13 => e8 (c2.trans c13.symm))
                            (fun c13 => e4 (c1.trans c13.symm)))
                          (fun c2 =>
                            fc (col 8)
                            (fun c8 => e28 (c8.trans c15.symm))
                            (fun c8 =>
                              fc (col 14)
                              (fun c14 =>
                                fc (col 13)
                                (fun c13 => e31 (c13.trans c14.symm))
                                (fun c13 =>
                                  fc (col 18)
                                  (fun c18 => e35 (c15.trans c18.symm))
                                  (fun c18 =>
                                    fc (col 7)
                                    (fun c7 => e23 (c7.trans c11.symm))
                                    (fun c7 => e25 (c7.trans c18.symm))
                                    (fun c7 =>
                                      fc (col 19) (fun c19 => e36 (c15.trans c19.symm)) (fun c19 => e32 (c13.trans c19.symm)) (fun c19 => e26 (c7.trans c19.symm))))
                                  (fun c18 => e9 (c2.trans c18.symm)))
                                (fun c13 => e4 (c1.trans c13.symm)))
                              (fun c14 => e27 (c8.trans c14.symm))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c8 => e6 (c2.trans c8.symm)))))
                      (fun c11 =>
                        fc (col 1)
                        (fun c1 => e5 (c1.trans c15.symm))
                        (fun c1 => e3 (c1.trans c11.symm))
                        (fun c1 =>
                          fc (col 2)
                          (fun c2 =>
                            fc (col 13)
                            (fun c13 => e8 (c2.trans c13.symm))
                            (fun c13 =>
                              fc (col 14)
                              (fun c14 =>
                                fc (col 7)
                                (fun c7 => e24 (c7.trans c14.symm))
                                (fun c7 => e23 (c7.trans c11.symm))
                                (fun c7 =>
                                  fc (col 19) (fun c19 => e36 (c15.trans c19.symm)) (fun c19 => e32 (c13.trans c19.symm)) (fun c19 => e26 (c7.trans c19.symm))))
                              (fun c14 => e31 (c13.trans c14.symm))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c13 => e4 (c1.trans c13.symm)))
                          (fun c2 => e7 (c2.trans c11.symm))
                          (fun c2 =>
                            fc (col 8)
                            (fun c8 => e28 (c8.trans c15.symm))
                            (fun c8 =>
                              fc (col 14)
                              (fun c14 =>
                                fc (col 13)
                                (fun c13 => e31 (c13.trans c14.symm))
                                (fun c13 =>
                                  fc (col 7)
                                  (fun c7 => e24 (c7.trans c14.symm))
                                  (fun c7 => e23 (c7.trans c11.symm))
                                  (fun c7 =>
                                    fc (col 19) (fun c19 => e36 (c15.trans c19.symm)) (fun c19 => e32 (c13.trans c19.symm)) (fun c19 => e26 (c7.trans c19.symm))))
                                (fun c13 => e4 (c1.trans c13.symm)))
                              (fun c14 => e27 (c8.trans c14.symm))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c8 => e6 (c2.trans c8.symm)))))
                      (fun c11 => e29 (c9.trans c11.symm)))
                    (fun c15 =>
                      fc (col 11)
                      (fun c11 =>
                        fc (col 1)
                        (fun c1 => e3 (c1.trans c11.symm))
                        (fun c1 => e5 (c1.trans c15.symm))
                        (fun c1 =>
                          fc (col 2)
                          (fun c2 => e7 (c2.trans c11.symm))
                          (fun c2 =>
                            fc (col 13)
                            (fun c13 =>
                              fc (col 14)
                              (fun c14 => e31 (c13.trans c14.symm))
                              (fun c14 =>
                                fc (col 7)
                                (fun c7 => e23 (c7.trans c11.symm))
                                (fun c7 => e24 (c7.trans c14.symm))
                                (fun c7 =>
                                  fc (col 19) (fun c19 => e32 (c13.trans c19.symm)) (fun c19 => e36 (c15.trans c19.symm)) (fun c19 => e26 (c7.trans c19.symm))))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c13 => e8 (c2.trans c13.symm))
                            (fun c13 => e4 (c1.trans c13.symm)))
                          (fun c2 =>
                            fc (col 8)
                            (fun c8 =>
                              fc (col 14)
                              (fun c14 => e27 (c8.trans c14.symm))
                              (fun c14 =>
                                fc (col 13)
                                (fun c13 =>
                                  fc (col 7)
                                  (fun c7 => e23 (c7.trans c11.symm))
                                  (fun c7 => e24 (c7.trans c14.symm))
                                  (fun c7 =>
                                    fc (col 19) (fun c19 => e32 (c13.trans c19.symm)) (fun c19 => e36 (c15.trans c19.symm)) (fun c19 => e26 (c7.trans c19.symm))))
                                (fun c13 => e31 (c13.trans c14.symm))
                                (fun c13 => e4 (c1.trans c13.symm)))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c8 => e28 (c8.trans c15.symm))
                            (fun c8 => e6 (c2.trans c8.symm)))))
                      (fun c11 =>
                        fc (col 1)
                        (fun c1 =>
                          fc (col 2)
                          (fun c2 =>
                            fc (col 8)
                            (fun c8 => e6 (c2.trans c8.symm))
                            (fun c8 => e28 (c8.trans c15.symm))
                            (fun c8 =>
                              fc (col 18)
                              (fun c18 => e9 (c2.trans c18.symm))
                              (fun c18 => e35 (c15.trans c18.symm))
                              (fun c18 =>
                                fc (col 7)
                                (fun c7 =>
                                  fc (col 14)
                                  (fun c14 => e24 (c7.trans c14.symm))
                                  (fun c14 =>
                                    fc (col 13)
                                    (fun c13 => e4 (c1.trans c13.symm))
                                    (fun c13 => e31 (c13.trans c14.symm))
                                    (fun c13 =>
                                      fc (col 19) (fun c19 => e26 (c7.trans c19.symm)) (fun c19 => e36 (c15.trans c19.symm)) (fun c19 => e32 (c13.trans c19.symm))))
                                  (fun c14 => e27 (c8.trans c14.symm)))
                                (fun c7 => e23 (c7.trans c11.symm))
                                (fun c7 => e25 (c7.trans c18.symm)))))
                          (fun c2 => e7 (c2.trans c11.symm))
                          (fun c2 =>
                            fc (col 13)
                            (fun c13 => e4 (c1.trans c13.symm))
                            (fun c13 =>
                              fc (col 14)
                              (fun c14 =>
                                fc (col 8) (fun c8 => e27 (c8.trans c14.symm)) (fun c8 => e28 (c8.trans c15.symm)) (fun c8 => e6 (c2.trans c8.symm)))
                              (fun c14 => e31 (c13.trans c14.symm))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c13 => e8 (c2.trans c13.symm))))
                        (fun c1 => e3 (c1.trans c11.symm))
                        (fun c1 =>
                          fc (col 2)
                          (fun c2 =>
                            fc (col 13)
                            (fun c13 => e8 (c2.trans c13.symm))
                            (fun c13 =>
                              fc (col 14)
                              (fun c14 =>
                                fc (col 8)
                                (fun c8 => e6 (c2.trans c8.symm))
                                (fun c8 => e28 (c8.trans c15.symm))
                                (fun c8 =>
                                  fc (col 7)
                                  (fun c7 => e24 (c7.trans c14.symm))
                                  (fun c7 => e23 (c7.trans c11.symm))
                                  (fun c7 =>
                                    fc (col 18) (fun c18 => e9 (c2.trans c18.symm)) (fun c18 => e35 (c15.trans c18.symm)) (fun c18 => e25 (c7.trans c18.symm)))))
                              (fun c14 => e31 (c13.trans c14.symm))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c13 => e4 (c1.trans c13.symm)))
                          (fun c2 => e7 (c2.trans c11.symm))
                          (fun c2 =>
                            fc (col 8)
                            (fun c8 =>
                              fc (col 14)
                              (fun c14 => e27 (c8.trans c14.symm))
                              (fun c14 =>
                                fc (col 13)
                                (fun c13 =>
                                  fc (col 18)
                                  (fun c18 =>
                                    fc (col 7)
                                    (fun c7 => e25 (c7.trans c18.symm))
                                    (fun c7 => e23 (c7.trans c11.symm))
                                    (fun c7 =>
                                      fc (col 19) (fun c19 => e32 (c13.trans c19.symm)) (fun c19 => e36 (c15.trans c19.symm)) (fun c19 => e26 (c7.trans c19.symm))))
                                  (fun c18 => e35 (c15.trans c18.symm))
                                  (fun c18 => e9 (c2.trans c18.symm)))
                                (fun c13 => e31 (c13.trans c14.symm))
                                (fun c13 => e4 (c1.trans c13.symm)))
                              (fun c14 => e33 (c14.trans c17.symm)))
                            (fun c8 => e28 (c8.trans c15.symm))
                            (fun c8 => e6 (c2.trans c8.symm)))))
                      (fun c11 => e29 (c9.trans c11.symm)))
                    (fun c15 => e34 (c15.trans c17.symm))))
                (fun c4 => e16 (c4.trans c12.symm))))
            (fun c10 => e2 (c0.trans c10.symm)))
          (fun c5 => e18 (c5.trans c6.symm))
          (fun c5 => e20 (c5.trans c16.symm)))))
