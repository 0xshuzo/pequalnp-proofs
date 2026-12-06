import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27152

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

end PEqualNP.Outside.L_lib_27152

open PEqualNP.Outside.L_lib_27152 in
theorem PEqualNP.Outside.L_lib_27152 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 4), (0, 7), (0, 16), (1, 3), (1, 13), (1, 15), (2, 5), (2, 8), (2, 11), (3, 6), (3, 8), (3, 11), (3, 12), (4, 6), (4, 8), (4, 14), (5, 13), (5, 14), (5, 16), (6, 9), (6, 10), (7, 9), (7, 13), (7, 14), (7, 15), (8, 9), (10, 12), (10, 14), (10, 16), (11, 13), (12, 15), (15, 16)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 0) (col0 7) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 4), (0, 7), (0, 16), (1, 3), (1, 13), (1, 15), (2, 5), (2, 8), (2, 11), (3, 6), (3, 8), (3, 11), (3, 12), (4, 6), (4, 8), (4, 14), (5, 13), (5, 14), (5, 16), (6, 9), (6, 10), (7, 9), (7, 13), (7, 14), (7, 15), (8, 9), (10, 12), (10, 14), (10, 16), (11, 13), (12, 15), (15, 16)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 7) h_uv (col0 e.1) (col0 e.2) heq)
  have c0 : col 0 = 0 := perm_left (col0 0) (col0 7)
  have c7 : col 7 = 1 := perm_right (col0 0) (col0 7) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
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
  have e32 := (peel h).1
  exact
    fc (col 2)
    (fun c2 => e0 (c0.trans c2.symm))
    (fun c2 =>
      fc (col 4)
      (fun c4 => e1 (c0.trans c4.symm))
      (fun c4 =>
        fc (col 8)
        (fun c8 =>
          fc (col 9)
          (fun c9 => e26 (c8.trans c9.symm))
          (fun c9 => e22 (c7.trans c9.symm))
          (fun c9 =>
            fc (col 6)
            (fun c6 =>
              fc (col 3)
              (fun c3 => e10 (c3.trans c6.symm))
              (fun c3 =>
                fc (col 14)
                (fun c14 =>
                  fc (col 5)
                  (fun c5 => e18 (c5.trans c14.symm))
                  (fun c5 => e7 (c2.trans c5.symm))
                  (fun c5 =>
                    fc (col 13)
                    (fun c13 =>
                      fc (col 11)
                      (fun c11 => e30 (c11.trans c13.symm))
                      (fun c11 => e9 (c2.trans c11.symm))
                      (fun c11 =>
                        fc (col 16)
                        (fun c16 => e3 (c0.trans c16.symm))
                        (fun c16 =>
                          fc (col 10)
                          (fun c10 => e21 (c6.trans c10.symm))
                          (fun c10 => e29 (c10.trans c16.symm))
                          (fun c10 =>
                            fc (col 1)
                            (fun c1 => e5 (c1.trans c13.symm))
                            (fun c1 => e4 (c1.trans c3.symm))
                            (fun c1 =>
                              fc (col 15)
                              (fun c15 =>
                                fc (col 12) (fun c12 => e31 (c12.trans c15.symm)) (fun c12 => e13 (c3.trans c12.symm)) (fun c12 => e27 (c10.trans c12.symm)))
                              (fun c15 => e25 (c7.trans c15.symm))
                              (fun c15 => e6 (c1.trans c15.symm)))))
                        (fun c16 => e19 (c5.trans c16.symm))))
                    (fun c13 => e23 (c7.trans c13.symm))
                    (fun c13 => e17 (c5.trans c13.symm))))
                (fun c14 => e16 (c4.trans c14.symm))
                (fun c14 =>
                  fc (col 5)
                  (fun c5 =>
                    fc (col 10)
                    (fun c10 => e21 (c6.trans c10.symm))
                    (fun c10 =>
                      fc (col 16)
                      (fun c16 => e3 (c0.trans c16.symm))
                      (fun c16 => e29 (c10.trans c16.symm))
                      (fun c16 =>
                        fc (col 13)
                        (fun c13 => e17 (c5.trans c13.symm))
                        (fun c13 => e23 (c7.trans c13.symm))
                        (fun c13 =>
                          fc (col 11)
                          (fun c11 =>
                            fc (col 15)
                            (fun c15 =>
                              fc (col 1) (fun c1 => e6 (c1.trans c15.symm)) (fun c1 => e4 (c1.trans c3.symm)) (fun c1 => e5 (c1.trans c13.symm)))
                            (fun c15 => e25 (c7.trans c15.symm))
                            (fun c15 => e32 (c15.trans c16.symm)))
                          (fun c11 => e9 (c2.trans c11.symm))
                          (fun c11 => e30 (c11.trans c13.symm)))))
                    (fun c10 => e28 (c10.trans c14.symm)))
                  (fun c5 => e7 (c2.trans c5.symm))
                  (fun c5 => e18 (c5.trans c14.symm))))
              (fun c3 =>
                fc (col 11)
                (fun c11 =>
                  fc (col 13)
                  (fun c13 => e30 (c11.trans c13.symm))
                  (fun c13 => e23 (c7.trans c13.symm))
                  (fun c13 =>
                    fc (col 5)
                    (fun c5 =>
                      fc (col 14)
                      (fun c14 => e18 (c5.trans c14.symm))
                      (fun c14 => e16 (c4.trans c14.symm))
                      (fun c14 =>
                        fc (col 10)
                        (fun c10 => e21 (c6.trans c10.symm))
                        (fun c10 =>
                          fc (col 16)
                          (fun c16 => e3 (c0.trans c16.symm))
                          (fun c16 => e29 (c10.trans c16.symm))
                          (fun c16 =>
                            fc (col 15)
                            (fun c15 =>
                              fc (col 12) (fun c12 => e31 (c12.trans c15.symm)) (fun c12 => e27 (c10.trans c12.symm)) (fun c12 => e13 (c3.trans c12.symm)))
                            (fun c15 => e25 (c7.trans c15.symm))
                            (fun c15 => e32 (c15.trans c16.symm))))
                        (fun c10 => e28 (c10.trans c14.symm))))
                    (fun c5 => e7 (c2.trans c5.symm))
                    (fun c5 => e17 (c5.trans c13.symm))))
                (fun c11 => e9 (c2.trans c11.symm))
                (fun c11 => e12 (c3.trans c11.symm))))
            (fun c6 => e14 (c4.trans c6.symm))
            (fun c6 => e20 (c6.trans c9.symm))))
        (fun c8 => e8 (c2.trans c8.symm))
        (fun c8 =>
          fc (col 9)
          (fun c9 =>
            fc (col 6)
            (fun c6 => e20 (c6.trans c9.symm))
            (fun c6 => e14 (c4.trans c6.symm))
            (fun c6 =>
              fc (col 3)
              (fun c3 =>
                fc (col 11)
                (fun c11 => e12 (c3.trans c11.symm))
                (fun c11 => e9 (c2.trans c11.symm))
                (fun c11 =>
                  fc (col 13)
                  (fun c13 =>
                    fc (col 5)
                    (fun c5 => e17 (c5.trans c13.symm))
                    (fun c5 => e7 (c2.trans c5.symm))
                    (fun c5 =>
                      fc (col 14)
                      (fun c14 =>
                        fc (col 10)
                        (fun c10 => e28 (c10.trans c14.symm))
                        (fun c10 =>
                          fc (col 16) (fun c16 => e3 (c0.trans c16.symm)) (fun c16 => e29 (c10.trans c16.symm)) (fun c16 => e19 (c5.trans c16.symm)))
                        (fun c10 => e21 (c6.trans c10.symm)))
                      (fun c14 => e16 (c4.trans c14.symm))
                      (fun c14 => e18 (c5.trans c14.symm))))
                  (fun c13 => e23 (c7.trans c13.symm))
                  (fun c13 => e30 (c11.trans c13.symm))))
              (fun c3 =>
                fc (col 14)
                (fun c14 =>
                  fc (col 5)
                  (fun c5 => e18 (c5.trans c14.symm))
                  (fun c5 => e7 (c2.trans c5.symm))
                  (fun c5 =>
                    fc (col 10)
                    (fun c10 => e28 (c10.trans c14.symm))
                    (fun c10 =>
                      fc (col 16) (fun c16 => e3 (c0.trans c16.symm)) (fun c16 => e29 (c10.trans c16.symm)) (fun c16 => e19 (c5.trans c16.symm)))
                    (fun c10 => e21 (c6.trans c10.symm))))
                (fun c14 => e16 (c4.trans c14.symm))
                (fun c14 =>
                  fc (col 5)
                  (fun c5 =>
                    fc (col 13)
                    (fun c13 => e17 (c5.trans c13.symm))
                    (fun c13 => e23 (c7.trans c13.symm))
                    (fun c13 =>
                      fc (col 11)
                      (fun c11 =>
                        fc (col 1)
                        (fun c1 =>
                          fc (col 15)
                          (fun c15 => e6 (c1.trans c15.symm))
                          (fun c15 => e25 (c7.trans c15.symm))
                          (fun c15 =>
                            fc (col 16)
                            (fun c16 => e3 (c0.trans c16.symm))
                            (fun c16 =>
                              fc (col 10)
                              (fun c10 =>
                                fc (col 12) (fun c12 => e27 (c10.trans c12.symm)) (fun c12 => e13 (c3.trans c12.symm)) (fun c12 => e31 (c12.trans c15.symm)))
                              (fun c10 => e29 (c10.trans c16.symm))
                              (fun c10 => e21 (c6.trans c10.symm)))
                            (fun c16 => e32 (c15.trans c16.symm))))
                        (fun c1 => e4 (c1.trans c3.symm))
                        (fun c1 => e5 (c1.trans c13.symm)))
                      (fun c11 => e9 (c2.trans c11.symm))
                      (fun c11 => e30 (c11.trans c13.symm))))
                  (fun c5 => e7 (c2.trans c5.symm))
                  (fun c5 => e18 (c5.trans c14.symm))))
              (fun c3 => e10 (c3.trans c6.symm))))
          (fun c9 => e22 (c7.trans c9.symm))
          (fun c9 => e26 (c8.trans c9.symm))))
      (fun c4 =>
        fc (col 8)
        (fun c8 =>
          fc (col 14)
          (fun c14 =>
            fc (col 5)
            (fun c5 => e18 (c5.trans c14.symm))
            (fun c5 => e7 (c2.trans c5.symm))
            (fun c5 =>
              fc (col 13)
              (fun c13 =>
                fc (col 16)
                (fun c16 => e3 (c0.trans c16.symm))
                (fun c16 =>
                  fc (col 10)
                  (fun c10 => e28 (c10.trans c14.symm))
                  (fun c10 => e29 (c10.trans c16.symm))
                  (fun c10 =>
                    fc (col 9)
                    (fun c9 => e26 (c8.trans c9.symm))
                    (fun c9 => e22 (c7.trans c9.symm))
                    (fun c9 =>
                      fc (col 11)
                      (fun c11 => e30 (c11.trans c13.symm))
                      (fun c11 => e9 (c2.trans c11.symm))
                      (fun c11 =>
                        fc (col 3)
                        (fun c3 => e11 (c3.trans c8.symm))
                        (fun c3 =>
                          fc (col 6)
                          (fun c6 =>
                            fc (col 1)
                            (fun c1 => e5 (c1.trans c13.symm))
                            (fun c1 => e4 (c1.trans c3.symm))
                            (fun c1 =>
                              fc (col 15)
                              (fun c15 =>
                                fc (col 12) (fun c12 => e31 (c12.trans c15.symm)) (fun c12 => e13 (c3.trans c12.symm)) (fun c12 => e27 (c10.trans c12.symm)))
                              (fun c15 => e25 (c7.trans c15.symm))
                              (fun c15 => e6 (c1.trans c15.symm))))
                          (fun c6 => e10 (c3.trans c6.symm))
                          (fun c6 => e14 (c4.trans c6.symm)))
                        (fun c3 => e12 (c3.trans c11.symm))))))
                (fun c16 => e19 (c5.trans c16.symm)))
              (fun c13 => e23 (c7.trans c13.symm))
              (fun c13 => e17 (c5.trans c13.symm))))
          (fun c14 => e24 (c7.trans c14.symm))
          (fun c14 => e16 (c4.trans c14.symm)))
        (fun c8 => e8 (c2.trans c8.symm))
        (fun c8 => e15 (c4.trans c8.symm))))
    (fun c2 =>
      fc (col 4)
      (fun c4 => e1 (c0.trans c4.symm))
      (fun c4 =>
        fc (col 8)
        (fun c8 =>
          fc (col 9)
          (fun c9 => e26 (c8.trans c9.symm))
          (fun c9 => e22 (c7.trans c9.symm))
          (fun c9 =>
            fc (col 6)
            (fun c6 =>
              fc (col 3)
              (fun c3 => e10 (c3.trans c6.symm))
              (fun c3 =>
                fc (col 11)
                (fun c11 =>
                  fc (col 13)
                  (fun c13 => e30 (c11.trans c13.symm))
                  (fun c13 => e23 (c7.trans c13.symm))
                  (fun c13 =>
                    fc (col 1)
                    (fun c1 =>
                      fc (col 15)
                      (fun c15 => e6 (c1.trans c15.symm))
                      (fun c15 => e25 (c7.trans c15.symm))
                      (fun c15 =>
                        fc (col 16)
                        (fun c16 => e3 (c0.trans c16.symm))
                        (fun c16 =>
                          fc (col 5)
                          (fun c5 =>
                            fc (col 14)
                            (fun c14 => e18 (c5.trans c14.symm))
                            (fun c14 => e16 (c4.trans c14.symm))
                            (fun c14 =>
                              fc (col 10) (fun c10 => e21 (c6.trans c10.symm)) (fun c10 => e29 (c10.trans c16.symm)) (fun c10 => e28 (c10.trans c14.symm))))
                          (fun c5 => e19 (c5.trans c16.symm))
                          (fun c5 => e7 (c2.trans c5.symm)))
                        (fun c16 => e32 (c15.trans c16.symm))))
                    (fun c1 => e4 (c1.trans c3.symm))
                    (fun c1 => e5 (c1.trans c13.symm))))
                (fun c11 => e12 (c3.trans c11.symm))
                (fun c11 => e9 (c2.trans c11.symm)))
              (fun c3 =>
                fc (col 14)
                (fun c14 =>
                  fc (col 5)
                  (fun c5 => e18 (c5.trans c14.symm))
                  (fun c5 =>
                    fc (col 16)
                    (fun c16 => e3 (c0.trans c16.symm))
                    (fun c16 => e19 (c5.trans c16.symm))
                    (fun c16 =>
                      fc (col 10)
                      (fun c10 => e21 (c6.trans c10.symm))
                      (fun c10 =>
                        fc (col 15)
                        (fun c15 =>
                          fc (col 12) (fun c12 => e31 (c12.trans c15.symm)) (fun c12 => e27 (c10.trans c12.symm)) (fun c12 => e13 (c3.trans c12.symm)))
                        (fun c15 => e25 (c7.trans c15.symm))
                        (fun c15 => e32 (c15.trans c16.symm)))
                      (fun c10 => e29 (c10.trans c16.symm))))
                  (fun c5 => e7 (c2.trans c5.symm)))
                (fun c14 => e16 (c4.trans c14.symm))
                (fun c14 =>
                  fc (col 10)
                  (fun c10 => e21 (c6.trans c10.symm))
                  (fun c10 =>
                    fc (col 16)
                    (fun c16 => e3 (c0.trans c16.symm))
                    (fun c16 => e29 (c10.trans c16.symm))
                    (fun c16 =>
                      fc (col 15)
                      (fun c15 =>
                        fc (col 12) (fun c12 => e31 (c12.trans c15.symm)) (fun c12 => e27 (c10.trans c12.symm)) (fun c12 => e13 (c3.trans c12.symm)))
                      (fun c15 => e25 (c7.trans c15.symm))
                      (fun c15 => e32 (c15.trans c16.symm))))
                  (fun c10 => e28 (c10.trans c14.symm)))))
            (fun c6 => e14 (c4.trans c6.symm))
            (fun c6 => e20 (c6.trans c9.symm))))
        (fun c8 => e15 (c4.trans c8.symm))
        (fun c8 => e8 (c2.trans c8.symm)))
      (fun c4 =>
        fc (col 14)
        (fun c14 =>
          fc (col 5)
          (fun c5 => e18 (c5.trans c14.symm))
          (fun c5 =>
            fc (col 16)
            (fun c16 => e3 (c0.trans c16.symm))
            (fun c16 => e19 (c5.trans c16.symm))
            (fun c16 =>
              fc (col 10)
              (fun c10 => e28 (c10.trans c14.symm))
              (fun c10 =>
                fc (col 6)
                (fun c6 =>
                  fc (col 15)
                  (fun c15 =>
                    fc (col 9)
                    (fun c9 => e20 (c6.trans c9.symm))
                    (fun c9 => e22 (c7.trans c9.symm))
                    (fun c9 =>
                      fc (col 12)
                      (fun c12 => e31 (c12.trans c15.symm))
                      (fun c12 => e27 (c10.trans c12.symm))
                      (fun c12 =>
                        fc (col 3)
                        (fun c3 => e10 (c3.trans c6.symm))
                        (fun c3 =>
                          fc (col 8)
                          (fun c8 =>
                            fc (col 1)
                            (fun c1 => e6 (c1.trans c15.symm))
                            (fun c1 => e4 (c1.trans c3.symm))
                            (fun c1 =>
                              fc (col 13)
                              (fun c13 =>
                                fc (col 11) (fun c11 => e30 (c11.trans c13.symm)) (fun c11 => e12 (c3.trans c11.symm)) (fun c11 => e9 (c2.trans c11.symm)))
                              (fun c13 => e17 (c5.trans c13.symm))
                              (fun c13 => e5 (c1.trans c13.symm))))
                          (fun c8 => e11 (c3.trans c8.symm))
                          (fun c8 => e8 (c2.trans c8.symm)))
                        (fun c3 => e13 (c3.trans c12.symm)))))
                  (fun c15 => e25 (c7.trans c15.symm))
                  (fun c15 => e32 (c15.trans c16.symm)))
                (fun c6 => e21 (c6.trans c10.symm))
                (fun c6 => e14 (c4.trans c6.symm)))
              (fun c10 => e29 (c10.trans c16.symm))))
          (fun c5 => e7 (c2.trans c5.symm)))
        (fun c14 => e24 (c7.trans c14.symm))
        (fun c14 => e16 (c4.trans c14.symm))))
