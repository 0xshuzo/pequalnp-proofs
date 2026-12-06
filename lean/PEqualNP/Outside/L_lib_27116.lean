import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27116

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

end PEqualNP.Outside.L_lib_27116

open PEqualNP.Outside.L_lib_27116 in
theorem PEqualNP.Outside.L_lib_27116 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (1, 9), (1, 10), (1, 11), (1, 13), (2, 4), (2, 5), (2, 11), (2, 13), (3, 9), (3, 10), (3, 11), (3, 13), (4, 10), (4, 12), (5, 7), (5, 9), (6, 10), (6, 11), (6, 12), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 13), (9, 12), (12, 13)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 0) (col0 1) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (1, 9), (1, 10), (1, 11), (1, 13), (2, 4), (2, 5), (2, 11), (2, 13), (3, 9), (3, 10), (3, 11), (3, 13), (4, 10), (4, 12), (5, 7), (5, 9), (6, 10), (6, 11), (6, 12), (7, 10), (7, 11), (7, 12), (8, 9), (8, 10), (8, 11), (8, 13), (9, 12), (12, 13)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 1) h_uv (col0 e.1) (col0 e.2) heq)
  have c0 : col 0 = 0 := perm_left (col0 0) (col0 1)
  have c1 : col 1 = 1 := perm_right (col0 0) (col0 1) h_uv
  have ⟨_, h⟩ := peel h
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
  have e33 := (peel h).1
  exact
    fc (col 10)
    (fun c10 =>
      fc (col 3)
      (fun c3 => e1 (c0.trans c3.symm))
      (fun c3 =>
        fc (col 11)
        (fun c11 =>
          fc (col 8)
          (fun c8 => e5 (c0.trans c8.symm))
          (fun c8 =>
            fc (col 9)
            (fun c9 =>
              fc (col 13)
              (fun c13 =>
                fc (col 6)
                (fun c6 => e4 (c0.trans c6.symm))
                (fun c6 =>
                  fc (col 12)
                  (fun c12 => e32 (c9.trans c12.symm))
                  (fun c12 => e24 (c6.trans c12.symm))
                  (fun c12 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 => e10 (c2.trans c4.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e20 (c5.trans c7.symm)) (fun c7 => e27 (c7.trans c12.symm)))
                        (fun c5 => e11 (c2.trans c5.symm))))
                    (fun c4 => e19 (c4.trans c12.symm))))
                (fun c6 =>
                  fc (col 12)
                  (fun c12 => e32 (c9.trans c12.symm))
                  (fun c12 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 => e19 (c4.trans c12.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 => e11 (c2.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e27 (c7.trans c12.symm)) (fun c7 => e20 (c5.trans c7.symm))))
                      (fun c2 => e10 (c2.trans c4.symm))))
                  (fun c12 => e24 (c6.trans c12.symm))))
              (fun c13 => e9 (c1.trans c13.symm))
              (fun c13 =>
                fc (col 12)
                (fun c12 => e32 (c9.trans c12.symm))
                (fun c12 =>
                  fc (col 6)
                  (fun c6 => e4 (c0.trans c6.symm))
                  (fun c6 => e24 (c6.trans c12.symm))
                  (fun c6 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 => e19 (c4.trans c12.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 => e11 (c2.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e27 (c7.trans c12.symm)) (fun c7 => e20 (c5.trans c7.symm))))
                      (fun c2 => e10 (c2.trans c4.symm)))))
                (fun c12 => e33 (c12.trans c13.symm))))
            (fun c9 => e6 (c1.trans c9.symm))
            (fun c9 =>
              fc (col 5)
              (fun c5 => e3 (c0.trans c5.symm))
              (fun c5 =>
                fc (col 7)
                (fun c7 => e25 (c7.trans c10.symm))
                (fun c7 => e20 (c5.trans c7.symm))
                (fun c7 =>
                  fc (col 2)
                  (fun c2 => e12 (c2.trans c11.symm))
                  (fun c2 => e11 (c2.trans c5.symm))
                  (fun c2 =>
                    fc (col 13)
                    (fun c13 =>
                      fc (col 12)
                      (fun c12 => e33 (c12.trans c13.symm))
                      (fun c12 =>
                        fc (col 4) (fun c4 => e2 (c0.trans c4.symm)) (fun c4 => e19 (c4.trans c12.symm)) (fun c4 => e10 (c2.trans c4.symm)))
                      (fun c12 => e27 (c7.trans c12.symm)))
                    (fun c13 => e9 (c1.trans c13.symm))
                    (fun c13 => e13 (c2.trans c13.symm)))))
              (fun c5 => e21 (c5.trans c9.symm))))
          (fun c8 =>
            fc (col 9)
            (fun c9 =>
              fc (col 13)
              (fun c13 =>
                fc (col 6)
                (fun c6 => e4 (c0.trans c6.symm))
                (fun c6 =>
                  fc (col 12)
                  (fun c12 => e32 (c9.trans c12.symm))
                  (fun c12 => e24 (c6.trans c12.symm))
                  (fun c12 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 => e10 (c2.trans c4.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e20 (c5.trans c7.symm)) (fun c7 => e27 (c7.trans c12.symm)))
                        (fun c5 => e11 (c2.trans c5.symm))))
                    (fun c4 => e19 (c4.trans c12.symm))))
                (fun c6 =>
                  fc (col 12)
                  (fun c12 => e32 (c9.trans c12.symm))
                  (fun c12 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 => e19 (c4.trans c12.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 => e11 (c2.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e27 (c7.trans c12.symm)) (fun c7 => e20 (c5.trans c7.symm))))
                      (fun c2 => e10 (c2.trans c4.symm))))
                  (fun c12 => e24 (c6.trans c12.symm))))
              (fun c13 => e9 (c1.trans c13.symm))
              (fun c13 => e31 (c8.trans c13.symm)))
            (fun c9 => e6 (c1.trans c9.symm))
            (fun c9 => e28 (c8.trans c9.symm))))
        (fun c11 => e8 (c1.trans c11.symm))
        (fun c11 =>
          fc (col 8)
          (fun c8 => e5 (c0.trans c8.symm))
          (fun c8 =>
            fc (col 6)
            (fun c6 => e4 (c0.trans c6.symm))
            (fun c6 =>
              fc (col 7)
              (fun c7 => e25 (c7.trans c10.symm))
              (fun c7 =>
                fc (col 5)
                (fun c5 => e3 (c0.trans c5.symm))
                (fun c5 => e20 (c5.trans c7.symm))
                (fun c5 =>
                  fc (col 9)
                  (fun c9 =>
                    fc (col 12)
                    (fun c12 => e32 (c9.trans c12.symm))
                    (fun c12 => e24 (c6.trans c12.symm))
                    (fun c12 =>
                      fc (col 13)
                      (fun c13 =>
                        fc (col 2)
                        (fun c2 => e13 (c2.trans c13.symm))
                        (fun c2 =>
                          fc (col 4) (fun c4 => e2 (c0.trans c4.symm)) (fun c4 => e10 (c2.trans c4.symm)) (fun c4 => e19 (c4.trans c12.symm)))
                        (fun c2 => e11 (c2.trans c5.symm)))
                      (fun c13 => e9 (c1.trans c13.symm))
                      (fun c13 => e33 (c12.trans c13.symm))))
                  (fun c9 => e6 (c1.trans c9.symm))
                  (fun c9 => e21 (c5.trans c9.symm))))
              (fun c7 => e26 (c7.trans c11.symm)))
            (fun c6 => e23 (c6.trans c11.symm)))
          (fun c8 => e30 (c8.trans c11.symm))))
      (fun c3 =>
        fc (col 11)
        (fun c11 =>
          fc (col 9)
          (fun c9 =>
            fc (col 13)
            (fun c13 =>
              fc (col 8)
              (fun c8 => e5 (c0.trans c8.symm))
              (fun c8 =>
                fc (col 6)
                (fun c6 => e4 (c0.trans c6.symm))
                (fun c6 =>
                  fc (col 12)
                  (fun c12 => e32 (c9.trans c12.symm))
                  (fun c12 => e24 (c6.trans c12.symm))
                  (fun c12 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 => e10 (c2.trans c4.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e20 (c5.trans c7.symm)) (fun c7 => e27 (c7.trans c12.symm)))
                        (fun c5 => e11 (c2.trans c5.symm))))
                    (fun c4 => e19 (c4.trans c12.symm))))
                (fun c6 =>
                  fc (col 12)
                  (fun c12 => e32 (c9.trans c12.symm))
                  (fun c12 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 => e19 (c4.trans c12.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 => e11 (c2.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e27 (c7.trans c12.symm)) (fun c7 => e20 (c5.trans c7.symm))))
                      (fun c2 => e10 (c2.trans c4.symm))))
                  (fun c12 => e24 (c6.trans c12.symm))))
              (fun c8 =>
                fc (col 6)
                (fun c6 => e4 (c0.trans c6.symm))
                (fun c6 =>
                  fc (col 12)
                  (fun c12 => e32 (c9.trans c12.symm))
                  (fun c12 => e24 (c6.trans c12.symm))
                  (fun c12 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 => e10 (c2.trans c4.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e20 (c5.trans c7.symm)) (fun c7 => e27 (c7.trans c12.symm)))
                        (fun c5 => e11 (c2.trans c5.symm))))
                    (fun c4 => e19 (c4.trans c12.symm))))
                (fun c6 =>
                  fc (col 12)
                  (fun c12 => e32 (c9.trans c12.symm))
                  (fun c12 =>
                    fc (col 4)
                    (fun c4 => e2 (c0.trans c4.symm))
                    (fun c4 => e19 (c4.trans c12.symm))
                    (fun c4 =>
                      fc (col 2)
                      (fun c2 => e12 (c2.trans c11.symm))
                      (fun c2 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 => e11 (c2.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e25 (c7.trans c10.symm)) (fun c7 => e27 (c7.trans c12.symm)) (fun c7 => e20 (c5.trans c7.symm))))
                      (fun c2 => e10 (c2.trans c4.symm))))
                  (fun c12 => e24 (c6.trans c12.symm)))))
            (fun c13 => e9 (c1.trans c13.symm))
            (fun c13 => e17 (c3.trans c13.symm)))
          (fun c9 => e6 (c1.trans c9.symm))
          (fun c9 => e14 (c3.trans c9.symm)))
        (fun c11 => e8 (c1.trans c11.symm))
        (fun c11 => e16 (c3.trans c11.symm))))
    (fun c10 => e7 (c1.trans c10.symm))
    (fun c10 =>
      fc (col 3)
      (fun c3 => e1 (c0.trans c3.symm))
      (fun c3 =>
        fc (col 8)
        (fun c8 => e5 (c0.trans c8.symm))
        (fun c8 =>
          fc (col 4)
          (fun c4 => e2 (c0.trans c4.symm))
          (fun c4 =>
            fc (col 6)
            (fun c6 => e4 (c0.trans c6.symm))
            (fun c6 =>
              fc (col 11)
              (fun c11 =>
                fc (col 2)
                (fun c2 => e12 (c2.trans c11.symm))
                (fun c2 => e10 (c2.trans c4.symm))
                (fun c2 =>
                  fc (col 13)
                  (fun c13 =>
                    fc (col 12)
                    (fun c12 => e33 (c12.trans c13.symm))
                    (fun c12 => e19 (c4.trans c12.symm))
                    (fun c12 =>
                      fc (col 9)
                      (fun c9 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e26 (c7.trans c11.symm)) (fun c7 => e20 (c5.trans c7.symm)) (fun c7 => e25 (c7.trans c10.symm)))
                        (fun c5 => e11 (c2.trans c5.symm)))
                      (fun c9 => e6 (c1.trans c9.symm))
                      (fun c9 => e32 (c9.trans c12.symm))))
                  (fun c13 => e9 (c1.trans c13.symm))
                  (fun c13 => e13 (c2.trans c13.symm))))
              (fun c11 => e8 (c1.trans c11.symm))
              (fun c11 =>
                fc (col 2)
                (fun c2 =>
                  fc (col 13)
                  (fun c13 => e13 (c2.trans c13.symm))
                  (fun c13 => e9 (c1.trans c13.symm))
                  (fun c13 =>
                    fc (col 12)
                    (fun c12 =>
                      fc (col 9)
                      (fun c9 => e32 (c9.trans c12.symm))
                      (fun c9 => e6 (c1.trans c9.symm))
                      (fun c9 =>
                        fc (col 5)
                        (fun c5 => e3 (c0.trans c5.symm))
                        (fun c5 =>
                          fc (col 7) (fun c7 => e27 (c7.trans c12.symm)) (fun c7 => e20 (c5.trans c7.symm)) (fun c7 => e25 (c7.trans c10.symm)))
                        (fun c5 => e21 (c5.trans c9.symm))))
                    (fun c12 => e19 (c4.trans c12.symm))
                    (fun c12 => e33 (c12.trans c13.symm))))
                (fun c2 => e10 (c2.trans c4.symm))
                (fun c2 => e12 (c2.trans c11.symm))))
            (fun c6 => e22 (c6.trans c10.symm)))
          (fun c4 => e18 (c4.trans c10.symm)))
        (fun c8 => e29 (c8.trans c10.symm)))
      (fun c3 => e15 (c3.trans c10.symm)))
