import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26218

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

end PEqualNP.Outside.L_lib_26218

open PEqualNP.Outside.L_lib_26218 in
theorem PEqualNP.Outside.L_lib_26218 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 5), (0, 6), (0, 7), (1, 3), (1, 5), (1, 6), (1, 8), (2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 0) (col0 6) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 5), (0, 6), (0, 7), (1, 3), (1, 5), (1, 6), (1, 8), (2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 6) h_uv (col0 e.1) (col0 e.2) heq)
  have c0 : col 0 = 0 := perm_left (col0 0) (col0 6)
  have c6 : col 6 = 1 := perm_right (col0 0) (col0 6) h_uv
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
  have e15 := (peel h).1
  exact
    fc (col 2)
    (fun c2 => e0 (c0.trans c2.symm))
    (fun c2 => e9 (c2.trans c6.symm))
    (fun c2 =>
      fc (col 3)
      (fun c3 =>
        fc (col 1)
        (fun c1 => e4 (c1.trans c3.symm))
        (fun c1 => e6 (c1.trans c6.symm))
        (fun c1 =>
          fc (col 5)
          (fun c5 => e1 (c0.trans c5.symm))
          (fun c5 =>
            fc (col 7)
            (fun c7 => e3 (c0.trans c7.symm))
            (fun c7 => e14 (c6.trans c7.symm))
            (fun c7 =>
              fc (col 4)
              (fun c4 =>
                fc (col 8) (fun c8 => e13 (c4.trans c8.symm)) (fun c8 => e15 (c6.trans c8.symm)) (fun c8 => e7 (c1.trans c8.symm)))
              (fun c4 => e11 (c4.trans c5.symm))
              (fun c4 => e12 (c4.trans c7.symm))))
          (fun c5 => e5 (c1.trans c5.symm))))
      (fun c3 => e10 (c3.trans c6.symm))
      (fun c3 => e8 (c2.trans c3.symm)))
