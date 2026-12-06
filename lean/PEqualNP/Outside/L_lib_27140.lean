import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27140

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

end PEqualNP.Outside.L_lib_27140

open PEqualNP.Outside.L_lib_27140 in
theorem PEqualNP.Outside.L_lib_27140 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 7), (0, 8), (0, 9), (0, 11), (0, 13), (0, 14), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (1, 15), (2, 9), (2, 11), (2, 14), (3, 7), (3, 8), (3, 9), (3, 12), (3, 14), (3, 15), (4, 6), (4, 7), (4, 10), (5, 6), (5, 7), (5, 9), (5, 13), (5, 14), (5, 15), (6, 10), (7, 8), (7, 9), (7, 15), (8, 9), (8, 13), (8, 15), (9, 12), (9, 13), (9, 14), (11, 13), (12, 14)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 9) (col0 14) (col0 n)
  have h : ∀ e ∈ [(0, 7), (0, 8), (0, 9), (0, 11), (0, 13), (0, 14), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (1, 15), (2, 9), (2, 11), (2, 14), (3, 7), (3, 8), (3, 9), (3, 12), (3, 14), (3, 15), (4, 6), (4, 7), (4, 10), (5, 6), (5, 7), (5, 9), (5, 13), (5, 14), (5, 15), (6, 10), (7, 8), (7, 9), (7, 15), (8, 9), (8, 13), (8, 15), (9, 12), (9, 13), (9, 14), (11, 13), (12, 14)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 9) (col0 14) h_uv (col0 e.1) (col0 e.2) heq)
  have c9 : col 9 = 0 := perm_left (col0 9) (col0 14)
  have c14 : col 14 = 1 := perm_right (col0 9) (col0 14) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e31, h⟩ := peel h
  have ⟨e32, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e34, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have _ := (peel h).1
  exact
    fc (col 0)
    (fun c0 => e2 (c0.trans c9.symm))
    (fun c0 => e5 (c0.trans c14.symm))
    (fun c0 =>
      fc (col 7)
      (fun c7 => e32 (c7.trans c9.symm))
      (fun c7 =>
        fc (col 8) (fun c8 => e34 (c8.trans c9.symm)) (fun c8 => e31 (c7.trans c8.symm)) (fun c8 => e1 (c0.trans c8.symm)))
      (fun c7 => e0 (c0.trans c7.symm)))
