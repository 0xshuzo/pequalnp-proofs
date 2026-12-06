import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27158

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

end PEqualNP.Outside.L_lib_27158

open PEqualNP.Outside.L_lib_27158 in
theorem PEqualNP.Outside.L_lib_27158 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 12), (0, 14), (1, 4), (1, 5), (1, 13), (1, 15), (1, 16), (2, 9), (2, 11), (2, 13), (3, 4), (3, 12), (3, 13), (3, 14), (3, 15), (4, 8), (4, 14), (4, 15), (4, 16), (5, 7), (5, 13), (5, 16), (6, 8), (6, 14), (6, 15), (7, 10), (7, 12), (8, 9), (8, 11), (8, 15), (9, 12), (9, 13), (10, 13), (10, 16), (11, 14), (11, 15), (13, 16), (14, 15), (15, 16)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 4) (col0 15) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 12), (0, 14), (1, 4), (1, 5), (1, 13), (1, 15), (1, 16), (2, 9), (2, 11), (2, 13), (3, 4), (3, 12), (3, 13), (3, 14), (3, 15), (4, 8), (4, 14), (4, 15), (4, 16), (5, 7), (5, 13), (5, 16), (6, 8), (6, 14), (6, 15), (7, 10), (7, 12), (8, 9), (8, 11), (8, 15), (9, 12), (9, 13), (10, 13), (10, 16), (11, 14), (11, 15), (13, 16), (14, 15), (15, 16)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 15) h_uv (col0 e.1) (col0 e.2) heq)
  have c4 : col 4 = 0 := perm_left (col0 4) (col0 15)
  have c15 : col 15 = 1 := perm_right (col0 4) (col0 15) h_uv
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
  have ⟨e11, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e14, h⟩ := peel h
  have ⟨e15, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e17, h⟩ := peel h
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
  have e38 := (peel h).1
  exact
    fc (col 14)
    (fun c14 => e17 (c4.trans c14.symm))
    (fun c14 => e38 (c14.trans c15.symm))
    (fun c14 =>
      fc (col 3) (fun c3 => e11 (c3.trans c4.symm)) (fun c3 => e15 (c3.trans c15.symm)) (fun c3 => e14 (c3.trans c14.symm)))
