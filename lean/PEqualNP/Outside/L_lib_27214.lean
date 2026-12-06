import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27214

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

end PEqualNP.Outside.L_lib_27214

open PEqualNP.Outside.L_lib_27214 in
theorem PEqualNP.Outside.L_lib_27214 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 8), (0, 11), (0, 14), (0, 15), (0, 18), (1, 4), (1, 8), (1, 13), (1, 14), (2, 10), (2, 13), (2, 14), (3, 4), (3, 8), (3, 17), (3, 20), (4, 9), (4, 18), (4, 20), (5, 7), (5, 15), (5, 16), (5, 17), (5, 20), (6, 12), (6, 15), (6, 19), (7, 9), (7, 10), (7, 14), (8, 11), (8, 13), (8, 17), (8, 19), (9, 11), (9, 12), (10, 16), (11, 15), (11, 18), (11, 19), (12, 18), (13, 16), (13, 17), (14, 20), (15, 20), (16, 17), (18, 20)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 0) (col0 11) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 8), (0, 11), (0, 14), (0, 15), (0, 18), (1, 4), (1, 8), (1, 13), (1, 14), (2, 10), (2, 13), (2, 14), (3, 4), (3, 8), (3, 17), (3, 20), (4, 9), (4, 18), (4, 20), (5, 7), (5, 15), (5, 16), (5, 17), (5, 20), (6, 12), (6, 15), (6, 19), (7, 9), (7, 10), (7, 14), (8, 11), (8, 13), (8, 17), (8, 19), (9, 11), (9, 12), (10, 16), (11, 15), (11, 18), (11, 19), (12, 18), (13, 16), (13, 17), (14, 20), (15, 20), (16, 17), (18, 20)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 11) h_uv (col0 e.1) (col0 e.2) heq)
  have c0 : col 0 = 0 := perm_left (col0 0) (col0 11)
  have c11 : col 11 = 1 := perm_right (col0 0) (col0 11) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e13, h⟩ := peel h
  have ⟨e14, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e16, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e18, h⟩ := peel h
  have ⟨e19, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e38, h⟩ := peel h
  have ⟨e39, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have e45 := (peel h).1
  exact
    fc (col 8)
    (fun c8 => e1 (c0.trans c8.symm))
    (fun c8 => e31 (c8.trans c11.symm))
    (fun c8 =>
      fc (col 3)
      (fun c3 => e0 (c0.trans c3.symm))
      (fun c3 =>
        fc (col 15)
        (fun c15 => e4 (c0.trans c15.symm))
        (fun c15 => e38 (c11.trans c15.symm))
        (fun c15 =>
          fc (col 20)
          (fun c20 =>
            fc (col 18)
            (fun c18 => e5 (c0.trans c18.symm))
            (fun c18 => e39 (c11.trans c18.symm))
            (fun c18 =>
              fc (col 4) (fun c4 => e19 (c4.trans c20.symm)) (fun c4 => e13 (c3.trans c4.symm)) (fun c4 => e18 (c4.trans c18.symm))))
          (fun c20 => e16 (c3.trans c20.symm))
          (fun c20 => e45 (c15.trans c20.symm))))
      (fun c3 => e14 (c3.trans c8.symm)))
