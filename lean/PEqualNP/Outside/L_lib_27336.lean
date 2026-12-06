import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27336 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 13), (0, 18), (1, 4), (1, 12), (1, 16), (1, 26), (2, 3), (2, 7), (2, 14), (2, 23), (3, 6), (3, 9), (4, 25), (4, 27), (4, 28), (5, 8), (5, 11), (5, 25), (5, 28), (6, 13), (6, 14), (6, 21), (7, 17), (7, 19), (7, 20), (8, 9), (8, 10), (9, 13), (9, 15), (9, 16), (9, 17), (9, 20), (9, 22), (9, 23), (9, 24), (9, 26), (9, 27), (9, 28), (10, 11), (10, 19), (10, 20), (11, 22), (11, 24), (12, 13), (12, 21), (12, 27), (13, 18), (14, 15), (14, 17), (15, 21), (16, 25), (19, 23), (19, 24), (21, 26), (22, 25)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have mem_step : ∀ {a : Nat × Nat} {l : List (Nat × Nat)},
      (∀ x ∈ a :: l, col x.1 ≠ col x.2) → (col a.1 ≠ col a.2) ∧ (∀ x ∈ l, col x.1 ≠ col x.2) :=
    fun h => ⟨h _ (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩
  have ⟨he0, h⟩ := mem_step h
  have ⟨he1, h⟩ := mem_step h
  have ⟨he2, h⟩ := mem_step h
  have ⟨he3, h⟩ := mem_step h
  have ⟨he4, h⟩ := mem_step h
  have ⟨he5, h⟩ := mem_step h
  have ⟨he6, h⟩ := mem_step h
  have ⟨he7, h⟩ := mem_step h
  have ⟨he8, h⟩ := mem_step h
  have ⟨he9, h⟩ := mem_step h
  have ⟨he10, h⟩ := mem_step h
  have ⟨he11, h⟩ := mem_step h
  have ⟨he12, h⟩ := mem_step h
  have ⟨he13, h⟩ := mem_step h
  have ⟨he14, h⟩ := mem_step h
  have ⟨he15, h⟩ := mem_step h
  have ⟨he16, h⟩ := mem_step h
  have ⟨he17, h⟩ := mem_step h
  have ⟨he18, h⟩ := mem_step h
  have ⟨he19, h⟩ := mem_step h
  have ⟨he20, h⟩ := mem_step h
  have ⟨he21, h⟩ := mem_step h
  have ⟨he22, h⟩ := mem_step h
  have ⟨he23, h⟩ := mem_step h
  have ⟨he24, h⟩ := mem_step h
  have ⟨he25, h⟩ := mem_step h
  have ⟨he26, h⟩ := mem_step h
  have ⟨he27, h⟩ := mem_step h
  have ⟨he28, h⟩ := mem_step h
  have ⟨he29, h⟩ := mem_step h
  have ⟨he30, h⟩ := mem_step h
  have ⟨he31, h⟩ := mem_step h
  have ⟨he32, h⟩ := mem_step h
  have ⟨he33, h⟩ := mem_step h
  have ⟨he34, h⟩ := mem_step h
  have ⟨he35, h⟩ := mem_step h
  have ⟨he36, h⟩ := mem_step h
  have ⟨he37, h⟩ := mem_step h
  have ⟨he38, h⟩ := mem_step h
  have ⟨he39, h⟩ := mem_step h
  have ⟨he40, h⟩ := mem_step h
  have ⟨he41, h⟩ := mem_step h
  have ⟨he42, h⟩ := mem_step h
  have ⟨he43, h⟩ := mem_step h
  have ⟨he44, h⟩ := mem_step h
  have ⟨he45, h⟩ := mem_step h
  have ⟨he46, h⟩ := mem_step h
  have ⟨he47, h⟩ := mem_step h
  have ⟨he48, h⟩ := mem_step h
  have ⟨he49, h⟩ := mem_step h
  have ⟨he50, h⟩ := mem_step h
  have ⟨he51, h⟩ := mem_step h
  have ⟨he52, h⟩ := mem_step h
  have ⟨he53, h⟩ := mem_step h
  have ⟨he54, h⟩ := mem_step h
  let perm : Fin 3 → Fin 3 → Fin 3 → Fin 3 := fun a b x =>
    if x = a then 0 else if x = b then 1 else 2
  have perm_ne : ∀ {a b x y : Fin 3}, a ≠ b → x ≠ y → perm a b x ≠ perm a b y := by decide
  have perm_a : ∀ a b : Fin 3, perm a b a = 0 := by decide
  have perm_b : ∀ {a b : Fin 3}, a ≠ b → perm a b b = 1 := by decide
  have L : ∀ {a b k : Fin 3}, a ≠ b → a = k → b ≠ k := fun hab ha hb => hab (ha.trans hb.symm)
  have R : ∀ {a b k : Fin 3}, a ≠ b → b = k → a ≠ k := fun hab hb ha => hab (ha.trans hb.symm)
  have f2 : ∀ {x : Fin 3}, x ≠ 0 → x ≠ 1 → x = 2 := by decide
  have f1 : ∀ {x : Fin 3}, x ≠ 0 → x ≠ 2 → x = 1 := by decide
  have f0 : ∀ {x : Fin 3}, x ≠ 1 → x ≠ 2 → x = 0 := by decide
  have B : ∀ {x : Fin 3}, x ≠ 0 → x ≠ 1 → x ≠ 2 → False := by decide
  have s01 : ∀ {x : Fin 3}, x ≠ 2 → ∀ {P : Prop}, (x = 0 → P) → (x = 1 → P) → P :=
    fun {x} h2 {_P} f0 f1 => match x with
      | ⟨0, _⟩ => f0 rfl | ⟨1, _⟩ => f1 rfl | ⟨2, _⟩ => False.elim (h2 rfl)
      | ⟨_ + 3, hlt⟩ => absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 3 _))
  have s02 : ∀ {x : Fin 3}, x ≠ 1 → ∀ {P : Prop}, (x = 0 → P) → (x = 2 → P) → P :=
    fun {x} h1 {_P} f0 f2 => match x with
      | ⟨0, _⟩ => f0 rfl | ⟨1, _⟩ => False.elim (h1 rfl) | ⟨2, _⟩ => f2 rfl
      | ⟨_ + 3, hlt⟩ => absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 3 _))
  have s12 : ∀ {x : Fin 3}, x ≠ 0 → ∀ {P : Prop}, (x = 1 → P) → (x = 2 → P) → P :=
    fun {x} h0 {_P} f1 f2 => match x with
      | ⟨0, _⟩ => False.elim (h0 rfl) | ⟨1, _⟩ => f1 rfl | ⟨2, _⟩ => f2 rfl
      | ⟨_ + 3, hlt⟩ => absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 3 _))
  have s3 : ∀ {x : Fin 3}, ∀ {P : Prop}, (x = 0 → P) → (x = 1 → P) → (x = 2 → P) → P :=
    fun {x} {_P} f0 f1 f2 => match x with
      | ⟨0, _⟩ => f0 rfl | ⟨1, _⟩ => f1 rfl | ⟨2, _⟩ => f2 rfl
      | ⟨_ + 3, hlt⟩ => absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 3 _))
  let c : Nat → Fin 3 := fun v => perm (col 9) (col 16) (col v)
  have e0 : c 0 ≠ c 13 := perm_ne he29 he0
  have e1 : c 0 ≠ c 18 := perm_ne he29 he1
  have e2 : c 1 ≠ c 4 := perm_ne he29 he2
  have e3 : c 1 ≠ c 12 := perm_ne he29 he3
  have e4 : c 1 ≠ c 16 := perm_ne he29 he4
  have e5 : c 1 ≠ c 26 := perm_ne he29 he5
  have e6 : c 2 ≠ c 3 := perm_ne he29 he6
  have e7 : c 2 ≠ c 7 := perm_ne he29 he7
  have e8 : c 2 ≠ c 14 := perm_ne he29 he8
  have e9 : c 2 ≠ c 23 := perm_ne he29 he9
  have e10 : c 3 ≠ c 6 := perm_ne he29 he10
  have e11 : c 3 ≠ c 9 := perm_ne he29 he11
  have e12 : c 4 ≠ c 25 := perm_ne he29 he12
  have e13 : c 4 ≠ c 27 := perm_ne he29 he13
  have e14 : c 4 ≠ c 28 := perm_ne he29 he14
  have e15 : c 5 ≠ c 8 := perm_ne he29 he15
  have e16 : c 5 ≠ c 11 := perm_ne he29 he16
  have e17 : c 5 ≠ c 25 := perm_ne he29 he17
  have e18 : c 5 ≠ c 28 := perm_ne he29 he18
  have e19 : c 6 ≠ c 13 := perm_ne he29 he19
  have e20 : c 6 ≠ c 14 := perm_ne he29 he20
  have e21 : c 6 ≠ c 21 := perm_ne he29 he21
  have e22 : c 7 ≠ c 17 := perm_ne he29 he22
  have e23 : c 7 ≠ c 19 := perm_ne he29 he23
  have e24 : c 7 ≠ c 20 := perm_ne he29 he24
  have e25 : c 8 ≠ c 9 := perm_ne he29 he25
  have e26 : c 8 ≠ c 10 := perm_ne he29 he26
  have e27 : c 9 ≠ c 13 := perm_ne he29 he27
  have e28 : c 9 ≠ c 15 := perm_ne he29 he28
  have e30 : c 9 ≠ c 17 := perm_ne he29 he30
  have e31 : c 9 ≠ c 20 := perm_ne he29 he31
  have e32 : c 9 ≠ c 22 := perm_ne he29 he32
  have e33 : c 9 ≠ c 23 := perm_ne he29 he33
  have e34 : c 9 ≠ c 24 := perm_ne he29 he34
  have e35 : c 9 ≠ c 26 := perm_ne he29 he35
  have e36 : c 9 ≠ c 27 := perm_ne he29 he36
  have e37 : c 9 ≠ c 28 := perm_ne he29 he37
  have e38 : c 10 ≠ c 11 := perm_ne he29 he38
  have e39 : c 10 ≠ c 19 := perm_ne he29 he39
  have e40 : c 10 ≠ c 20 := perm_ne he29 he40
  have e41 : c 11 ≠ c 22 := perm_ne he29 he41
  have e42 : c 11 ≠ c 24 := perm_ne he29 he42
  have e43 : c 12 ≠ c 13 := perm_ne he29 he43
  have e44 : c 12 ≠ c 21 := perm_ne he29 he44
  have e45 : c 12 ≠ c 27 := perm_ne he29 he45
  have e46 : c 13 ≠ c 18 := perm_ne he29 he46
  have e47 : c 14 ≠ c 15 := perm_ne he29 he47
  have e48 : c 14 ≠ c 17 := perm_ne he29 he48
  have e49 : c 15 ≠ c 21 := perm_ne he29 he49
  have e50 : c 16 ≠ c 25 := perm_ne he29 he50
  have e51 : c 19 ≠ c 23 := perm_ne he29 he51
  have e52 : c 19 ≠ c 24 := perm_ne he29 he52
  have e53 : c 21 ≠ c 26 := perm_ne he29 he53
  have e54 : c 22 ≠ c 25 := perm_ne he29 he54
  have h9 : c 9 = 0 := perm_a _ _
  have h16 : c 16 = 1 := perm_b he29
  exact (
s02 (R e4 h16) (fun h1=>s12 (L e2 h1) (fun h4=>let h27:=f2 (L e36 h9) (L e13 h4);
let h12:=f1 (L e3 h1) (R e45 h27);
let h13:=f2 (L e27 h9) (L e43 h12);
let h28:=f2 (L e37 h9) (L e14 h4);
s12 (R e11 h9) (fun h3=>let h6:=f0 (L e10 h3) (R e19 h13);
let h21:=f2 (L e21 h6) (L e44 h12);
let h15:=f1 (L e28 h9) (R e49 h21);
let h14:=f2 (L e20 h6) (R e47 h15);
let h2:=f0 (R e6 h3) (R e8 h14);
let h17:=f1 (L e30 h9) (L e48 h14);
let h7:=f2 (L e7 h2) (R e22 h17);
let h20:=f1 (L e31 h9) (L e24 h7);
let h26:=f1 (L e5 h1) (L e53 h21);
s01 (R e18 h28) (fun h5=>let h25:=f2 (L e17 h5) (L e12 h4);
let h22:=f1 (L e32 h9) (R e54 h25);
let h11:=f2 (L e16 h5) (R e41 h22);
let h10:=f0 (R e40 h20) (R e38 h11);
let h19:=f1 (L e39 h10) (L e23 h7);
B (L e34 h9) (L e52 h19) (L e42 h11)) (fun h5=>let h8:=f2 (R e25 h9) (L e15 h5);
let h10:=f0 (R e40 h20) (L e26 h8);
let h11:=f2 (L e38 h10) (L e16 h5);
let h19:=f1 (L e39 h10) (L e23 h7);
B (L e34 h9) (L e52 h19) (L e42 h11))) (fun h3=>s12 (R e25 h9) (fun h8=>let h5:=f0 (R e15 h8) (R e18 h28);
let h25:=f2 (L e17 h5) (L e12 h4);
let h22:=f1 (L e32 h9) (R e54 h25);
let h11:=f2 (L e16 h5) (R e41 h22);
let h10:=f0 (L e26 h8) (R e38 h11);
let h24:=f1 (L e34 h9) (L e42 h11);
let h19:=f2 (L e39 h10) (R e52 h24);
let h23:=f1 (L e33 h9) (L e51 h19);
let h2:=f0 (R e9 h23) (R e6 h3);
let h7:=f1 (L e7 h2) (R e23 h19);
let h17:=f2 (L e30 h9) (L e22 h7);
let h14:=f1 (L e8 h2) (R e48 h17);
let h6:=f0 (R e20 h14) (L e10 h3);
let h15:=f2 (L e28 h9) (L e47 h14);
B (L e21 h6) (L e44 h12) (L e49 h15)) (fun h8=>s01 (L e10 h3) (fun h6=>let h21:=f2 (L e21 h6) (L e44 h12);
let h15:=f1 (L e28 h9) (R e49 h21);
let h14:=f2 (L e20 h6) (R e47 h15);
let h17:=f1 (L e30 h9) (L e48 h14);
let h26:=f1 (L e5 h1) (L e53 h21);
s02 (R e22 h17) (fun h7=>let h2:=f1 (R e7 h7) (R e6 h3);
let h23:=f2 (L e33 h9) (L e9 h2);
let h19:=f1 (L e23 h7) (R e51 h23);
let h10:=f0 (R e39 h19) (L e26 h8);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f1 (L e38 h10) (R e42 h24);
let h5:=f0 (R e16 h11) (R e15 h8);
let h22:=f2 (L e32 h9) (L e41 h11);
B (L e17 h5) (L e12 h4) (L e54 h22)) (fun h7=>let h20:=f1 (L e31 h9) (L e24 h7);
let h10:=f0 (R e40 h20) (L e26 h8);
let h19:=f1 (L e39 h10) (L e23 h7);
let h23:=f2 (L e33 h9) (L e51 h19);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f1 (L e38 h10) (R e42 h24);
let h5:=f0 (R e16 h11) (R e15 h8);
let h22:=f2 (L e32 h9) (L e41 h11);
B (L e17 h5) (L e12 h4) (L e54 h22))) (fun h6=>s01 (R e6 h3) (fun h2=>let h14:=f2 (L e8 h2) (L e20 h6);
let h15:=f1 (L e28 h9) (L e47 h14);
let h17:=f1 (L e30 h9) (L e48 h14);
let h7:=f2 (L e7 h2) (R e22 h17);
let h20:=f1 (L e31 h9) (L e24 h7);
let h10:=f0 (R e40 h20) (L e26 h8);
let h19:=f1 (L e39 h10) (L e23 h7);
let h23:=f2 (L e9 h2) (L e51 h19);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f1 (L e38 h10) (R e42 h24);
let h5:=f0 (R e16 h11) (R e15 h8);
let h22:=f2 (L e32 h9) (L e41 h11);
B (L e17 h5) (L e12 h4) (L e54 h22)) (fun h2=>let h23:=f2 (L e33 h9) (L e9 h2);
s02 (L e7 h2) (fun h7=>let h19:=f1 (L e23 h7) (R e51 h23);
let h10:=f0 (R e39 h19) (L e26 h8);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f1 (L e38 h10) (R e42 h24);
let h5:=f0 (R e16 h11) (R e15 h8);
let h22:=f2 (L e32 h9) (L e41 h11);
B (L e17 h5) (L e12 h4) (L e54 h22)) (fun h7=>let h17:=f1 (L e30 h9) (L e22 h7);
let h20:=f1 (L e31 h9) (L e24 h7);
let h10:=f0 (R e40 h20) (L e26 h8);
let h19:=f1 (L e39 h10) (L e23 h7);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f1 (L e38 h10) (R e42 h24);
let h5:=f0 (R e16 h11) (R e15 h8);
let h22:=f2 (L e32 h9) (L e41 h11);
B (L e17 h5) (L e12 h4) (L e54 h22))))))) (fun h4=>let h25:=f0 (L e50 h16) (L e12 h4);
let h27:=f1 (L e36 h9) (L e13 h4);
let h12:=f2 (L e3 h1) (R e45 h27);
let h13:=f1 (L e27 h9) (L e43 h12);
let h28:=f1 (L e37 h9) (L e14 h4);
let h5:=f2 (R e17 h25) (R e18 h28);
let h8:=f1 (R e25 h9) (L e15 h5);
s12 (R e11 h9) (fun h3=>s02 (L e26 h8) (fun h10=>let h11:=f1 (L e38 h10) (L e16 h5);
let h22:=f2 (L e32 h9) (L e41 h11);
let h24:=f2 (L e34 h9) (L e42 h11);
let h19:=f1 (L e39 h10) (R e52 h24);
let h23:=f2 (L e33 h9) (L e51 h19);
let h2:=f0 (R e6 h3) (R e9 h23);
let h7:=f2 (L e7 h2) (R e23 h19);
let h17:=f1 (L e30 h9) (L e22 h7);
let h14:=f2 (L e8 h2) (R e48 h17);
let h6:=f0 (L e10 h3) (R e20 h14);
let h15:=f1 (L e28 h9) (L e47 h14);
B (L e21 h6) (L e49 h15) (L e44 h12)) (fun h10=>let h20:=f1 (L e31 h9) (L e40 h10);
s02 (R e6 h3) (fun h2=>let h7:=f2 (L e7 h2) (R e24 h20);
let h17:=f1 (L e30 h9) (L e22 h7);
let h14:=f2 (L e8 h2) (R e48 h17);
let h6:=f0 (L e10 h3) (R e20 h14);
let h15:=f1 (L e28 h9) (L e47 h14);
B (L e21 h6) (L e49 h15) (L e44 h12)) (fun h2=>let h7:=f0 (R e24 h20) (L e7 h2);
let h19:=f1 (L e23 h7) (L e39 h10);
B (L e33 h9) (L e51 h19) (L e9 h2)))) (fun h3=>let h6:=f0 (R e19 h13) (L e10 h3);
let h21:=f1 (L e21 h6) (L e44 h12);
let h15:=f2 (L e28 h9) (R e49 h21);
let h14:=f1 (L e20 h6) (R e47 h15);
let h2:=f0 (R e8 h14) (R e6 h3);
let h17:=f2 (L e30 h9) (L e48 h14);
let h7:=f1 (L e7 h2) (R e22 h17);
let h20:=f2 (L e31 h9) (L e24 h7);
let h10:=f0 (L e26 h8) (R e40 h20);
let h11:=f1 (L e38 h10) (L e16 h5);
let h19:=f2 (L e39 h10) (L e23 h7);
B (L e34 h9) (L e42 h11) (L e52 h19)))) (fun h1=>let h26:=f1 (L e35 h9) (L e5 h1);
s12 (L e28 h9) (fun h15=>s12 (L e32 h9) (fun h22=>s12 (L e27 h9) (fun h13=>let h12:=f0 (R e43 h13) (L e3 h1);
let h21:=f2 (L e44 h12) (L e49 h15);
let h6:=f0 (R e19 h13) (R e21 h21);
let h14:=f2 (L e20 h6) (R e47 h15);
let h17:=f1 (L e30 h9) (L e48 h14);
s02 (R e22 h17) (fun h7=>let h2:=f1 (R e7 h7) (R e8 h14);
let h3:=f2 (R e10 h6) (L e6 h2);
let h23:=f2 (L e33 h9) (L e9 h2);
let h19:=f1 (L e23 h7) (R e51 h23);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f0 (R e41 h22) (R e42 h24);
let h10:=f2 (R e38 h11) (R e39 h19);
let h8:=f1 (R e25 h9) (R e26 h10);
let h5:=f2 (R e16 h11) (R e15 h8);
let h20:=f1 (L e24 h7) (L e40 h10);
let h25:=f0 (L e50 h16) (L e17 h5);
let h4:=f1 (R e12 h25) (L e2 h1);
B (L e37 h9) (L e14 h4) (L e18 h5)) (fun h7=>let h20:=f1 (L e31 h9) (L e24 h7);
s02 (R e40 h20) (fun h10=>let h11:=f2 (L e38 h10) (R e41 h22);
let h19:=f1 (L e39 h10) (L e23 h7);
B (L e34 h9) (L e52 h19) (L e42 h11)) (fun h10=>let h8:=f1 (R e25 h9) (R e26 h10);
let h11:=f0 (R e41 h22) (L e38 h10);
let h5:=f2 (R e16 h11) (R e15 h8);
let h25:=f0 (L e50 h16) (L e17 h5);
let h4:=f1 (R e12 h25) (L e2 h1);
B (L e37 h9) (L e14 h4) (L e18 h5)))) (fun h13=>s12 (L e30 h9) (fun h17=>s12 (R e11 h9) (fun h3=>let h6:=f0 (L e10 h3) (R e19 h13);
let h14:=f2 (L e20 h6) (R e47 h15);
let h2:=f0 (R e6 h3) (R e8 h14);
let h7:=f2 (L e7 h2) (R e22 h17);
let h20:=f1 (L e31 h9) (L e24 h7);
let h21:=f2 (L e21 h6) (L e49 h15);
s02 (R e40 h20) (fun h10=>let h11:=f2 (L e38 h10) (R e41 h22);
let h19:=f1 (L e39 h10) (L e23 h7);
B (L e34 h9) (L e52 h19) (L e42 h11)) (fun h10=>let h8:=f1 (R e25 h9) (R e26 h10);
let h11:=f0 (R e41 h22) (L e38 h10);
let h5:=f2 (R e16 h11) (R e15 h8);
let h25:=f0 (L e50 h16) (L e17 h5);
let h4:=f1 (R e12 h25) (L e2 h1);
B (L e37 h9) (L e14 h4) (L e18 h5))) (fun h3=>s02 (R e22 h17) (fun h7=>let h2:=f1 (R e7 h7) (R e6 h3);
let h23:=f2 (L e33 h9) (L e9 h2);
let h19:=f1 (L e23 h7) (R e51 h23);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f0 (R e41 h22) (R e42 h24);
let h10:=f2 (R e38 h11) (R e39 h19);
let h8:=f1 (R e25 h9) (R e26 h10);
let h5:=f2 (R e16 h11) (R e15 h8);
let h20:=f1 (L e24 h7) (L e40 h10);
let h25:=f0 (L e50 h16) (L e17 h5);
let h4:=f1 (R e12 h25) (L e2 h1);
B (L e37 h9) (L e14 h4) (L e18 h5)) (fun h7=>let h20:=f1 (L e31 h9) (L e24 h7);
s02 (R e40 h20) (fun h10=>let h11:=f2 (L e38 h10) (R e41 h22);
let h19:=f1 (L e39 h10) (L e23 h7);
B (L e34 h9) (L e52 h19) (L e42 h11)) (fun h10=>let h8:=f1 (R e25 h9) (R e26 h10);
let h11:=f0 (R e41 h22) (L e38 h10);
let h5:=f2 (R e16 h11) (R e15 h8);
let h25:=f0 (L e50 h16) (L e17 h5);
let h4:=f1 (R e12 h25) (L e2 h1);
B (L e37 h9) (L e14 h4) (L e18 h5))))) (fun h17=>let h14:=f0 (R e47 h15) (R e48 h17);
let h6:=f1 (R e20 h14) (R e19 h13);
let h3:=f2 (R e11 h9) (R e10 h6);
let h2:=f1 (R e8 h14) (R e6 h3);
let h7:=f0 (L e7 h2) (R e22 h17);
let h23:=f2 (L e33 h9) (L e9 h2);
let h19:=f1 (L e23 h7) (R e51 h23);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f0 (R e41 h22) (R e42 h24);
let h10:=f2 (R e38 h11) (R e39 h19);
let h8:=f1 (R e25 h9) (R e26 h10);
let h5:=f2 (R e16 h11) (R e15 h8);
let h20:=f1 (L e24 h7) (L e40 h10);
let h25:=f0 (L e50 h16) (L e17 h5);
let h4:=f1 (R e12 h25) (L e2 h1);
B (L e37 h9) (L e14 h4) (L e18 h5)))) (fun h22=>let h25:=f0 (L e50 h16) (L e54 h22);
let h4:=f1 (R e12 h25) (L e2 h1);
let h27:=f2 (L e36 h9) (L e13 h4);
let h28:=f2 (L e37 h9) (L e14 h4);
let h5:=f1 (R e17 h25) (R e18 h28);
let h8:=f2 (R e25 h9) (L e15 h5);
let h11:=f0 (L e16 h5) (R e41 h22);
let h10:=f1 (R e38 h11) (L e26 h8);
let h20:=f2 (L e31 h9) (L e40 h10);
s01 (R e24 h20) (fun h7=>let h19:=f2 (L e23 h7) (L e39 h10);
let h23:=f1 (L e33 h9) (L e51 h19);
let h2:=f2 (R e7 h7) (R e9 h23);
let h3:=f1 (R e11 h9) (L e6 h2);
let h14:=f0 (R e47 h15) (L e8 h2);
let h6:=f2 (R e20 h14) (L e10 h3);
let h13:=f1 (L e27 h9) (L e19 h6);
let h12:=f0 (R e43 h13) (L e3 h1);
B (L e44 h12) (L e49 h15) (L e21 h6)) (fun h7=>let h17:=f2 (L e30 h9) (L e22 h7);
let h14:=f0 (R e47 h15) (R e48 h17);
let h2:=f2 (R e8 h14) (R e7 h7);
let h3:=f1 (R e11 h9) (L e6 h2);
let h6:=f2 (R e20 h14) (L e10 h3);
let h13:=f1 (L e27 h9) (L e19 h6);
let h12:=f0 (R e43 h13) (L e3 h1);
B (L e44 h12) (L e49 h15) (L e21 h6)))) (fun h15=>let h21:=f0 (R e53 h26) (L e49 h15);
let h12:=f1 (R e44 h21) (L e3 h1);
let h13:=f2 (L e27 h9) (L e43 h12);
let h6:=f1 (R e21 h21) (R e19 h13);
let h3:=f2 (R e11 h9) (R e10 h6);
let h14:=f0 (L e20 h6) (R e47 h15);
let h2:=f1 (R e8 h14) (R e6 h3);
let h23:=f2 (L e33 h9) (L e9 h2);
let h27:=f2 (L e36 h9) (L e45 h12);
s12 (L e31 h9) (fun h20=>s02 (R e40 h20) (fun h10=>let h19:=f1 (L e39 h10) (R e51 h23);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f1 (L e38 h10) (R e42 h24);
let h22:=f2 (L e32 h9) (L e41 h11);
let h25:=f0 (L e50 h16) (L e54 h22);
let h4:=f1 (R e12 h25) (L e2 h1);
let h5:=f2 (R e17 h25) (R e16 h11);
B (L e37 h9) (L e14 h4) (L e18 h5)) (fun h10=>let h8:=f1 (R e25 h9) (R e26 h10);
s01 (L e2 h1) (fun h4=>let h25:=f2 (L e12 h4) (L e50 h16);
let h5:=f0 (R e15 h8) (R e17 h25);
let h11:=f1 (L e16 h5) (L e38 h10);
B (L e32 h9) (L e41 h11) (R e54 h25)) (fun h4=>let h28:=f2 (L e37 h9) (L e14 h4);
let h5:=f0 (R e15 h8) (R e18 h28);
let h11:=f1 (L e16 h5) (L e38 h10);
let h22:=f2 (L e32 h9) (L e41 h11);
B (L e17 h5) (L e12 h4) (L e54 h22)))) (fun h20=>let h7:=f0 (L e7 h2) (R e24 h20);
let h19:=f1 (L e23 h7) (R e51 h23);
let h10:=f0 (R e39 h19) (R e40 h20);
let h24:=f2 (L e34 h9) (L e52 h19);
let h11:=f1 (L e38 h10) (R e42 h24);
let h22:=f2 (L e32 h9) (L e41 h11);
let h25:=f0 (L e50 h16) (L e54 h22);
let h4:=f1 (R e12 h25) (L e2 h1);
let h5:=f2 (R e17 h25) (R e16 h11);
B (L e37 h9) (L e14 h4) (L e18 h5))))
  )
