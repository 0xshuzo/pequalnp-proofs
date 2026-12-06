theorem PEqualNP.Outside.L_lib_27374 : (∀ (E : List (Nat × Nat)),
  E = [(0, 10), (0, 24), (1, 21), (1, 23), (1, 24), (1, 26), (2, 13), (2, 14), (2, 22), (2, 27), (3, 10), (3, 12), (3, 15), (3, 30), (4, 7), (4, 24), (4, 27), (5, 7), (5, 13), (5, 27), (6, 7), (6, 13), (6, 15), (6, 27), (6, 30), (7, 25), (7, 29), (8, 23), (8, 24), (8, 27), (9, 11), (9, 13), (9, 14), (9, 15), (9, 18), (9, 22), (9, 28), (10, 18), (10, 27), (11, 14), (11, 16), (11, 22), (11, 27), (12, 17), (12, 27), (14, 25), (15, 18), (16, 20), (16, 21), (16, 24), (16, 26), (17, 20), (17, 26), (17, 30), (18, 19), (18, 28), (19, 23), (19, 25), (19, 27), (20, 27), (21, 22), (21, 28), (23, 28), (24, 27), (24, 29), (25, 30), (26, 29), (29, 30)] →
  ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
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
  have ⟨he55, h⟩ := mem_step h
  have ⟨he56, h⟩ := mem_step h
  have ⟨he57, h⟩ := mem_step h
  have ⟨he58, h⟩ := mem_step h
  have ⟨he59, h⟩ := mem_step h
  have ⟨he60, h⟩ := mem_step h
  have ⟨he61, h⟩ := mem_step h
  have ⟨he62, h⟩ := mem_step h
  have ⟨he63, h⟩ := mem_step h
  have ⟨he64, h⟩ := mem_step h
  have ⟨he65, h⟩ := mem_step h
  have ⟨he66, h⟩ := mem_step h
  have ⟨he67, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 24) (col 27) (col v)
  have e0 : c 0 ≠ c 10 := perm_ne he63 he0
  have e1 : c 0 ≠ c 24 := perm_ne he63 he1
  have e2 : c 1 ≠ c 21 := perm_ne he63 he2
  have e3 : c 1 ≠ c 23 := perm_ne he63 he3
  have e4 : c 1 ≠ c 24 := perm_ne he63 he4
  have e5 : c 1 ≠ c 26 := perm_ne he63 he5
  have e6 : c 2 ≠ c 13 := perm_ne he63 he6
  have e7 : c 2 ≠ c 14 := perm_ne he63 he7
  have e8 : c 2 ≠ c 22 := perm_ne he63 he8
  have e9 : c 2 ≠ c 27 := perm_ne he63 he9
  have e10 : c 3 ≠ c 10 := perm_ne he63 he10
  have e11 : c 3 ≠ c 12 := perm_ne he63 he11
  have e12 : c 3 ≠ c 15 := perm_ne he63 he12
  have e13 : c 3 ≠ c 30 := perm_ne he63 he13
  have e14 : c 4 ≠ c 7 := perm_ne he63 he14
  have e15 : c 4 ≠ c 24 := perm_ne he63 he15
  have e16 : c 4 ≠ c 27 := perm_ne he63 he16
  have e17 : c 5 ≠ c 7 := perm_ne he63 he17
  have e18 : c 5 ≠ c 13 := perm_ne he63 he18
  have e19 : c 5 ≠ c 27 := perm_ne he63 he19
  have e20 : c 6 ≠ c 7 := perm_ne he63 he20
  have e21 : c 6 ≠ c 13 := perm_ne he63 he21
  have e22 : c 6 ≠ c 15 := perm_ne he63 he22
  have e23 : c 6 ≠ c 27 := perm_ne he63 he23
  have e24 : c 6 ≠ c 30 := perm_ne he63 he24
  have e25 : c 7 ≠ c 25 := perm_ne he63 he25
  have e26 : c 7 ≠ c 29 := perm_ne he63 he26
  have e27 : c 8 ≠ c 23 := perm_ne he63 he27
  have e28 : c 8 ≠ c 24 := perm_ne he63 he28
  have e29 : c 8 ≠ c 27 := perm_ne he63 he29
  have e30 : c 9 ≠ c 11 := perm_ne he63 he30
  have e31 : c 9 ≠ c 13 := perm_ne he63 he31
  have e32 : c 9 ≠ c 14 := perm_ne he63 he32
  have e33 : c 9 ≠ c 15 := perm_ne he63 he33
  have e34 : c 9 ≠ c 18 := perm_ne he63 he34
  have e35 : c 9 ≠ c 22 := perm_ne he63 he35
  have e36 : c 9 ≠ c 28 := perm_ne he63 he36
  have e37 : c 10 ≠ c 18 := perm_ne he63 he37
  have e38 : c 10 ≠ c 27 := perm_ne he63 he38
  have e39 : c 11 ≠ c 14 := perm_ne he63 he39
  have e40 : c 11 ≠ c 16 := perm_ne he63 he40
  have e41 : c 11 ≠ c 22 := perm_ne he63 he41
  have e42 : c 11 ≠ c 27 := perm_ne he63 he42
  have e43 : c 12 ≠ c 17 := perm_ne he63 he43
  have e44 : c 12 ≠ c 27 := perm_ne he63 he44
  have e45 : c 14 ≠ c 25 := perm_ne he63 he45
  have e46 : c 15 ≠ c 18 := perm_ne he63 he46
  have e47 : c 16 ≠ c 20 := perm_ne he63 he47
  have e48 : c 16 ≠ c 21 := perm_ne he63 he48
  have e49 : c 16 ≠ c 24 := perm_ne he63 he49
  have e50 : c 16 ≠ c 26 := perm_ne he63 he50
  have e51 : c 17 ≠ c 20 := perm_ne he63 he51
  have e52 : c 17 ≠ c 26 := perm_ne he63 he52
  have e53 : c 17 ≠ c 30 := perm_ne he63 he53
  have e54 : c 18 ≠ c 19 := perm_ne he63 he54
  have e55 : c 18 ≠ c 28 := perm_ne he63 he55
  have e56 : c 19 ≠ c 23 := perm_ne he63 he56
  have e57 : c 19 ≠ c 25 := perm_ne he63 he57
  have e58 : c 19 ≠ c 27 := perm_ne he63 he58
  have e59 : c 20 ≠ c 27 := perm_ne he63 he59
  have e60 : c 21 ≠ c 22 := perm_ne he63 he60
  have e61 : c 21 ≠ c 28 := perm_ne he63 he61
  have e62 : c 23 ≠ c 28 := perm_ne he63 he62
  have e64 : c 24 ≠ c 29 := perm_ne he63 he64
  have e65 : c 25 ≠ c 30 := perm_ne he63 he65
  have e66 : c 26 ≠ c 29 := perm_ne he63 he66
  have e67 : c 29 ≠ c 30 := perm_ne he63 he67
  have h24 : c 24 = 0 := perm_a _ _
  have h27 : c 27 = 1 := perm_b he63
  exact (
let h4:=f2 (R e15 h24) (R e16 h27);
let h8:=f2 (R e28 h24) (R e29 h27);
s02 (R e23 h27) (fun h6=>let h7:=f1 (L e20 h6) (L e14 h4);
let h29:=f2 (L e64 h24) (L e26 h7);
let h30:=f1 (L e24 h6) (L e67 h29);
s12 (R e49 h24) (fun h16=>let h26:=f0 (L e50 h16) (R e66 h29);
let h17:=f2 (R e52 h26) (R e53 h30);
let h20:=f0 (L e47 h16) (L e51 h17);
let h12:=f0 (R e44 h27) (R e43 h17);
let h3:=f2 (R e11 h12) (R e13 h30);
let h10:=f0 (R e38 h27) (L e10 h3);
let h15:=f1 (L e22 h6) (L e12 h3);
let h18:=f2 (L e37 h10) (L e46 h15);
let h19:=f0 (R e58 h27) (L e54 h18);
let h23:=f1 (L e56 h19) (L e27 h8);
let h25:=f2 (L e57 h19) (L e25 h7);
let h28:=f0 (L e62 h23) (L e55 h18);
let h1:=f2 (R e4 h24) (R e3 h23);
B (R e36 h28) (R e33 h15) (R e34 h18)) (fun h16=>let h11:=f0 (R e42 h27) (R e40 h16);
let h20:=f0 (R e59 h27) (L e47 h16);
let h17:=f2 (R e51 h20) (R e53 h30);
let h12:=f0 (R e44 h27) (R e43 h17);
let h3:=f2 (R e11 h12) (R e13 h30);
let h10:=f0 (R e38 h27) (L e10 h3);
let h15:=f1 (L e22 h6) (L e12 h3);
let h18:=f2 (L e37 h10) (L e46 h15);
let h19:=f0 (R e58 h27) (L e54 h18);
let h23:=f1 (L e56 h19) (L e27 h8);
let h25:=f2 (L e57 h19) (L e25 h7);
let h28:=f0 (L e62 h23) (L e55 h18);
let h1:=f2 (R e4 h24) (R e3 h23);
B (R e30 h11) (R e33 h15) (R e34 h18))) (fun h6=>s01 (L e14 h4) (fun h7=>let h5:=f2 (R e17 h7) (R e19 h27);
s01 (L e24 h6) (fun h30=>s02 (R e38 h27) (fun h10=>s12 (L e37 h10) (fun h18=>let h15:=f0 (R e46 h18) (L e22 h6);
let h9:=f2 (R e33 h15) (R e34 h18);
let h11:=f0 (R e42 h27) (L e30 h9);
let h14:=f1 (L e39 h11) (L e32 h9);
let h22:=f1 (L e41 h11) (L e35 h9);
let h25:=f2 (L e25 h7) (L e45 h14);
let h28:=f0 (L e55 h18) (L e36 h9);
let h19:=f0 (L e54 h18) (R e57 h25);
let h21:=f2 (R e61 h28) (R e60 h22);
let h23:=f1 (L e56 h19) (L e27 h8);
B (R e4 h24) (R e3 h23) (R e2 h21)) (fun h18=>let h19:=f0 (R e58 h27) (L e54 h18);
let h23:=f1 (L e56 h19) (L e27 h8);
let h28:=f0 (L e62 h23) (L e55 h18);
let h1:=f2 (R e4 h24) (R e3 h23);
let h9:=f1 (R e36 h28) (R e34 h18);
let h13:=f0 (L e31 h9) (L e18 h5);
let h15:=f0 (L e33 h9) (L e22 h6);
let h21:=f1 (R e61 h28) (L e2 h1);
let h2:=f2 (R e6 h13) (R e9 h27);
let h14:=f0 (L e32 h9) (L e7 h2);
let h16:=f2 (R e49 h24) (R e48 h21);
let h20:=f0 (R e59 h27) (L e47 h16);
let h22:=f0 (L e35 h9) (L e8 h2);
B (R e39 h14) (L e30 h9) (R e40 h16))) (fun h10=>let h0:=f1 (R e1 h24) (R e0 h10);
let h3:=f1 (R e13 h30) (R e10 h10);
let h15:=f0 (L e12 h3) (L e22 h6);
let h18:=f1 (L e46 h15) (L e37 h10);
let h9:=f2 (R e33 h15) (R e34 h18);
let h11:=f0 (R e42 h27) (L e30 h9);
let h14:=f1 (L e39 h11) (L e32 h9);
let h22:=f1 (L e41 h11) (L e35 h9);
let h25:=f2 (L e25 h7) (L e45 h14);
let h28:=f0 (L e55 h18) (L e36 h9);
let h19:=f0 (L e54 h18) (R e57 h25);
let h21:=f2 (R e61 h28) (R e60 h22);
let h23:=f1 (L e56 h19) (L e27 h8);
B (R e4 h24) (R e3 h23) (R e2 h21))) (fun h30=>let h25:=f2 (L e25 h7) (R e65 h30);
let h29:=f2 (L e26 h7) (R e67 h30);
let h19:=f0 (R e58 h27) (R e57 h25);
let h23:=f1 (L e56 h19) (L e27 h8);
let h1:=f2 (R e4 h24) (R e3 h23);
s02 (R e42 h27) (fun h11=>let h14:=f1 (L e39 h11) (R e45 h25);
let h9:=f2 (R e30 h11) (R e32 h14);
let h18:=f1 (R e54 h19) (L e34 h9);
let h22:=f1 (L e41 h11) (L e35 h9);
let h28:=f0 (L e55 h18) (L e36 h9);
let h15:=f0 (R e46 h18) (L e22 h6);
B (R e61 h28) (R e60 h22) (L e2 h1)) (fun h11=>let h16:=f1 (R e49 h24) (L e40 h11);
let h21:=f0 (L e48 h16) (L e2 h1);
let h22:=f1 (L e60 h21) (L e41 h11);
let h26:=f0 (L e50 h16) (L e5 h1);
let h28:=f2 (L e61 h21) (L e62 h23);
let h9:=f0 (R e35 h22) (R e30 h11);
let h13:=f1 (L e31 h9) (L e18 h5);
let h14:=f1 (L e32 h9) (L e39 h11);
let h15:=f1 (L e33 h9) (L e22 h6);
let h17:=f2 (R e52 h26) (R e53 h30);
B (L e34 h9) (L e46 h15) (R e55 h28)))) (fun h7=>let h29:=f2 (L e64 h24) (L e26 h7);
s12 (R e4 h24) (fun h1=>let h23:=f0 (L e3 h1) (L e27 h8);
let h26:=f0 (L e5 h1) (R e66 h29);
let h19:=f2 (R e56 h23) (R e58 h27);
let h25:=f0 (L e25 h7) (L e57 h19);
let h30:=f1 (L e65 h25) (L e24 h6);
let h17:=f2 (R e52 h26) (R e53 h30);
let h20:=f0 (R e59 h27) (L e51 h17);
let h12:=f0 (R e44 h27) (R e43 h17);
let h3:=f2 (R e11 h12) (R e13 h30);
let h10:=f0 (R e38 h27) (L e10 h3);
let h18:=f1 (L e37 h10) (R e54 h19);
let h28:=f2 (L e62 h23) (L e55 h18);
let h9:=f0 (R e34 h18) (R e36 h28);
let h11:=f2 (L e30 h9) (R e42 h27);
let h13:=f1 (L e31 h9) (L e21 h6);
let h14:=f1 (L e32 h9) (L e39 h11);
B (L e33 h9) (R e46 h18) (L e12 h3)) (fun h1=>s02 (R e42 h27) (fun h11=>s12 (R e30 h11) (fun h9=>let h13:=f0 (L e31 h9) (L e21 h6);
let h14:=f2 (L e39 h11) (L e32 h9);
let h15:=f0 (L e33 h9) (L e22 h6);
let h18:=f2 (L e46 h15) (L e34 h9);
let h19:=f0 (R e58 h27) (L e54 h18);
let h22:=f2 (L e41 h11) (L e35 h9);
let h23:=f1 (L e56 h19) (L e3 h1);
B (L e57 h19) (L e25 h7) (L e45 h14)) (fun h9=>let h14:=f1 (L e39 h11) (L e32 h9);
let h22:=f1 (L e41 h11) (L e35 h9);
let h21:=f0 (R e60 h22) (L e2 h1);
let h28:=f1 (L e61 h21) (L e36 h9);
let h18:=f0 (R e55 h28) (L e34 h9);
let h19:=f2 (L e54 h18) (R e58 h27);
let h23:=f0 (R e62 h28) (L e3 h1);
let h25:=f0 (L e25 h7) (L e57 h19);
let h30:=f1 (L e65 h25) (L e24 h6);
let h10:=f2 (R e37 h18) (R e38 h27);
let h15:=f1 (R e46 h18) (L e22 h6);
let h0:=f1 (R e1 h24) (R e0 h10);
let h3:=f0 (R e12 h15) (R e10 h10);
let h12:=f2 (L e11 h3) (R e44 h27);
let h17:=f0 (R e53 h30) (L e43 h12);
let h20:=f2 (L e51 h17) (R e59 h27);
let h26:=f1 (L e52 h17) (L e5 h1);
B (L e40 h11) (R e50 h26) (R e47 h20))) (fun h11=>let h16:=f1 (R e49 h24) (L e40 h11);
let h21:=f0 (L e48 h16) (L e2 h1);
let h22:=f1 (L e60 h21) (L e41 h11);
let h26:=f0 (L e50 h16) (L e5 h1);
let h9:=f0 (R e35 h22) (R e30 h11);
let h13:=f1 (L e31 h9) (L e21 h6);
let h14:=f1 (L e32 h9) (L e39 h11);
let h15:=f1 (L e33 h9) (L e22 h6);
let h18:=f2 (L e34 h9) (L e46 h15);
let h19:=f0 (R e58 h27) (L e54 h18);
let h23:=f1 (L e56 h19) (L e3 h1);
let h25:=f2 (L e57 h19) (L e25 h7);
B (L e36 h9) (L e62 h23) (L e55 h18)))))
  )
