import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27574 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 13), (0, 36), (0, 41), (1, 3), (1, 20), (1, 40), (1, 43), (2, 19), (2, 28), (2, 46), (3, 5), (3, 17), (3, 18), (3, 27), (4, 6), (4, 24), (4, 26), (4, 27), (5, 32), (5, 42), (6, 8), (6, 13), (6, 33), (7, 25), (7, 27), (7, 30), (7, 37), (8, 22), (8, 24), (9, 25), (9, 33), (9, 37), (10, 27), (10, 34), (10, 35), (10, 44), (10, 45), (11, 13), (11, 22), (11, 24), (11, 33), (12, 15), (12, 32), (12, 40), (12, 43), (13, 23), (14, 15), (14, 34), (15, 17), (15, 27), (15, 38), (16, 19), (16, 28), (16, 31), (17, 20), (17, 32), (18, 40), (18, 42), (19, 26), (19, 41), (20, 32), (20, 37), (20, 38), (21, 29), (21, 34), (21, 35), (21, 36), (22, 34), (22, 36), (23, 24), (23, 26), (23, 41), (25, 30), (25, 37), (25, 38), (25, 45), (26, 31), (27, 30), (27, 33), (28, 29), (28, 35), (28, 44), (29, 46), (30, 38), (31, 43), (31, 44), (32, 39), (33, 34), (36, 46), (37, 43), (39, 40), (39, 41), (39, 42), (39, 45), (41, 46)] →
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
  have ⟨he68, h⟩ := mem_step h
  have ⟨he69, h⟩ := mem_step h
  have ⟨he70, h⟩ := mem_step h
  have ⟨he71, h⟩ := mem_step h
  have ⟨he72, h⟩ := mem_step h
  have ⟨he73, h⟩ := mem_step h
  have ⟨he74, h⟩ := mem_step h
  have ⟨he75, h⟩ := mem_step h
  have ⟨he76, h⟩ := mem_step h
  have ⟨he77, h⟩ := mem_step h
  have ⟨he78, h⟩ := mem_step h
  have ⟨he79, h⟩ := mem_step h
  have ⟨he80, h⟩ := mem_step h
  have ⟨he81, h⟩ := mem_step h
  have ⟨he82, h⟩ := mem_step h
  have ⟨he83, h⟩ := mem_step h
  have ⟨he84, h⟩ := mem_step h
  have ⟨he85, h⟩ := mem_step h
  have ⟨he86, h⟩ := mem_step h
  have ⟨he87, h⟩ := mem_step h
  have ⟨he88, h⟩ := mem_step h
  have ⟨he89, h⟩ := mem_step h
  have ⟨he90, h⟩ := mem_step h
  have ⟨he91, h⟩ := mem_step h
  have ⟨he92, h⟩ := mem_step h
  have ⟨he93, h⟩ := mem_step h
  have ⟨he94, h⟩ := mem_step h
  have ⟨he95, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 4) (col 27) (col v)
  have e0 : c 0 ≠ c 8 := perm_ne he18 he0
  have e1 : c 0 ≠ c 13 := perm_ne he18 he1
  have e2 : c 0 ≠ c 36 := perm_ne he18 he2
  have e3 : c 0 ≠ c 41 := perm_ne he18 he3
  have e4 : c 1 ≠ c 3 := perm_ne he18 he4
  have e5 : c 1 ≠ c 20 := perm_ne he18 he5
  have e6 : c 1 ≠ c 40 := perm_ne he18 he6
  have e7 : c 1 ≠ c 43 := perm_ne he18 he7
  have e8 : c 2 ≠ c 19 := perm_ne he18 he8
  have e9 : c 2 ≠ c 28 := perm_ne he18 he9
  have e10 : c 2 ≠ c 46 := perm_ne he18 he10
  have e11 : c 3 ≠ c 5 := perm_ne he18 he11
  have e12 : c 3 ≠ c 17 := perm_ne he18 he12
  have e13 : c 3 ≠ c 18 := perm_ne he18 he13
  have e14 : c 3 ≠ c 27 := perm_ne he18 he14
  have e15 : c 4 ≠ c 6 := perm_ne he18 he15
  have e16 : c 4 ≠ c 24 := perm_ne he18 he16
  have e17 : c 4 ≠ c 26 := perm_ne he18 he17
  have e19 : c 5 ≠ c 32 := perm_ne he18 he19
  have e20 : c 5 ≠ c 42 := perm_ne he18 he20
  have e21 : c 6 ≠ c 8 := perm_ne he18 he21
  have e22 : c 6 ≠ c 13 := perm_ne he18 he22
  have e23 : c 6 ≠ c 33 := perm_ne he18 he23
  have e24 : c 7 ≠ c 25 := perm_ne he18 he24
  have e25 : c 7 ≠ c 27 := perm_ne he18 he25
  have e26 : c 7 ≠ c 30 := perm_ne he18 he26
  have e27 : c 7 ≠ c 37 := perm_ne he18 he27
  have e28 : c 8 ≠ c 22 := perm_ne he18 he28
  have e29 : c 8 ≠ c 24 := perm_ne he18 he29
  have e30 : c 9 ≠ c 25 := perm_ne he18 he30
  have e31 : c 9 ≠ c 33 := perm_ne he18 he31
  have e32 : c 9 ≠ c 37 := perm_ne he18 he32
  have e33 : c 10 ≠ c 27 := perm_ne he18 he33
  have e34 : c 10 ≠ c 34 := perm_ne he18 he34
  have e35 : c 10 ≠ c 35 := perm_ne he18 he35
  have e36 : c 10 ≠ c 44 := perm_ne he18 he36
  have e37 : c 10 ≠ c 45 := perm_ne he18 he37
  have e38 : c 11 ≠ c 13 := perm_ne he18 he38
  have e39 : c 11 ≠ c 22 := perm_ne he18 he39
  have e40 : c 11 ≠ c 24 := perm_ne he18 he40
  have e41 : c 11 ≠ c 33 := perm_ne he18 he41
  have e42 : c 12 ≠ c 15 := perm_ne he18 he42
  have e43 : c 12 ≠ c 32 := perm_ne he18 he43
  have e44 : c 12 ≠ c 40 := perm_ne he18 he44
  have e45 : c 12 ≠ c 43 := perm_ne he18 he45
  have e46 : c 13 ≠ c 23 := perm_ne he18 he46
  have e47 : c 14 ≠ c 15 := perm_ne he18 he47
  have e48 : c 14 ≠ c 34 := perm_ne he18 he48
  have e49 : c 15 ≠ c 17 := perm_ne he18 he49
  have e50 : c 15 ≠ c 27 := perm_ne he18 he50
  have e51 : c 15 ≠ c 38 := perm_ne he18 he51
  have e52 : c 16 ≠ c 19 := perm_ne he18 he52
  have e53 : c 16 ≠ c 28 := perm_ne he18 he53
  have e54 : c 16 ≠ c 31 := perm_ne he18 he54
  have e55 : c 17 ≠ c 20 := perm_ne he18 he55
  have e56 : c 17 ≠ c 32 := perm_ne he18 he56
  have e57 : c 18 ≠ c 40 := perm_ne he18 he57
  have e58 : c 18 ≠ c 42 := perm_ne he18 he58
  have e59 : c 19 ≠ c 26 := perm_ne he18 he59
  have e60 : c 19 ≠ c 41 := perm_ne he18 he60
  have e61 : c 20 ≠ c 32 := perm_ne he18 he61
  have e62 : c 20 ≠ c 37 := perm_ne he18 he62
  have e63 : c 20 ≠ c 38 := perm_ne he18 he63
  have e64 : c 21 ≠ c 29 := perm_ne he18 he64
  have e65 : c 21 ≠ c 34 := perm_ne he18 he65
  have e66 : c 21 ≠ c 35 := perm_ne he18 he66
  have e67 : c 21 ≠ c 36 := perm_ne he18 he67
  have e68 : c 22 ≠ c 34 := perm_ne he18 he68
  have e69 : c 22 ≠ c 36 := perm_ne he18 he69
  have e70 : c 23 ≠ c 24 := perm_ne he18 he70
  have e71 : c 23 ≠ c 26 := perm_ne he18 he71
  have e72 : c 23 ≠ c 41 := perm_ne he18 he72
  have e73 : c 25 ≠ c 30 := perm_ne he18 he73
  have e74 : c 25 ≠ c 37 := perm_ne he18 he74
  have e75 : c 25 ≠ c 38 := perm_ne he18 he75
  have e76 : c 25 ≠ c 45 := perm_ne he18 he76
  have e77 : c 26 ≠ c 31 := perm_ne he18 he77
  have e78 : c 27 ≠ c 30 := perm_ne he18 he78
  have e79 : c 27 ≠ c 33 := perm_ne he18 he79
  have e80 : c 28 ≠ c 29 := perm_ne he18 he80
  have e81 : c 28 ≠ c 35 := perm_ne he18 he81
  have e82 : c 28 ≠ c 44 := perm_ne he18 he82
  have e83 : c 29 ≠ c 46 := perm_ne he18 he83
  have e84 : c 30 ≠ c 38 := perm_ne he18 he84
  have e85 : c 31 ≠ c 43 := perm_ne he18 he85
  have e86 : c 31 ≠ c 44 := perm_ne he18 he86
  have e87 : c 32 ≠ c 39 := perm_ne he18 he87
  have e88 : c 33 ≠ c 34 := perm_ne he18 he88
  have e89 : c 36 ≠ c 46 := perm_ne he18 he89
  have e90 : c 37 ≠ c 43 := perm_ne he18 he90
  have e91 : c 39 ≠ c 40 := perm_ne he18 he91
  have e92 : c 39 ≠ c 41 := perm_ne he18 he92
  have e93 : c 39 ≠ c 42 := perm_ne he18 he93
  have e94 : c 39 ≠ c 45 := perm_ne he18 he94
  have e95 : c 41 ≠ c 46 := perm_ne he18 he95
  have h4 : c 4 = 0 := perm_a _ _
  have h27 : c 27 = 1 := perm_b he18
  exact (
s02 (R e25 h27) (fun h7=>let h30:=f2 (L e26 h7) (L e78 h27);
let h25:=f1 (L e24 h7) (R e73 h30);
let h37:=f2 (L e27 h7) (L e74 h25);
let h9:=f0 (R e30 h25) (R e32 h37);
let h33:=f2 (L e31 h9) (L e79 h27);
let h6:=f1 (L e15 h4) (R e23 h33);
let h38:=f0 (L e75 h25) (L e84 h30);
let h15:=f2 (R e51 h38) (R e50 h27);
let h20:=f1 (R e63 h38) (R e62 h37);
let h17:=f0 (R e55 h20) (L e49 h15);
let h3:=f2 (R e12 h17) (R e14 h27);
let h1:=f0 (R e5 h20) (R e4 h3);
let h32:=f2 (L e56 h17) (L e61 h20);
let h43:=f1 (L e7 h1) (L e90 h37);
let h12:=f0 (R e45 h43) (R e42 h15);
s02 (L e21 h6) (fun h8=>s12 (R e0 h8) (fun h0=>s01 (L e87 h32) (fun h39=>let h41:=f2 (L e92 h39) (L e3 h0);
let h45:=f2 (L e94 h39) (L e76 h25);
let h10:=f0 (R e33 h27) (R e37 h45);
let h34:=f1 (L e34 h10) (L e88 h33);
let h14:=f0 (R e48 h34) (R e47 h15);
let h22:=f2 (L e28 h8) (R e68 h34);
let h36:=f0 (L e2 h0) (L e69 h22);
let h21:=f2 (R e67 h36) (R e65 h34);
let h35:=f1 (L e35 h10) (L e66 h21);
let h46:=f1 (L e89 h36) (L e95 h41);
let h29:=f0 (R e83 h46) (L e64 h21);
let h28:=f2 (R e80 h29) (R e81 h35);
let h2:=f0 (R e10 h46) (R e9 h28);
let h19:=f1 (L e8 h2) (R e60 h41);
let h16:=f0 (R e52 h19) (R e53 h28);
let h26:=f2 (L e17 h4) (L e59 h19);
B (L e54 h16) (R e85 h43) (L e77 h26)) (fun h39=>let h40:=f2 (L e6 h1) (L e91 h39);
s02 (L e2 h0) (fun h36=>s02 (R e33 h27) (fun h10=>let h34:=f1 (L e34 h10) (L e88 h33);
let h14:=f0 (R e48 h34) (R e47 h15);
let h21:=f2 (R e67 h36) (R e65 h34);
let h22:=f2 (L e28 h8) (R e68 h34);
let h35:=f1 (L e35 h10) (L e66 h21);
let h45:=f2 (L e37 h10) (L e76 h25);
s02 (R e81 h35) (fun h28=>let h29:=f1 (L e80 h28) (L e64 h21);
let h46:=f2 (L e89 h36) (L e83 h29);
let h2:=f1 (R e9 h28) (R e10 h46);
let h41:=f0 (L e3 h0) (R e95 h46);
let h19:=f2 (R e60 h41) (L e8 h2);
let h16:=f1 (R e53 h28) (R e52 h19);
let h26:=f1 (L e17 h4) (L e59 h19);
let h23:=f2 (R e72 h41) (R e71 h26);
let h13:=f0 (L e1 h0) (R e46 h23);
let h11:=f1 (R e38 h13) (R e39 h22);
B (L e16 h4) (L e40 h11) (L e70 h23)) (fun h28=>let h44:=f1 (L e36 h10) (L e82 h28);
s01 (R e9 h28) (fun h2=>s01 (R e53 h28) (fun h16=>let h31:=f2 (L e54 h16) (R e85 h43);
let h26:=f1 (L e17 h4) (R e77 h31);
let h19:=f2 (L e8 h2) (R e59 h26);
let h41:=f0 (L e3 h0) (L e60 h19);
let h23:=f2 (R e72 h41) (R e71 h26);
let h13:=f0 (L e1 h0) (R e46 h23);
let h11:=f1 (R e38 h13) (R e39 h22);
B (L e16 h4) (L e40 h11) (L e70 h23)) (fun h16=>let h19:=f2 (L e8 h2) (L e52 h16);
let h26:=f1 (L e17 h4) (L e59 h19);
let h41:=f0 (L e3 h0) (L e60 h19);
let h23:=f2 (R e72 h41) (R e71 h26);
let h13:=f0 (L e1 h0) (R e46 h23);
let h11:=f1 (R e38 h13) (R e39 h22);
B (L e16 h4) (L e40 h11) (L e70 h23))) (fun h2=>let h46:=f2 (L e89 h36) (L e10 h2);
let h41:=f0 (L e3 h0) (R e95 h46);
let h19:=f2 (R e60 h41) (L e8 h2);
let h26:=f1 (L e17 h4) (L e59 h19);
let h23:=f2 (R e72 h41) (R e71 h26);
let h13:=f0 (L e1 h0) (R e46 h23);
let h11:=f1 (R e38 h13) (R e39 h22);
B (L e16 h4) (L e40 h11) (L e70 h23)))) (fun h10=>let h45:=f0 (L e76 h25) (L e37 h10);
s02 (L e1 h0) (fun h13=>let h11:=f1 (R e38 h13) (R e41 h33);
let h22:=f2 (L e28 h8) (L e39 h11);
let h24:=f2 (L e16 h4) (L e40 h11);
let h23:=f1 (L e46 h13) (R e70 h24);
let h26:=f2 (L e17 h4) (L e71 h23);
let h31:=f0 (R e85 h43) (L e77 h26);
let h44:=f1 (L e86 h31) (L e36 h10);
s12 (R e54 h31) (fun h16=>let h19:=f0 (L e52 h16) (R e59 h26);
let h41:=f2 (L e60 h19) (L e3 h0);
let h46:=f1 (L e89 h36) (L e95 h41);
let h2:=f2 (R e8 h19) (R e10 h46);
let h28:=f0 (L e53 h16) (L e9 h2);
let h29:=f2 (L e80 h28) (R e83 h46);
let h21:=f1 (R e67 h36) (R e64 h29);
B (L e81 h28) (L e66 h21) (L e35 h10)) (fun h16=>let h28:=f0 (R e82 h44) (L e53 h16);
let h35:=f1 (L e81 h28) (L e35 h10);
let h21:=f2 (R e67 h36) (R e66 h35);
let h29:=f1 (L e80 h28) (L e64 h21);
let h46:=f2 (L e89 h36) (L e83 h29);
let h2:=f1 (R e9 h28) (R e10 h46);
let h19:=f0 (L e8 h2) (L e52 h16);
B (L e60 h19) (L e3 h0) (R e95 h46))) (fun h13=>s02 (R e85 h43) (fun h31=>let h44:=f1 (L e86 h31) (L e36 h10);
s02 (R e82 h44) (fun h28=>let h35:=f1 (L e81 h28) (L e35 h10);
let h21:=f2 (R e67 h36) (R e66 h35);
let h29:=f1 (L e80 h28) (L e64 h21);
let h46:=f2 (L e89 h36) (L e83 h29);
let h2:=f1 (R e9 h28) (R e10 h46);
let h41:=f0 (L e3 h0) (R e95 h46);
let h19:=f2 (R e60 h41) (L e8 h2);
let h16:=f1 (R e53 h28) (R e52 h19);
let h23:=f1 (R e72 h41) (L e46 h13);
B (L e17 h4) (L e71 h23) (L e59 h19)) (fun h28=>let h16:=f1 (R e54 h31) (R e53 h28);
s01 (R e9 h28) (fun h2=>let h19:=f2 (L e8 h2) (L e52 h16);
let h26:=f1 (L e17 h4) (L e59 h19);
let h23:=f0 (R e71 h26) (L e46 h13);
B (L e72 h23) (L e3 h0) (L e60 h19)) (fun h2=>let h46:=f2 (L e89 h36) (L e10 h2);
let h41:=f0 (L e3 h0) (R e95 h46);
let h19:=f2 (R e60 h41) (L e8 h2);
let h23:=f1 (R e72 h41) (L e46 h13);
B (L e17 h4) (L e71 h23) (L e59 h19)))) (fun h31=>let h26:=f1 (L e17 h4) (R e77 h31);
let h23:=f0 (R e71 h26) (L e46 h13);
let h41:=f2 (L e72 h23) (L e3 h0);
let h19:=f0 (R e59 h26) (R e60 h41);
let h16:=f1 (R e52 h19) (R e54 h31);
let h46:=f1 (L e89 h36) (L e95 h41);
let h2:=f2 (R e8 h19) (R e10 h46);
let h28:=f0 (L e53 h16) (L e9 h2);
let h29:=f2 (L e80 h28) (R e83 h46);
let h21:=f1 (R e67 h36) (R e64 h29);
B (L e81 h28) (L e66 h21) (L e35 h10))))) (fun h36=>let h22:=f1 (L e28 h8) (R e69 h36);
let h11:=f0 (R e39 h22) (R e41 h33);
let h13:=f2 (L e38 h11) (L e1 h0);
let h34:=f0 (L e68 h22) (L e88 h33);
let h10:=f2 (R e34 h34) (R e33 h27);
let h14:=f1 (R e48 h34) (R e47 h15);
let h21:=f1 (R e65 h34) (R e67 h36);
let h35:=f0 (L e66 h21) (L e35 h10);
let h45:=f0 (L e76 h25) (L e37 h10);
s02 (R e85 h43) (fun h31=>let h44:=f1 (L e86 h31) (L e36 h10);
let h28:=f2 (R e81 h35) (R e82 h44);
let h16:=f1 (R e54 h31) (R e53 h28);
let h29:=f0 (L e64 h21) (L e80 h28);
let h46:=f1 (L e83 h29) (L e89 h36);
let h2:=f0 (R e10 h46) (R e9 h28);
let h19:=f2 (L e8 h2) (L e52 h16);
let h26:=f1 (L e17 h4) (L e59 h19);
let h23:=f0 (R e71 h26) (L e46 h13);
B (L e72 h23) (L e3 h0) (L e60 h19)) (fun h31=>let h26:=f1 (L e17 h4) (R e77 h31);
let h23:=f0 (R e71 h26) (L e46 h13);
let h41:=f2 (L e72 h23) (L e3 h0);
let h19:=f0 (R e59 h26) (R e60 h41);
let h16:=f1 (R e52 h19) (R e54 h31);
let h28:=f2 (R e81 h35) (L e53 h16);
let h2:=f1 (R e8 h19) (R e9 h28);
let h29:=f0 (L e64 h21) (L e80 h28);
B (L e83 h29) (L e10 h2) (L e89 h36))))) (fun h0=>let h13:=f0 (L e22 h6) (L e1 h0);
let h11:=f1 (R e38 h13) (R e41 h33);
let h22:=f2 (L e28 h8) (L e39 h11);
let h24:=f2 (L e16 h4) (L e40 h11);
let h23:=f1 (L e46 h13) (R e70 h24);
let h26:=f2 (L e17 h4) (L e71 h23);
let h31:=f0 (R e85 h43) (L e77 h26);
let h41:=f0 (L e72 h23) (L e3 h0);
let h19:=f1 (R e60 h41) (R e59 h26);
let h16:=f2 (R e54 h31) (R e52 h19);
let h39:=f1 (R e92 h41) (L e87 h32);
let h40:=f2 (L e6 h1) (L e91 h39);
s01 (L e53 h16) (fun h28=>let h2:=f2 (R e9 h28) (R e8 h19);
let h46:=f1 (L e95 h41) (L e10 h2);
let h29:=f2 (L e80 h28) (R e83 h46);
let h36:=f0 (R e89 h46) (L e2 h0);
let h21:=f1 (R e67 h36) (R e64 h29);
let h34:=f0 (L e65 h21) (L e68 h22);
let h10:=f2 (R e34 h34) (R e33 h27);
B (L e81 h28) (L e66 h21) (L e35 h10)) (fun h28=>let h44:=f2 (L e86 h31) (L e82 h28);
let h10:=f0 (R e33 h27) (R e36 h44);
let h34:=f1 (L e34 h10) (L e68 h22);
let h14:=f0 (R e48 h34) (R e47 h15);
let h35:=f2 (L e35 h10) (L e81 h28);
let h21:=f0 (R e65 h34) (R e66 h35);
let h29:=f2 (L e64 h21) (L e80 h28);
let h36:=f1 (L e67 h21) (L e2 h0);
B (L e95 h41) (L e89 h36) (L e83 h29)))) (fun h8=>let h24:=f1 (L e16 h4) (L e29 h8);
let h11:=f0 (R e40 h24) (R e41 h33);
let h13:=f2 (L e38 h11) (L e22 h6);
let h22:=f1 (L e39 h11) (L e28 h8);
let h23:=f0 (R e70 h24) (L e46 h13);
let h34:=f0 (L e68 h22) (L e88 h33);
let h10:=f2 (R e34 h34) (R e33 h27);
let h14:=f1 (R e48 h34) (R e47 h15);
let h45:=f0 (L e76 h25) (L e37 h10);
let h39:=f1 (R e94 h45) (L e87 h32);
let h40:=f2 (L e6 h1) (L e91 h39);
let h41:=f2 (L e72 h23) (L e92 h39);
s01 (R e60 h41) (fun h19=>s12 (R e65 h34) (fun h21=>let h35:=f0 (L e66 h21) (L e35 h10);
s12 (R e8 h19) (fun h2=>let h28:=f2 (R e81 h35) (L e9 h2);
let h16:=f1 (R e52 h19) (R e53 h28);
let h29:=f0 (L e64 h21) (L e80 h28);
B (L e83 h29) (L e10 h2) (L e95 h41)) (fun h2=>let h28:=f1 (R e81 h35) (L e9 h2);
let h16:=f2 (R e52 h19) (R e53 h28);
let h31:=f0 (R e85 h43) (L e54 h16);
B (L e86 h31) (L e82 h28) (L e36 h10))) (fun h21=>let h36:=f0 (L e69 h22) (L e67 h21);
let h0:=f1 (R e2 h36) (R e0 h8);
let h46:=f1 (L e89 h36) (L e95 h41);
let h2:=f2 (R e8 h19) (R e10 h46);
let h29:=f0 (R e83 h46) (L e64 h21);
let h28:=f1 (R e80 h29) (L e9 h2);
let h16:=f2 (R e52 h19) (R e53 h28);
let h31:=f0 (R e85 h43) (L e54 h16);
B (L e86 h31) (L e82 h28) (L e36 h10))) (fun h19=>let h26:=f2 (L e17 h4) (L e59 h19);
let h31:=f0 (R e85 h43) (L e77 h26);
let h16:=f2 (R e54 h31) (R e52 h19);
let h44:=f1 (L e86 h31) (L e36 h10);
let h28:=f0 (R e82 h44) (L e53 h16);
let h2:=f2 (R e9 h28) (R e8 h19);
let h35:=f1 (L e81 h28) (L e35 h10);
let h21:=f2 (R e65 h34) (R e66 h35);
let h29:=f1 (L e80 h28) (L e64 h21);
let h36:=f0 (L e69 h22) (L e67 h21);
B (L e89 h36) (L e83 h29) (L e10 h2)))) (fun h7=>let h30:=f0 (L e78 h27) (L e26 h7);
let h25:=f1 (R e73 h30) (L e24 h7);
let h37:=f0 (L e74 h25) (L e27 h7);
let h9:=f2 (R e32 h37) (R e30 h25);
let h33:=f0 (L e79 h27) (L e31 h9);
let h38:=f2 (L e84 h30) (L e75 h25);
let h15:=f0 (R e50 h27) (R e51 h38);
let h20:=f1 (R e62 h37) (R e63 h38);
let h17:=f2 (L e49 h15) (R e55 h20);
let h3:=f0 (R e14 h27) (R e12 h17);
let h1:=f2 (R e4 h3) (R e5 h20);
let h32:=f0 (L e61 h20) (L e56 h17);
let h43:=f1 (L e90 h37) (L e7 h1);
let h12:=f2 (R e42 h15) (R e45 h43);
s02 (R e33 h27) (fun h10=>let h45:=f2 (L e37 h10) (L e76 h25);
let h39:=f1 (L e87 h32) (R e94 h45);
let h40:=f0 (L e91 h39) (L e6 h1);
s12 (R e41 h33) (fun h11=>let h24:=f2 (L e16 h4) (L e40 h11);
s02 (L e39 h11) (fun h22=>let h8:=f1 (R e28 h22) (R e29 h24);
let h6:=f2 (L e15 h4) (R e21 h8);
let h13:=f0 (L e38 h11) (L e22 h6);
let h0:=f2 (R e1 h13) (R e0 h8);
let h23:=f1 (L e46 h13) (R e70 h24);
let h26:=f2 (L e17 h4) (L e71 h23);
let h31:=f0 (R e85 h43) (L e77 h26);
let h36:=f1 (L e69 h22) (L e2 h0);
let h41:=f0 (L e72 h23) (L e3 h0);
let h19:=f1 (R e60 h41) (R e59 h26);
let h16:=f2 (R e54 h31) (R e52 h19);
let h46:=f2 (L e95 h41) (L e89 h36);
let h2:=f0 (R e8 h19) (R e10 h46);
let h28:=f1 (L e9 h2) (L e53 h16);
let h29:=f0 (L e80 h28) (R e83 h46);
let h21:=f2 (R e64 h29) (R e67 h36);
B (L e35 h10) (L e81 h28) (L e66 h21)) (fun h22=>let h34:=f1 (L e34 h10) (L e68 h22);
let h14:=f2 (R e47 h15) (R e48 h34);
s01 (R e70 h24) (fun h23=>let h13:=f2 (R e46 h23) (L e38 h11);
let h6:=f1 (L e15 h4) (R e22 h13);
let h8:=f0 (L e21 h6) (R e28 h22);
let h0:=f1 (R e0 h8) (R e1 h13);
let h36:=f0 (L e2 h0) (L e69 h22);
let h21:=f2 (R e67 h36) (R e65 h34);
let h35:=f1 (L e35 h10) (L e66 h21);
let h41:=f2 (L e72 h23) (L e3 h0);
let h46:=f1 (L e89 h36) (L e95 h41);
let h29:=f0 (R e83 h46) (L e64 h21);
let h28:=f2 (R e80 h29) (R e81 h35);
let h2:=f0 (R e10 h46) (R e9 h28);
let h19:=f1 (L e8 h2) (R e60 h41);
let h16:=f0 (R e52 h19) (R e53 h28);
let h26:=f2 (L e17 h4) (L e59 h19);
B (L e54 h16) (R e85 h43) (L e77 h26)) (fun h23=>let h26:=f2 (L e17 h4) (L e71 h23);
let h31:=f0 (R e85 h43) (L e77 h26);
s01 (R e28 h22) (fun h8=>s01 (L e69 h22) (fun h36=>let h21:=f2 (R e67 h36) (R e65 h34);
let h35:=f1 (L e35 h10) (L e66 h21);
s12 (R e54 h31) (fun h16=>let h19:=f0 (L e52 h16) (R e59 h26);
let h41:=f2 (L e60 h19) (L e72 h23);
let h0:=f1 (R e0 h8) (R e3 h41);
let h46:=f1 (L e89 h36) (L e95 h41);
let h2:=f2 (R e8 h19) (R e10 h46);
let h28:=f0 (L e53 h16) (L e9 h2);
B (L e80 h28) (R e83 h46) (L e64 h21)) (fun h16=>let h28:=f0 (R e81 h35) (L e53 h16);
let h29:=f1 (L e80 h28) (L e64 h21);
let h46:=f2 (L e89 h36) (L e83 h29);
let h2:=f1 (R e9 h28) (R e10 h46);
let h19:=f0 (L e8 h2) (L e52 h16);
B (L e60 h19) (L e72 h23) (R e95 h46))) (fun h36=>let h0:=f2 (R e0 h8) (R e2 h36);
let h13:=f0 (L e38 h11) (L e1 h0);
let h41:=f0 (L e72 h23) (L e3 h0);
let h19:=f1 (R e60 h41) (R e59 h26);
let h16:=f2 (R e54 h31) (R e52 h19);
let h46:=f2 (L e95 h41) (L e89 h36);
let h2:=f0 (R e8 h19) (R e10 h46);
let h28:=f1 (L e9 h2) (L e53 h16);
let h29:=f0 (L e80 h28) (R e83 h46);
let h21:=f2 (R e64 h29) (R e65 h34);
B (L e35 h10) (L e81 h28) (L e66 h21))) (fun h8=>let h6:=f2 (L e15 h4) (R e21 h8);
let h13:=f0 (L e38 h11) (L e22 h6);
let h0:=f2 (R e1 h13) (R e0 h8);
let h41:=f0 (L e72 h23) (L e3 h0);
let h19:=f1 (R e60 h41) (R e59 h26);
let h16:=f2 (R e54 h31) (R e52 h19);
s02 (R e8 h19) (fun h2=>let h28:=f1 (L e9 h2) (L e53 h16);
let h35:=f2 (L e35 h10) (L e81 h28);
let h21:=f0 (R e65 h34) (R e66 h35);
let h29:=f2 (L e64 h21) (L e80 h28);
let h36:=f1 (L e67 h21) (L e2 h0);
B (L e10 h2) (L e89 h36) (L e83 h29)) (fun h2=>let h46:=f1 (L e95 h41) (L e10 h2);
let h36:=f0 (R e89 h46) (L e2 h0);
let h21:=f2 (R e67 h36) (R e65 h34);
let h29:=f0 (R e83 h46) (L e64 h21);
let h28:=f1 (R e80 h29) (L e9 h2);
B (L e35 h10) (L e81 h28) (L e66 h21)))))) (fun h11=>let h24:=f1 (L e16 h4) (L e40 h11);
s02 (R e70 h24) (fun h23=>let h13:=f1 (R e46 h23) (L e38 h11);
let h6:=f2 (L e15 h4) (R e22 h13);
let h8:=f0 (R e29 h24) (L e21 h6);
let h0:=f2 (R e0 h8) (R e1 h13);
B (L e72 h23) (L e92 h39) (L e3 h0)) (fun h23=>let h26:=f1 (L e17 h4) (L e71 h23);
let h41:=f0 (L e92 h39) (L e72 h23);
let h19:=f2 (R e60 h41) (R e59 h26);
s12 (R e47 h15) (fun h14=>let h34:=f2 (L e34 h10) (L e48 h14);
s01 (R e52 h19) (fun h16=>let h31:=f2 (L e54 h16) (L e77 h26);
let h44:=f1 (L e36 h10) (L e86 h31);
let h28:=f2 (L e53 h16) (R e82 h44);
let h35:=f1 (L e35 h10) (L e81 h28);
let h21:=f0 (R e66 h35) (R e65 h34);
let h29:=f1 (L e64 h21) (L e80 h28);
let h46:=f2 (L e95 h41) (L e83 h29);
let h36:=f1 (L e67 h21) (R e89 h46);
let h0:=f2 (R e3 h41) (R e2 h36);
let h8:=f0 (R e29 h24) (L e0 h0);
B (L e28 h8) (R e69 h36) (L e39 h11)) (fun h16=>s02 (L e53 h16) (fun h28=>let h2:=f1 (R e9 h28) (R e8 h19);
let h46:=f2 (L e95 h41) (L e10 h2);
let h29:=f1 (L e80 h28) (R e83 h46);
let h21:=f0 (R e64 h29) (R e65 h34);
let h36:=f1 (L e67 h21) (R e89 h46);
let h0:=f2 (R e3 h41) (R e2 h36);
let h8:=f0 (R e29 h24) (L e0 h0);
B (L e28 h8) (R e69 h36) (L e39 h11)) (fun h28=>let h35:=f1 (L e35 h10) (L e81 h28);
let h21:=f0 (R e66 h35) (R e65 h34);
let h29:=f1 (L e64 h21) (L e80 h28);
let h44:=f1 (L e36 h10) (L e82 h28);
let h46:=f2 (L e95 h41) (L e83 h29);
let h36:=f1 (L e67 h21) (R e89 h46);
let h0:=f2 (R e3 h41) (R e2 h36);
let h8:=f0 (R e29 h24) (L e0 h0);
B (L e28 h8) (R e69 h36) (L e39 h11)))) (fun h14=>let h34:=f1 (L e34 h10) (L e48 h14);
let h22:=f0 (R e68 h34) (L e39 h11);
let h8:=f2 (R e28 h22) (R e29 h24);
let h0:=f1 (R e3 h41) (R e0 h8);
let h6:=f1 (L e15 h4) (R e21 h8);
let h13:=f0 (L e1 h0) (L e38 h11);
let h36:=f2 (L e69 h22) (L e2 h0);
let h21:=f0 (R e65 h34) (R e67 h36);
let h46:=f1 (L e95 h41) (L e89 h36);
let h2:=f0 (R e10 h46) (R e8 h19);
let h29:=f2 (L e64 h21) (R e83 h46);
let h28:=f1 (L e9 h2) (R e80 h29);
let h16:=f0 (R e53 h28) (R e52 h19);
let h31:=f2 (L e54 h16) (L e77 h26);
B (L e36 h10) (L e82 h28) (L e86 h31))))) (fun h10=>let h34:=f1 (L e88 h33) (L e34 h10);
let h14:=f2 (R e47 h15) (R e48 h34);
let h45:=f0 (L e76 h25) (L e37 h10);
s12 (R e41 h33) (fun h11=>let h24:=f2 (L e16 h4) (L e40 h11);
s12 (L e17 h4) (fun h26=>let h23:=f0 (R e71 h26) (R e70 h24);
let h13:=f2 (R e46 h23) (L e38 h11);
let h6:=f1 (L e15 h4) (R e22 h13);
let h8:=f0 (L e21 h6) (R e29 h24);
let h0:=f1 (R e0 h8) (R e1 h13);
let h22:=f2 (L e28 h8) (L e39 h11);
let h36:=f0 (L e2 h0) (L e69 h22);
let h21:=f2 (R e67 h36) (R e65 h34);
let h41:=f2 (L e72 h23) (L e3 h0);
let h19:=f0 (R e59 h26) (R e60 h41);
let h39:=f1 (L e87 h32) (R e92 h41);
let h40:=f0 (L e91 h39) (L e6 h1);
let h46:=f1 (L e89 h36) (L e95 h41);
let h2:=f2 (R e8 h19) (R e10 h46);
let h29:=f0 (R e83 h46) (L e64 h21);
let h28:=f1 (R e80 h29) (L e9 h2);
let h16:=f2 (R e52 h19) (R e53 h28);
let h31:=f0 (L e77 h26) (L e54 h16);
B (L e86 h31) (L e82 h28) (L e36 h10)) (fun h26=>let h31:=f0 (R e85 h43) (L e77 h26);
let h44:=f1 (L e86 h31) (L e36 h10);
s01 (R e29 h24) (fun h8=>let h22:=f2 (L e28 h8) (L e39 h11);
s12 (R e0 h8) (fun h0=>let h36:=f0 (L e2 h0) (L e69 h22);
let h21:=f2 (R e67 h36) (R e65 h34);
s12 (R e54 h31) (fun h16=>let h19:=f0 (L e52 h16) (R e59 h26);
let h41:=f2 (L e60 h19) (L e3 h0);
let h39:=f1 (L e87 h32) (R e92 h41);
let h40:=f0 (L e91 h39) (L e6 h1);
let h46:=f1 (L e89 h36) (L e95 h41);
let h2:=f2 (R e8 h19) (R e10 h46);
let h28:=f0 (L e53 h16) (L e9 h2);
B (L e80 h28) (R e83 h46) (L e64 h21)) (fun h16=>let h28:=f0 (R e82 h44) (L e53 h16);
let h29:=f1 (L e80 h28) (L e64 h21);
let h35:=f1 (L e81 h28) (L e35 h10);
let h46:=f2 (L e89 h36) (L e83 h29);
let h2:=f1 (R e9 h28) (R e10 h46);
let h19:=f0 (L e8 h2) (L e52 h16);
B (L e60 h19) (L e3 h0) (R e95 h46))) (fun h0=>let h13:=f0 (L e38 h11) (L e1 h0);
let h23:=f1 (L e46 h13) (R e70 h24);
let h41:=f0 (L e72 h23) (L e3 h0);
let h19:=f1 (R e60 h41) (R e59 h26);
let h16:=f2 (R e54 h31) (R e52 h19);
let h28:=f0 (R e82 h44) (L e53 h16);
let h2:=f2 (R e9 h28) (R e8 h19);
let h35:=f1 (L e81 h28) (L e35 h10);
let h46:=f1 (L e95 h41) (L e10 h2);
let h29:=f2 (L e80 h28) (R e83 h46);
let h21:=f0 (R e65 h34) (R e64 h29);
B (L e67 h21) (R e89 h46) (L e2 h0))) (fun h8=>let h6:=f2 (L e15 h4) (R e21 h8);
let h13:=f0 (L e38 h11) (L e22 h6);
let h0:=f2 (R e1 h13) (R e0 h8);
let h23:=f1 (L e46 h13) (R e70 h24);
let h41:=f0 (L e72 h23) (L e3 h0);
let h19:=f1 (R e60 h41) (R e59 h26);
let h16:=f2 (R e54 h31) (R e52 h19);
let h28:=f0 (R e82 h44) (L e53 h16);
let h2:=f2 (R e9 h28) (R e8 h19);
let h35:=f1 (L e81 h28) (L e35 h10);
let h46:=f1 (L e95 h41) (L e10 h2);
let h29:=f2 (L e80 h28) (R e83 h46);
let h21:=f0 (R e65 h34) (R e64 h29);
B (L e67 h21) (R e89 h46) (L e2 h0)))) (fun h11=>let h22:=f0 (R e68 h34) (L e39 h11);
let h24:=f1 (L e16 h4) (L e40 h11);
let h8:=f2 (R e28 h22) (R e29 h24);
let h6:=f1 (L e15 h4) (R e21 h8);
let h13:=f0 (L e22 h6) (L e38 h11);
let h0:=f1 (R e1 h13) (R e0 h8);
let h23:=f2 (L e46 h13) (R e70 h24);
let h26:=f1 (L e17 h4) (L e71 h23);
let h36:=f2 (L e69 h22) (L e2 h0);
let h21:=f0 (R e65 h34) (R e67 h36);
let h35:=f1 (L e66 h21) (L e35 h10);
let h41:=f0 (L e3 h0) (L e72 h23);
let h19:=f2 (R e60 h41) (R e59 h26);
let h46:=f1 (L e95 h41) (L e89 h36);
let h2:=f0 (R e10 h46) (R e8 h19);
let h28:=f2 (L e9 h2) (R e81 h35);
B (L e64 h21) (R e83 h46) (L e80 h28))))
  )
