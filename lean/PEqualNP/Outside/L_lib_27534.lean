theorem PEqualNP.Outside.L_lib_27534 : (∀ (E : List (Nat × Nat)),
  E = [(0, 13), (0, 21), (0, 35), (0, 38), (0, 39), (1, 8), (1, 10), (1, 11), (1, 15), (1, 24), (2, 4), (2, 14), (2, 22), (2, 32), (3, 16), (3, 19), (3, 20), (3, 31), (4, 8), (4, 15), (4, 26), (5, 10), (5, 11), (5, 24), (5, 30), (5, 41), (6, 31), (6, 35), (6, 39), (7, 13), (7, 15), (7, 26), (7, 39), (8, 14), (8, 23), (8, 38), (9, 12), (9, 17), (9, 21), (9, 30), (9, 34), (10, 17), (10, 18), (10, 23), (11, 17), (11, 34), (11, 40), (12, 24), (12, 33), (12, 42), (13, 18), (13, 33), (14, 25), (14, 27), (15, 18), (15, 28), (16, 26), (16, 31), (16, 39), (17, 24), (17, 38), (18, 41), (19, 29), (19, 35), (19, 36), (19, 37), (20, 28), (20, 29), (20, 43), (21, 28), (21, 33), (22, 25), (22, 26), (22, 31), (23, 24), (23, 27), (23, 42), (25, 32), (25, 36), (25, 37), (27, 30), (27, 36), (28, 34), (28, 35), (29, 34), (29, 40), (30, 40), (30, 41), (30, 42), (31, 32), (31, 37), (31, 43), (32, 38), (33, 41), (35, 43), (36, 40), (41, 42)] →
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
  have ⟨_, h⟩ := mem_step h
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
  have ⟨_, h⟩ := mem_step h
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
  have ⟨he96, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 30) (col 41) (col v)
  have e0 : c 0 ≠ c 13 := perm_ne he87 he0
  have e1 : c 0 ≠ c 21 := perm_ne he87 he1
  have e2 : c 0 ≠ c 35 := perm_ne he87 he2
  have e3 : c 0 ≠ c 38 := perm_ne he87 he3
  have e4 : c 0 ≠ c 39 := perm_ne he87 he4
  have e5 : c 1 ≠ c 8 := perm_ne he87 he5
  have e6 : c 1 ≠ c 10 := perm_ne he87 he6
  have e7 : c 1 ≠ c 11 := perm_ne he87 he7
  have e8 : c 1 ≠ c 15 := perm_ne he87 he8
  have e10 : c 2 ≠ c 4 := perm_ne he87 he10
  have e11 : c 2 ≠ c 14 := perm_ne he87 he11
  have e12 : c 2 ≠ c 22 := perm_ne he87 he12
  have e13 : c 2 ≠ c 32 := perm_ne he87 he13
  have e14 : c 3 ≠ c 16 := perm_ne he87 he14
  have e15 : c 3 ≠ c 19 := perm_ne he87 he15
  have e16 : c 3 ≠ c 20 := perm_ne he87 he16
  have e17 : c 3 ≠ c 31 := perm_ne he87 he17
  have e18 : c 4 ≠ c 8 := perm_ne he87 he18
  have e19 : c 4 ≠ c 15 := perm_ne he87 he19
  have e20 : c 4 ≠ c 26 := perm_ne he87 he20
  have e21 : c 5 ≠ c 10 := perm_ne he87 he21
  have e22 : c 5 ≠ c 11 := perm_ne he87 he22
  have e23 : c 5 ≠ c 24 := perm_ne he87 he23
  have e24 : c 5 ≠ c 30 := perm_ne he87 he24
  have e25 : c 5 ≠ c 41 := perm_ne he87 he25
  have e26 : c 6 ≠ c 31 := perm_ne he87 he26
  have e27 : c 6 ≠ c 35 := perm_ne he87 he27
  have e28 : c 6 ≠ c 39 := perm_ne he87 he28
  have e29 : c 7 ≠ c 13 := perm_ne he87 he29
  have e30 : c 7 ≠ c 15 := perm_ne he87 he30
  have e31 : c 7 ≠ c 26 := perm_ne he87 he31
  have e32 : c 7 ≠ c 39 := perm_ne he87 he32
  have e33 : c 8 ≠ c 14 := perm_ne he87 he33
  have e34 : c 8 ≠ c 23 := perm_ne he87 he34
  have e35 : c 8 ≠ c 38 := perm_ne he87 he35
  have e36 : c 9 ≠ c 12 := perm_ne he87 he36
  have e37 : c 9 ≠ c 17 := perm_ne he87 he37
  have e38 : c 9 ≠ c 21 := perm_ne he87 he38
  have e39 : c 9 ≠ c 30 := perm_ne he87 he39
  have e40 : c 9 ≠ c 34 := perm_ne he87 he40
  have e41 : c 10 ≠ c 17 := perm_ne he87 he41
  have e42 : c 10 ≠ c 18 := perm_ne he87 he42
  have e43 : c 10 ≠ c 23 := perm_ne he87 he43
  have e44 : c 11 ≠ c 17 := perm_ne he87 he44
  have e45 : c 11 ≠ c 34 := perm_ne he87 he45
  have e46 : c 11 ≠ c 40 := perm_ne he87 he46
  have e47 : c 12 ≠ c 24 := perm_ne he87 he47
  have e48 : c 12 ≠ c 33 := perm_ne he87 he48
  have e49 : c 12 ≠ c 42 := perm_ne he87 he49
  have e50 : c 13 ≠ c 18 := perm_ne he87 he50
  have e51 : c 13 ≠ c 33 := perm_ne he87 he51
  have e52 : c 14 ≠ c 25 := perm_ne he87 he52
  have e53 : c 14 ≠ c 27 := perm_ne he87 he53
  have e54 : c 15 ≠ c 18 := perm_ne he87 he54
  have e55 : c 15 ≠ c 28 := perm_ne he87 he55
  have e56 : c 16 ≠ c 26 := perm_ne he87 he56
  have e57 : c 16 ≠ c 31 := perm_ne he87 he57
  have e58 : c 16 ≠ c 39 := perm_ne he87 he58
  have e60 : c 17 ≠ c 38 := perm_ne he87 he60
  have e61 : c 18 ≠ c 41 := perm_ne he87 he61
  have e62 : c 19 ≠ c 29 := perm_ne he87 he62
  have e63 : c 19 ≠ c 35 := perm_ne he87 he63
  have e64 : c 19 ≠ c 36 := perm_ne he87 he64
  have e65 : c 19 ≠ c 37 := perm_ne he87 he65
  have e66 : c 20 ≠ c 28 := perm_ne he87 he66
  have e67 : c 20 ≠ c 29 := perm_ne he87 he67
  have e68 : c 20 ≠ c 43 := perm_ne he87 he68
  have e69 : c 21 ≠ c 28 := perm_ne he87 he69
  have e70 : c 21 ≠ c 33 := perm_ne he87 he70
  have e71 : c 22 ≠ c 25 := perm_ne he87 he71
  have e72 : c 22 ≠ c 26 := perm_ne he87 he72
  have e73 : c 22 ≠ c 31 := perm_ne he87 he73
  have e74 : c 23 ≠ c 24 := perm_ne he87 he74
  have e75 : c 23 ≠ c 27 := perm_ne he87 he75
  have e76 : c 23 ≠ c 42 := perm_ne he87 he76
  have e77 : c 25 ≠ c 32 := perm_ne he87 he77
  have e78 : c 25 ≠ c 36 := perm_ne he87 he78
  have e79 : c 25 ≠ c 37 := perm_ne he87 he79
  have e80 : c 27 ≠ c 30 := perm_ne he87 he80
  have e81 : c 27 ≠ c 36 := perm_ne he87 he81
  have e82 : c 28 ≠ c 34 := perm_ne he87 he82
  have e83 : c 28 ≠ c 35 := perm_ne he87 he83
  have e84 : c 29 ≠ c 34 := perm_ne he87 he84
  have e85 : c 29 ≠ c 40 := perm_ne he87 he85
  have e86 : c 30 ≠ c 40 := perm_ne he87 he86
  have e88 : c 30 ≠ c 42 := perm_ne he87 he88
  have e89 : c 31 ≠ c 32 := perm_ne he87 he89
  have e90 : c 31 ≠ c 37 := perm_ne he87 he90
  have e91 : c 31 ≠ c 43 := perm_ne he87 he91
  have e92 : c 32 ≠ c 38 := perm_ne he87 he92
  have e93 : c 33 ≠ c 41 := perm_ne he87 he93
  have e94 : c 35 ≠ c 43 := perm_ne he87 he94
  have e95 : c 36 ≠ c 40 := perm_ne he87 he95
  have e96 : c 41 ≠ c 42 := perm_ne he87 he96
  have h30 : c 30 = 0 := perm_a _ _
  have h41 : c 41 = 1 := perm_b he87
  exact (
let h5:=f2 (R e24 h30) (R e25 h41);
let h42:=f2 (L e88 h30) (L e96 h41);
s01 (L e21 h5) (fun h10=>let h18:=f2 (L e42 h10) (R e61 h41);
let h23:=f1 (L e43 h10) (R e76 h42);
let h24:=f0 (L e74 h23) (L e23 h5);
let h27:=f2 (R e80 h30) (L e75 h23);
let h12:=f1 (R e47 h24) (R e49 h42);
let h9:=f2 (R e39 h30) (R e36 h12);
let h17:=f1 (L e41 h10) (L e37 h9);
let h11:=f0 (R e44 h17) (L e22 h5);
let h34:=f1 (L e45 h11) (L e40 h9);
s02 (R e82 h34) (fun h28=>let h15:=f1 (R e55 h28) (R e54 h18);
let h21:=f1 (R e69 h28) (L e38 h9);
let h1:=f2 (R e6 h10) (R e8 h15);
let h8:=f0 (R e34 h23) (L e5 h1);
let h14:=f1 (L e33 h8) (R e53 h27);
let h38:=f2 (L e35 h8) (L e60 h17);
let h0:=f0 (R e1 h21) (R e3 h38);
let h4:=f2 (R e18 h8) (R e19 h15);
let h13:=f1 (L e0 h0) (R e50 h18);
let h2:=f0 (R e11 h14) (R e10 h4);
let h32:=f1 (L e13 h2) (R e92 h38);
s12 (L e12 h2) (fun h22=>let h26:=f0 (L e72 h22) (L e20 h4);
let h7:=f2 (R e31 h26) (R e29 h13);
let h39:=f1 (L e4 h0) (L e32 h7);
let h16:=f2 (R e56 h26) (R e58 h39);
let h31:=f0 (L e73 h22) (L e57 h16);
let h3:=f1 (R e17 h31) (R e14 h16);
let h6:=f2 (R e26 h31) (R e28 h39);
let h20:=f2 (R e66 h28) (L e16 h3);
let h29:=f0 (R e84 h34) (L e67 h20);
let h35:=f1 (L e2 h0) (L e27 h6);
B (L e91 h31) (L e94 h35) (L e68 h20)) (fun h22=>let h25:=f0 (L e52 h14) (L e71 h22);
let h31:=f0 (R e89 h32) (L e73 h22);
let h36:=f1 (L e78 h25) (L e81 h27);
let h40:=f2 (L e46 h11) (L e95 h36);
let h29:=f0 (R e84 h34) (R e85 h40);
let h19:=f2 (R e62 h29) (R e64 h36);
let h35:=f1 (L e2 h0) (L e63 h19);
let h37:=f1 (L e79 h25) (L e65 h19);
let h43:=f2 (L e91 h31) (L e94 h35);
let h3:=f1 (R e17 h31) (R e15 h19);
let h6:=f2 (R e26 h31) (R e27 h35);
let h16:=f2 (R e57 h31) (L e14 h3);
B (R e66 h28) (L e16 h3) (R e68 h43))) (fun h28=>s01 (R e53 h27) (fun h14=>let h8:=f2 (R e33 h14) (R e34 h23);
let h38:=f0 (L e60 h17) (L e35 h8);
let h1:=f1 (R e6 h10) (R e5 h8);
let h15:=f0 (L e8 h1) (R e54 h18);
let h4:=f1 (R e19 h15) (R e18 h8);
let h2:=f2 (R e11 h14) (R e10 h4);
let h32:=f1 (R e92 h38) (L e13 h2);
let h25:=f2 (L e52 h14) (R e77 h32);
s01 (R e66 h28) (fun h20=>let h29:=f2 (L e67 h20) (R e84 h34);
let h40:=f1 (L e46 h11) (L e85 h29);
let h36:=f0 (R e95 h40) (L e78 h25);
let h19:=f1 (R e64 h36) (R e62 h29);
let h35:=f0 (L e63 h19) (L e83 h28);
let h37:=f0 (L e65 h19) (L e79 h25);
let h3:=f2 (R e16 h20) (R e15 h19);
B (R e90 h37) (R e89 h32) (L e17 h3)) (fun h20=>s02 (R e89 h32) (fun h31=>let h3:=f2 (R e17 h31) (R e16 h20);
let h16:=f1 (R e57 h31) (L e14 h3);
let h22:=f1 (R e73 h31) (L e12 h2);
let h37:=f1 (L e90 h31) (L e79 h25);
let h43:=f2 (L e91 h31) (L e68 h20);
let h19:=f0 (R e65 h37) (L e15 h3);
let h29:=f2 (L e62 h19) (L e67 h20);
let h35:=f1 (L e63 h19) (L e83 h28);
let h36:=f1 (L e64 h19) (L e78 h25);
B (L e46 h11) (L e95 h36) (L e85 h29)) (fun h31=>let h3:=f0 (R e16 h20) (R e17 h31);
let h16:=f1 (L e14 h3) (R e57 h31);
let h43:=f0 (L e68 h20) (L e91 h31);
let h35:=f1 (R e94 h43) (L e83 h28);
let h0:=f2 (R e3 h38) (R e2 h35);
let h6:=f0 (R e27 h35) (R e26 h31);
let h19:=f2 (L e15 h3) (R e63 h35);
let h29:=f0 (L e67 h20) (L e62 h19);
B (L e28 h6) (L e58 h16) (L e4 h0)))) (fun h14=>s02 (L e52 h14) (fun h25=>let h36:=f1 (L e78 h25) (L e81 h27);
let h40:=f2 (L e46 h11) (L e95 h36);
let h29:=f0 (R e84 h34) (R e85 h40);
let h19:=f2 (R e62 h29) (R e64 h36);
let h20:=f1 (R e67 h29) (R e66 h28);
let h37:=f1 (L e79 h25) (L e65 h19);
let h3:=f0 (R e16 h20) (R e15 h19);
let h31:=f2 (L e17 h3) (R e90 h37);
let h32:=f1 (L e77 h25) (L e89 h31);
let h43:=f0 (L e68 h20) (L e91 h31);
let h16:=f1 (L e14 h3) (R e57 h31);
let h22:=f1 (R e71 h25) (R e73 h31);
let h35:=f1 (R e94 h43) (L e63 h19);
let h6:=f0 (R e27 h35) (R e26 h31);
let h39:=f2 (L e28 h6) (L e58 h16);
let h0:=f0 (R e2 h35) (R e4 h39);
let h13:=f1 (L e0 h0) (R e50 h18);
let h21:=f1 (L e1 h0) (L e38 h9);
let h38:=f2 (L e3 h0) (L e60 h17);
let h7:=f0 (R e29 h13) (R e32 h39);
let h8:=f0 (R e33 h14) (R e35 h38);
let h15:=f1 (L e30 h7) (R e54 h18);
let h26:=f2 (L e31 h7) (L e56 h16);
let h1:=f2 (R e5 h8) (R e8 h15);
B (R e18 h8) (R e19 h15) (R e20 h26)) (fun h25=>s01 (R e66 h28) (fun h20=>let h29:=f2 (L e67 h20) (R e84 h34);
let h40:=f1 (L e46 h11) (L e85 h29);
let h36:=f0 (R e95 h40) (L e78 h25);
let h19:=f1 (R e64 h36) (R e62 h29);
let h35:=f0 (L e63 h19) (L e83 h28);
let h37:=f0 (L e65 h19) (L e79 h25);
let h3:=f2 (R e16 h20) (R e15 h19);
let h31:=f1 (R e90 h37) (L e17 h3);
let h32:=f0 (L e89 h31) (L e77 h25);
let h38:=f2 (L e92 h32) (L e60 h17);
let h43:=f2 (L e68 h20) (L e91 h31);
let h0:=f1 (R e2 h35) (R e3 h38);
let h2:=f2 (R e13 h32) (R e11 h14);
let h6:=f2 (R e27 h35) (R e26 h31);
let h8:=f0 (R e33 h14) (R e35 h38);
let h13:=f0 (L e0 h0) (R e50 h18);
let h16:=f0 (R e57 h31) (L e14 h3);
let h21:=f0 (L e1 h0) (L e38 h9);
let h22:=f0 (R e73 h31) (L e12 h2);
let h33:=f2 (L e51 h13) (L e48 h12);
B (L e58 h16) (L e4 h0) (L e28 h6)) (fun h20=>s01 (R e54 h18) (fun h15=>s12 (R e19 h15) (fun h4=>s02 (L e18 h4) (fun h8=>let h38:=f2 (L e35 h8) (L e60 h17);
s01 (R e3 h38) (fun h0=>let h13:=f1 (L e0 h0) (R e50 h18);
let h21:=f1 (L e1 h0) (L e38 h9);
let h35:=f1 (L e2 h0) (L e83 h28);
let h7:=f2 (R e30 h15) (R e29 h13);
let h26:=f0 (L e20 h4) (L e31 h7);
let h39:=f1 (L e4 h0) (L e32 h7);
let h16:=f2 (R e56 h26) (R e58 h39);
let h22:=f1 (R e72 h26) (R e71 h25);
let h31:=f0 (L e73 h22) (L e57 h16);
let h32:=f1 (L e89 h31) (L e77 h25);
let h37:=f1 (L e90 h31) (L e79 h25);
let h43:=f2 (L e91 h31) (L e68 h20);
B (R e17 h31) (R e16 h20) (R e14 h16)) (fun h0=>let h13:=f0 (L e0 h0) (R e50 h18);
let h21:=f0 (L e1 h0) (L e38 h9);
let h33:=f2 (L e51 h13) (L e48 h12);
let h35:=f0 (L e2 h0) (L e83 h28);
let h43:=f2 (L e94 h35) (L e68 h20);
s01 (R e91 h43) (fun h31=>let h3:=f2 (R e17 h31) (R e16 h20);
let h16:=f1 (R e57 h31) (L e14 h3);
let h19:=f1 (R e63 h35) (L e15 h3);
let h22:=f1 (R e73 h31) (R e71 h25);
let h32:=f1 (L e89 h31) (L e77 h25);
let h36:=f0 (L e64 h19) (L e78 h25);
B (L e90 h31) (L e65 h19) (L e79 h25)) (fun h31=>let h6:=f2 (R e27 h35) (R e26 h31);
let h22:=f0 (R e73 h31) (R e71 h25);
let h26:=f2 (L e72 h22) (L e20 h4);
let h32:=f0 (L e89 h31) (L e77 h25);
let h37:=f0 (L e90 h31) (L e79 h25);
let h39:=f0 (L e4 h0) (L e28 h6);
let h2:=f2 (R e12 h22) (R e10 h4);
let h7:=f1 (R e29 h13) (R e31 h26);
B (R e58 h39) (R e57 h31) (R e56 h26)))) (fun h8=>let h1:=f1 (R e6 h10) (R e5 h8);
let h38:=f0 (L e60 h17) (L e35 h8);
let h32:=f1 (R e92 h38) (L e77 h25);
s02 (R e89 h32) (fun h31=>let h3:=f2 (R e17 h31) (R e16 h20);
let h16:=f1 (R e57 h31) (L e14 h3);
let h22:=f1 (R e73 h31) (R e71 h25);
let h37:=f1 (L e90 h31) (L e79 h25);
let h43:=f2 (L e91 h31) (L e68 h20);
let h19:=f0 (R e65 h37) (L e15 h3);
let h29:=f2 (L e62 h19) (L e67 h20);
let h35:=f1 (L e63 h19) (L e83 h28);
let h36:=f1 (L e64 h19) (L e78 h25);
B (L e46 h11) (L e95 h36) (L e85 h29)) (fun h31=>let h3:=f0 (R e16 h20) (R e17 h31);
let h16:=f1 (L e14 h3) (R e57 h31);
let h43:=f0 (L e68 h20) (L e91 h31);
let h35:=f1 (R e94 h43) (L e83 h28);
let h0:=f2 (R e3 h38) (R e2 h35);
let h6:=f0 (R e27 h35) (R e26 h31);
let h19:=f2 (L e15 h3) (R e63 h35);
let h29:=f0 (L e67 h20) (L e62 h19);
B (L e28 h6) (L e58 h16) (L e4 h0)))) (fun h4=>let h2:=f0 (R e11 h14) (R e10 h4);
let h8:=f0 (R e33 h14) (L e18 h4);
let h22:=f1 (L e12 h2) (R e71 h25);
let h26:=f0 (L e72 h22) (L e20 h4);
let h32:=f1 (L e13 h2) (L e77 h25);
let h38:=f2 (L e35 h8) (L e60 h17);
s02 (L e73 h22) (fun h31=>let h3:=f2 (R e17 h31) (R e16 h20);
let h16:=f1 (R e56 h26) (L e14 h3);
let h37:=f1 (L e90 h31) (L e79 h25);
let h43:=f2 (L e91 h31) (L e68 h20);
let h19:=f0 (R e65 h37) (L e15 h3);
let h29:=f2 (L e62 h19) (L e67 h20);
let h35:=f1 (L e63 h19) (L e83 h28);
let h36:=f1 (L e64 h19) (L e78 h25);
B (L e46 h11) (L e95 h36) (L e85 h29)) (fun h31=>let h3:=f0 (R e16 h20) (R e17 h31);
let h16:=f1 (L e14 h3) (R e57 h31);
let h43:=f0 (L e68 h20) (L e91 h31);
let h35:=f1 (R e94 h43) (L e83 h28);
let h0:=f0 (R e2 h35) (R e3 h38);
let h6:=f0 (R e27 h35) (R e26 h31);
let h13:=f1 (L e0 h0) (R e50 h18);
let h19:=f2 (L e15 h3) (R e63 h35);
let h21:=f1 (L e1 h0) (L e38 h9);
let h29:=f0 (L e67 h20) (L e62 h19);
let h39:=f2 (L e4 h0) (L e58 h16);
B (R e30 h15) (R e29 h13) (R e32 h39)))) (fun h15=>let h1:=f2 (R e6 h10) (R e8 h15);
let h8:=f0 (R e33 h14) (L e5 h1);
let h38:=f2 (L e35 h8) (L e60 h17);
let h4:=f2 (R e18 h8) (R e19 h15);
let h2:=f0 (R e11 h14) (R e10 h4);
let h22:=f1 (L e12 h2) (R e71 h25);
let h26:=f0 (L e72 h22) (L e20 h4);
let h32:=f1 (L e13 h2) (L e77 h25);
let h7:=f2 (R e31 h26) (R e30 h15);
s02 (L e73 h22) (fun h31=>let h3:=f2 (R e17 h31) (R e16 h20);
let h16:=f1 (R e56 h26) (L e14 h3);
let h37:=f1 (L e90 h31) (L e79 h25);
let h39:=f0 (L e58 h16) (L e32 h7);
let h43:=f2 (L e91 h31) (L e68 h20);
let h0:=f1 (R e4 h39) (R e3 h38);
let h13:=f0 (L e0 h0) (L e29 h7);
let h19:=f0 (R e65 h37) (L e15 h3);
let h21:=f0 (L e1 h0) (L e38 h9);
let h29:=f2 (L e62 h19) (L e67 h20);
let h33:=f2 (L e51 h13) (L e48 h12);
B (L e63 h19) (L e2 h0) (L e83 h28)) (fun h31=>let h3:=f0 (R e16 h20) (R e17 h31);
let h16:=f1 (L e14 h3) (R e57 h31);
let h39:=f0 (L e58 h16) (L e32 h7);
let h43:=f0 (L e68 h20) (L e91 h31);
let h0:=f1 (R e4 h39) (R e3 h38);
let h6:=f1 (R e28 h39) (R e26 h31);
let h13:=f0 (L e0 h0) (L e29 h7);
let h21:=f0 (L e1 h0) (L e38 h9);
let h33:=f2 (L e51 h13) (L e48 h12);
B (R e94 h43) (L e2 h0) (L e83 h28)))))))) (fun h10=>let h23:=f0 (L e43 h10) (R e76 h42);
let h24:=f1 (L e74 h23) (L e23 h5);
let h12:=f0 (R e47 h24) (R e49 h42);
let h33:=f2 (L e48 h12) (R e93 h41);
s01 (L e22 h5) (fun h11=>let h1:=f2 (R e7 h11) (R e6 h10);
let h8:=f1 (R e34 h23) (L e5 h1);
let h17:=f2 (L e44 h11) (L e41 h10);
let h38:=f0 (L e35 h8) (L e60 h17);
let h9:=f1 (R e36 h12) (R e37 h17);
let h21:=f0 (L e38 h9) (R e70 h33);
let h34:=f2 (L e45 h11) (L e40 h9);
let h28:=f1 (L e69 h21) (R e82 h34);
let h15:=f0 (R e55 h28) (L e8 h1);
let h18:=f2 (L e54 h15) (L e42 h10);
let h4:=f2 (R e19 h15) (R e18 h8);
s02 (L e33 h8) (fun h14=>let h2:=f1 (R e11 h14) (R e10 h4);
let h32:=f2 (R e92 h38) (L e13 h2);
let h25:=f1 (L e52 h14) (R e77 h32);
s02 (R e66 h28) (fun h20=>let h29:=f1 (L e67 h20) (R e84 h34);
let h40:=f2 (L e46 h11) (L e85 h29);
let h36:=f0 (L e78 h25) (R e95 h40);
let h19:=f2 (R e64 h36) (R e62 h29);
let h35:=f0 (L e83 h28) (L e63 h19);
let h37:=f0 (L e79 h25) (L e65 h19);
let h3:=f1 (R e16 h20) (R e15 h19);
B (R e90 h37) (L e17 h3) (R e89 h32)) (fun h20=>s01 (R e89 h32) (fun h31=>let h3:=f1 (R e17 h31) (R e16 h20);
let h16:=f2 (R e57 h31) (L e14 h3);
let h22:=f2 (R e73 h31) (L e12 h2);
let h37:=f2 (L e90 h31) (L e79 h25);
let h43:=f1 (L e91 h31) (L e68 h20);
let h19:=f0 (L e15 h3) (R e65 h37);
let h29:=f1 (L e62 h19) (L e67 h20);
let h35:=f2 (L e63 h19) (L e83 h28);
let h36:=f2 (L e64 h19) (L e78 h25);
B (L e46 h11) (L e85 h29) (L e95 h36)) (fun h31=>let h3:=f0 (R e17 h31) (R e16 h20);
let h16:=f2 (L e14 h3) (R e57 h31);
let h43:=f0 (L e91 h31) (L e68 h20);
let h35:=f2 (R e94 h43) (L e83 h28);
let h0:=f1 (R e1 h21) (R e2 h35);
let h6:=f0 (R e26 h31) (R e27 h35);
let h13:=f0 (L e0 h0) (R e50 h18);
let h19:=f1 (L e15 h3) (R e63 h35);
let h29:=f0 (L e62 h19) (L e67 h20);
B (L e28 h6) (L e4 h0) (L e58 h16)))) (fun h14=>let h27:=f1 (L e75 h23) (L e53 h14);
s01 (L e52 h14) (fun h25=>let h36:=f2 (L e78 h25) (L e81 h27);
let h40:=f1 (L e46 h11) (L e95 h36);
let h29:=f0 (R e85 h40) (R e84 h34);
let h19:=f1 (R e62 h29) (R e64 h36);
let h20:=f2 (R e67 h29) (R e66 h28);
let h37:=f2 (L e79 h25) (L e65 h19);
let h3:=f0 (R e15 h19) (R e16 h20);
let h31:=f1 (L e17 h3) (R e90 h37);
let h32:=f2 (L e77 h25) (L e89 h31);
let h43:=f0 (L e91 h31) (L e68 h20);
let h16:=f2 (L e14 h3) (R e57 h31);
let h22:=f2 (R e71 h25) (R e73 h31);
let h35:=f2 (R e94 h43) (L e63 h19);
let h0:=f1 (R e1 h21) (R e2 h35);
let h6:=f0 (R e26 h31) (R e27 h35);
let h13:=f0 (L e0 h0) (R e50 h18);
B (L e28 h6) (L e4 h0) (L e58 h16)) (fun h25=>let h32:=f2 (R e92 h38) (L e77 h25);
s02 (R e66 h28) (fun h20=>let h29:=f1 (L e67 h20) (R e84 h34);
let h40:=f2 (L e46 h11) (L e85 h29);
let h36:=f0 (L e78 h25) (R e95 h40);
let h19:=f2 (R e64 h36) (R e62 h29);
let h35:=f0 (L e83 h28) (L e63 h19);
let h37:=f0 (L e79 h25) (L e65 h19);
let h3:=f1 (R e16 h20) (R e15 h19);
B (R e90 h37) (L e17 h3) (R e89 h32)) (fun h20=>s01 (R e89 h32) (fun h31=>let h3:=f1 (R e17 h31) (R e16 h20);
let h16:=f2 (R e57 h31) (L e14 h3);
let h22:=f2 (R e73 h31) (R e71 h25);
let h37:=f2 (L e90 h31) (L e79 h25);
let h43:=f1 (L e91 h31) (L e68 h20);
let h19:=f0 (L e15 h3) (R e65 h37);
let h29:=f1 (L e62 h19) (L e67 h20);
let h35:=f2 (L e63 h19) (L e83 h28);
let h36:=f2 (L e64 h19) (L e78 h25);
B (L e46 h11) (L e85 h29) (L e95 h36)) (fun h31=>let h3:=f0 (R e17 h31) (R e16 h20);
let h16:=f2 (L e14 h3) (R e57 h31);
let h43:=f0 (L e91 h31) (L e68 h20);
let h35:=f2 (R e94 h43) (L e83 h28);
let h0:=f1 (R e1 h21) (R e2 h35);
let h6:=f0 (R e26 h31) (R e27 h35);
let h13:=f0 (L e0 h0) (R e50 h18);
let h19:=f1 (L e15 h3) (R e63 h35);
let h29:=f0 (L e62 h19) (L e67 h20);
B (L e28 h6) (L e4 h0) (L e58 h16)))))) (fun h11=>let h40:=f2 (L e86 h30) (L e46 h11);
s01 (R e70 h33) (fun h21=>s12 (R e36 h12) (fun h9=>s12 (L e69 h21) (fun h28=>s02 (R e6 h10) (fun h1=>let h15:=f2 (L e8 h1) (R e55 h28);
let h18:=f0 (L e42 h10) (L e54 h15);
let h13:=f1 (R e50 h18) (R e51 h33);
let h0:=f2 (R e1 h21) (R e0 h13);
let h7:=f0 (R e29 h13) (R e30 h15);
let h35:=f0 (L e83 h28) (L e2 h0);
let h39:=f1 (L e32 h7) (L e4 h0);
let h6:=f2 (R e27 h35) (R e28 h39);
s01 (L e26 h6) (fun h31=>let h16:=f2 (R e57 h31) (R e58 h39);
let h26:=f1 (L e31 h7) (L e56 h16);
let h3:=f1 (R e17 h31) (R e14 h16);
let h4:=f0 (R e20 h26) (R e19 h15);
let h19:=f2 (R e63 h35) (L e15 h3);
let h22:=f2 (R e73 h31) (R e72 h26);
let h37:=f1 (L e90 h31) (L e65 h19);
let h2:=f1 (R e10 h4) (R e12 h22);
let h25:=f0 (R e79 h37) (L e71 h22);
let h32:=f2 (L e77 h25) (L e13 h2);
let h36:=f1 (L e78 h25) (L e64 h19);
let h14:=f2 (R e52 h25) (L e11 h2);
B (L e75 h23) (R e81 h36) (L e53 h14)) (fun h31=>let h43:=f2 (L e94 h35) (L e91 h31);
let h20:=f0 (R e66 h28) (R e68 h43);
let h29:=f1 (L e67 h20) (R e85 h40);
let h3:=f2 (R e16 h20) (R e17 h31);
let h16:=f0 (R e57 h31) (L e14 h3);
B (R e63 h35) (R e62 h29) (L e15 h3))) (fun h1=>let h8:=f1 (R e34 h23) (L e5 h1);
let h15:=f0 (R e55 h28) (L e8 h1);
let h18:=f2 (L e54 h15) (L e42 h10);
let h4:=f2 (R e19 h15) (R e18 h8);
s01 (R e10 h4) (fun h2=>let h14:=f2 (L e11 h2) (L e33 h8);
let h27:=f1 (L e75 h23) (L e53 h14);
let h36:=f0 (L e81 h27) (R e95 h40);
let h25:=f1 (R e78 h36) (L e52 h14);
let h32:=f2 (L e13 h2) (L e77 h25);
let h38:=f0 (L e35 h8) (L e92 h32);
let h17:=f2 (R e60 h38) (L e37 h9);
let h22:=f2 (L e12 h2) (R e71 h25);
s12 (R e64 h36) (fun h19=>let h29:=f0 (L e62 h19) (R e85 h40);
let h34:=f2 (L e84 h29) (L e40 h9);
let h20:=f2 (R e67 h29) (R e66 h28);
let h3:=f0 (R e15 h19) (R e16 h20);
let h31:=f1 (L e17 h3) (L e73 h22);
let h43:=f0 (L e91 h31) (L e68 h20);
let h16:=f2 (L e14 h3) (R e57 h31);
let h35:=f2 (R e94 h43) (L e63 h19);
let h0:=f1 (R e1 h21) (R e2 h35);
let h6:=f0 (R e26 h31) (R e27 h35);
let h13:=f0 (L e0 h0) (R e50 h18);
B (L e28 h6) (L e4 h0) (L e58 h16)) (fun h19=>let h35:=f0 (L e83 h28) (L e63 h19);
let h37:=f0 (L e79 h25) (L e65 h19);
let h31:=f1 (R e90 h37) (L e73 h22);
let h43:=f2 (L e94 h35) (L e91 h31);
let h3:=f0 (R e17 h31) (R e15 h19);
let h6:=f2 (R e27 h35) (R e26 h31);
let h16:=f2 (L e14 h3) (R e57 h31);
B (L e16 h3) (R e66 h28) (R e68 h43))) (fun h2=>s02 (L e37 h9) (fun h17=>let h38:=f2 (L e60 h17) (L e35 h8);
let h0:=f1 (R e1 h21) (R e3 h38);
let h13:=f0 (L e0 h0) (R e50 h18);
let h32:=f0 (L e13 h2) (R e92 h38);
s01 (L e20 h4) (fun h26=>let h22:=f2 (R e72 h26) (L e12 h2);
let h25:=f1 (R e77 h32) (L e71 h22);
let h31:=f1 (R e89 h32) (L e73 h22);
let h36:=f0 (L e78 h25) (R e95 h40);
let h16:=f2 (R e56 h26) (R e57 h31);
let h39:=f0 (L e4 h0) (L e58 h16);
let h3:=f0 (R e17 h31) (R e14 h16);
let h6:=f2 (R e28 h39) (R e26 h31);
let h20:=f2 (L e16 h3) (R e66 h28);
let h35:=f0 (L e2 h0) (L e27 h6);
B (L e94 h35) (L e91 h31) (L e68 h20)) (fun h26=>let h7:=f2 (R e29 h13) (R e31 h26);
let h39:=f0 (L e4 h0) (L e32 h7);
let h16:=f2 (R e58 h39) (R e56 h26);
let h31:=f1 (R e89 h32) (L e57 h16);
let h3:=f0 (R e17 h31) (R e14 h16);
let h6:=f2 (R e28 h39) (R e26 h31);
let h20:=f2 (L e16 h3) (R e66 h28);
let h35:=f0 (L e2 h0) (L e27 h6);
B (L e94 h35) (L e91 h31) (L e68 h20))) (fun h17=>let h38:=f0 (L e35 h8) (L e60 h17);
let h32:=f2 (R e92 h38) (L e13 h2);
s01 (R e77 h32) (fun h25=>let h14:=f2 (R e52 h25) (L e11 h2);
let h22:=f2 (R e71 h25) (L e12 h2);
let h27:=f1 (L e75 h23) (L e53 h14);
B (L e78 h25) (L e81 h27) (R e95 h40)) (fun h25=>let h36:=f0 (L e78 h25) (R e95 h40);
s12 (R e64 h36) (fun h19=>let h29:=f0 (L e62 h19) (R e85 h40);
let h34:=f2 (L e84 h29) (L e40 h9);
let h20:=f2 (R e67 h29) (R e66 h28);
let h3:=f0 (R e15 h19) (R e16 h20);
let h31:=f1 (L e17 h3) (R e89 h32);
let h43:=f0 (L e91 h31) (L e68 h20);
let h16:=f2 (L e14 h3) (R e57 h31);
let h35:=f2 (R e94 h43) (L e63 h19);
let h0:=f1 (R e1 h21) (R e2 h35);
let h6:=f0 (R e26 h31) (R e27 h35);
let h13:=f0 (L e0 h0) (R e50 h18);
B (L e28 h6) (L e4 h0) (L e58 h16)) (fun h19=>let h35:=f0 (L e83 h28) (L e63 h19);
let h37:=f0 (L e79 h25) (L e65 h19);
let h31:=f1 (R e90 h37) (R e89 h32);
let h43:=f2 (L e94 h35) (L e91 h31);
let h3:=f0 (R e17 h31) (R e15 h19);
let h6:=f2 (R e27 h35) (R e26 h31);
let h16:=f2 (L e14 h3) (R e57 h31);
B (L e16 h3) (R e66 h28) (R e68 h43))))))) (fun h28=>let h34:=f0 (L e40 h9) (L e82 h28);
let h29:=f1 (R e84 h34) (R e85 h40);
let h20:=f0 (R e67 h29) (R e66 h28);
s02 (R e62 h29) (fun h19=>let h35:=f1 (L e63 h19) (L e83 h28);
let h36:=f1 (L e64 h19) (R e95 h40);
let h43:=f2 (L e68 h20) (L e94 h35);
let h0:=f2 (R e1 h21) (R e2 h35);
let h27:=f2 (L e75 h23) (R e81 h36);
s02 (R e78 h36) (fun h25=>let h14:=f1 (R e52 h25) (R e53 h27);
let h8:=f2 (R e34 h23) (R e33 h14);
let h1:=f0 (R e6 h10) (R e5 h8);
let h15:=f1 (L e8 h1) (R e55 h28);
let h4:=f0 (R e19 h15) (R e18 h8);
let h2:=f2 (R e10 h4) (R e11 h14);
let h22:=f1 (R e71 h25) (L e12 h2);
let h26:=f2 (L e20 h4) (L e72 h22);
let h31:=f0 (L e73 h22) (R e91 h43);
let h32:=f1 (L e77 h25) (L e13 h2);
let h38:=f0 (L e92 h32) (L e3 h0);
let h6:=f2 (R e26 h31) (R e27 h35);
let h7:=f0 (R e30 h15) (R e31 h26);
let h13:=f1 (L e29 h7) (L e0 h0);
let h16:=f1 (R e57 h31) (R e56 h26);
let h17:=f2 (R e60 h38) (L e37 h9);
B (L e32 h7) (L e58 h16) (L e4 h0)) (fun h25=>let h37:=f1 (L e65 h19) (L e79 h25);
let h31:=f0 (R e90 h37) (R e91 h43);
let h32:=f1 (L e89 h31) (L e77 h25);
let h38:=f0 (L e92 h32) (L e3 h0);
let h6:=f2 (R e26 h31) (R e27 h35);
let h17:=f2 (R e60 h38) (L e37 h9);
let h22:=f1 (R e73 h31) (R e71 h25);
s12 (R e34 h23) (fun h8=>let h14:=f0 (L e33 h8) (R e52 h25);
let h2:=f2 (R e11 h14) (R e12 h22);
let h4:=f0 (R e18 h8) (L e10 h2);
let h15:=f1 (L e19 h4) (R e55 h28);
let h26:=f2 (L e20 h4) (L e72 h22);
let h7:=f0 (R e30 h15) (R e31 h26);
let h13:=f1 (L e29 h7) (L e0 h0);
let h16:=f1 (R e57 h31) (R e56 h26);
B (L e32 h7) (L e58 h16) (L e4 h0)) (fun h8=>let h1:=f0 (R e6 h10) (R e5 h8);
let h15:=f1 (L e8 h1) (R e55 h28);
let h4:=f0 (R e19 h15) (R e18 h8);
let h26:=f2 (L e20 h4) (L e72 h22);
let h2:=f2 (R e10 h4) (R e12 h22);
let h7:=f0 (R e30 h15) (R e31 h26);
let h13:=f1 (L e29 h7) (L e0 h0);
let h16:=f1 (R e57 h31) (R e56 h26);
B (L e32 h7) (L e58 h16) (L e4 h0)))) (fun h19=>let h3:=f1 (R e16 h20) (R e15 h19);
s02 (L e17 h3) (fun h31=>let h16:=f2 (R e57 h31) (L e14 h3);
let h37:=f1 (L e90 h31) (L e65 h19);
s02 (R e79 h37) (fun h25=>let h36:=f1 (L e78 h25) (L e64 h19);
let h27:=f2 (L e75 h23) (R e81 h36);
let h14:=f1 (R e52 h25) (R e53 h27);
let h8:=f2 (R e34 h23) (R e33 h14);
let h1:=f0 (R e6 h10) (R e5 h8);
let h15:=f1 (L e8 h1) (R e55 h28);
let h4:=f0 (R e19 h15) (R e18 h8);
let h26:=f1 (L e20 h4) (L e56 h16);
let h2:=f2 (R e10 h4) (R e11 h14);
B (R e71 h25) (R e72 h26) (L e12 h2)) (fun h25=>let h22:=f1 (R e73 h31) (R e71 h25);
let h26:=f0 (L e72 h22) (L e56 h16);
let h32:=f1 (L e89 h31) (L e77 h25);
s02 (R e6 h10) (fun h1=>let h15:=f1 (L e8 h1) (R e55 h28);
let h4:=f2 (R e20 h26) (R e19 h15);
let h7:=f2 (R e31 h26) (R e30 h15);
let h8:=f1 (L e5 h1) (L e18 h4);
let h14:=f0 (L e33 h8) (R e52 h25);
B (R e11 h14) (R e12 h22) (R e10 h4)) (fun h1=>let h8:=f1 (R e34 h23) (L e5 h1);
let h14:=f0 (L e33 h8) (R e52 h25);
let h2:=f2 (R e11 h14) (R e12 h22);
B (R e20 h26) (R e18 h8) (L e10 h2)))) (fun h31=>let h16:=f0 (L e14 h3) (R e57 h31);
let h43:=f1 (L e68 h20) (L e91 h31);
let h35:=f0 (R e94 h43) (L e63 h19);
let h6:=f1 (R e27 h35) (R e26 h31);
let h39:=f2 (L e58 h16) (L e28 h6);
let h0:=f1 (R e1 h21) (R e4 h39);
let h13:=f0 (L e0 h0) (R e51 h33);
let h18:=f2 (L e50 h13) (L e42 h10);
let h7:=f1 (R e29 h13) (R e32 h39);
let h15:=f0 (L e30 h7) (R e54 h18);
let h26:=f2 (L e56 h16) (L e31 h7);
let h1:=f2 (R e8 h15) (R e6 h10);
let h4:=f1 (R e19 h15) (R e20 h26);
B (R e34 h23) (L e18 h4) (L e5 h1))))) (fun h9=>let h17:=f0 (L e41 h10) (L e37 h9);
let h34:=f0 (L e45 h11) (L e40 h9);
let h29:=f1 (R e84 h34) (R e85 h40);
s12 (R e1 h21) (fun h0=>let h13:=f0 (L e0 h0) (R e51 h33);
let h18:=f2 (L e50 h13) (L e42 h10);
let h38:=f2 (L e60 h17) (L e3 h0);
let h8:=f1 (R e34 h23) (R e35 h38);
s02 (R e62 h29) (fun h19=>let h35:=f2 (L e63 h19) (L e2 h0);
let h36:=f1 (L e64 h19) (R e95 h40);
let h27:=f2 (L e75 h23) (R e81 h36);
let h28:=f1 (L e69 h21) (R e83 h35);
let h14:=f0 (L e33 h8) (R e53 h27);
let h15:=f0 (R e55 h28) (R e54 h18);
let h25:=f2 (L e52 h14) (R e78 h36);
let h37:=f1 (L e65 h19) (L e79 h25);
let h1:=f2 (R e8 h15) (R e5 h8);
let h4:=f2 (R e19 h15) (R e18 h8);
let h2:=f1 (R e11 h14) (R e10 h4);
let h22:=f0 (L e12 h2) (R e71 h25);
let h26:=f1 (L e72 h22) (L e20 h4);
let h31:=f2 (L e73 h22) (R e90 h37);
let h32:=f0 (L e13 h2) (L e77 h25);
let h3:=f1 (R e15 h19) (R e17 h31);
let h7:=f2 (R e29 h13) (R e31 h26);
let h16:=f0 (L e14 h3) (R e57 h31);
B (L e58 h16) (L e4 h0) (L e32 h7)) (fun h19=>let h35:=f0 (L e2 h0) (L e63 h19);
s01 (R e15 h19) (fun h3=>let h20:=f2 (L e16 h3) (R e67 h29);
let h28:=f1 (L e69 h21) (L e66 h20);
let h43:=f1 (L e94 h35) (L e68 h20);
let h15:=f0 (R e55 h28) (R e54 h18);
let h31:=f2 (L e17 h3) (R e91 h43);
let h1:=f2 (R e8 h15) (R e5 h8);
let h4:=f2 (R e19 h15) (R e18 h8);
let h6:=f1 (R e27 h35) (R e26 h31);
let h16:=f1 (L e14 h3) (R e57 h31);
let h26:=f0 (L e56 h16) (L e20 h4);
let h22:=f1 (R e72 h26) (R e73 h31);
let h2:=f0 (R e12 h22) (R e10 h4);
let h14:=f2 (L e11 h2) (L e33 h8);
let h25:=f0 (L e71 h22) (L e52 h14);
let h27:=f1 (L e75 h23) (L e53 h14);
let h32:=f1 (L e13 h2) (L e89 h31);
B (L e78 h25) (L e81 h27) (L e64 h19)) (fun h3=>s12 (R e29 h13) (fun h7=>let h15:=f0 (L e30 h7) (R e54 h18);
let h1:=f2 (R e8 h15) (R e5 h8);
let h4:=f2 (R e19 h15) (R e18 h8);
let h26:=f0 (L e31 h7) (L e20 h4);
let h16:=f2 (R e56 h26) (L e14 h3);
let h31:=f0 (L e17 h3) (L e57 h16);
let h32:=f1 (L e89 h31) (R e92 h38);
let h37:=f1 (L e90 h31) (L e65 h19);
let h39:=f0 (L e4 h0) (L e58 h16);
let h2:=f0 (R e13 h32) (R e10 h4);
let h14:=f2 (L e11 h2) (L e33 h8);
let h25:=f0 (R e77 h32) (L e52 h14);
let h27:=f1 (L e75 h23) (L e53 h14);
B (L e78 h25) (L e81 h27) (L e64 h19)) (fun h7=>let h39:=f0 (L e4 h0) (L e32 h7);
let h16:=f2 (R e58 h39) (L e14 h3);
let h31:=f0 (L e17 h3) (L e57 h16);
let h32:=f1 (L e89 h31) (R e92 h38);
let h37:=f1 (L e90 h31) (L e65 h19);
s02 (R e77 h32) (fun h25=>let h14:=f2 (R e52 h25) (L e33 h8);
let h27:=f1 (L e75 h23) (L e53 h14);
B (L e78 h25) (L e81 h27) (L e64 h19)) (fun h25=>let h14:=f0 (L e33 h8) (R e52 h25);
let h22:=f1 (R e73 h31) (R e71 h25);
let h26:=f0 (L e72 h22) (L e31 h7);
let h2:=f2 (R e11 h14) (R e12 h22);
B (R e20 h26) (R e18 h8) (L e10 h2)))))) (fun h0=>let h38:=f1 (L e60 h17) (L e3 h0);
let h8:=f2 (R e34 h23) (R e35 h38);
let h1:=f0 (R e6 h10) (R e5 h8);
s01 (R e18 h8) (fun h4=>s12 (L e8 h1) (fun h15=>let h28:=f2 (L e69 h21) (L e55 h15);
let h20:=f0 (R e67 h29) (R e66 h28);
s02 (R e62 h29) (fun h19=>let h35:=f1 (L e63 h19) (L e2 h0);
let h36:=f1 (L e64 h19) (R e95 h40);
let h43:=f2 (L e68 h20) (L e94 h35);
let h27:=f2 (L e75 h23) (R e81 h36);
s01 (R e91 h43) (fun h31=>let h6:=f2 (R e26 h31) (R e27 h35);
let h32:=f2 (L e89 h31) (R e92 h38);
let h2:=f1 (R e10 h4) (R e13 h32);
let h14:=f0 (L e11 h2) (L e33 h8);
let h22:=f2 (R e73 h31) (L e12 h2);
B (L e52 h14) (R e78 h36) (L e71 h22)) (fun h31=>let h3:=f2 (R e15 h19) (R e17 h31);
let h16:=f0 (R e57 h31) (L e14 h3);
let h37:=f2 (L e65 h19) (L e90 h31);
let h39:=f1 (L e58 h16) (L e4 h0);
let h25:=f0 (R e78 h36) (R e79 h37);
let h32:=f2 (L e77 h25) (L e89 h31);
let h2:=f1 (R e10 h4) (R e13 h32);
B (R e52 h25) (L e11 h2) (L e33 h8))) (fun h19=>let h3:=f1 (R e16 h20) (R e15 h19);
s02 (L e17 h3) (fun h31=>let h16:=f2 (R e57 h31) (L e14 h3);
let h26:=f1 (L e20 h4) (L e56 h16);
let h32:=f2 (L e89 h31) (R e92 h38);
let h37:=f1 (L e90 h31) (L e65 h19);
let h2:=f1 (R e10 h4) (R e13 h32);
let h14:=f0 (L e11 h2) (L e33 h8);
let h22:=f2 (R e73 h31) (L e12 h2);
B (L e52 h14) (R e79 h37) (L e71 h22)) (fun h31=>let h16:=f0 (L e14 h3) (R e57 h31);
let h32:=f0 (R e92 h38) (L e89 h31);
let h39:=f1 (L e58 h16) (L e4 h0);
let h43:=f1 (L e68 h20) (L e91 h31);
let h6:=f0 (R e28 h39) (R e26 h31);
B (L e27 h6) (R e94 h43) (L e2 h0)))) (fun h15=>let h18:=f0 (L e42 h10) (L e54 h15);
let h28:=f1 (L e69 h21) (L e55 h15);
let h35:=f0 (L e83 h28) (L e2 h0);
let h13:=f1 (R e50 h18) (L e0 h0);
let h19:=f2 (R e63 h35) (R e62 h29);
let h7:=f0 (R e29 h13) (R e30 h15);
let h39:=f1 (L e32 h7) (L e4 h0);
let h6:=f2 (R e27 h35) (R e28 h39);
s01 (L e26 h6) (fun h31=>let h3:=f1 (R e17 h31) (R e15 h19);
let h16:=f2 (R e57 h31) (L e14 h3);
let h26:=f1 (L e20 h4) (L e56 h16);
let h32:=f2 (L e89 h31) (R e92 h38);
let h37:=f1 (L e90 h31) (L e65 h19);
let h2:=f1 (R e10 h4) (R e13 h32);
let h14:=f0 (L e11 h2) (L e33 h8);
let h22:=f2 (R e73 h31) (L e12 h2);
B (L e52 h14) (R e79 h37) (L e71 h22)) (fun h31=>let h3:=f0 (R e17 h31) (R e15 h19);
let h16:=f2 (L e14 h3) (R e57 h31);
let h20:=f2 (L e16 h3) (R e66 h28);
let h26:=f1 (L e20 h4) (L e56 h16);
let h37:=f0 (L e90 h31) (L e65 h19);
B (L e94 h35) (L e91 h31) (L e68 h20)))) (fun h4=>let h15:=f2 (L e8 h1) (L e19 h4);
let h18:=f0 (L e42 h10) (L e54 h15);
let h28:=f1 (L e69 h21) (L e55 h15);
let h35:=f0 (L e83 h28) (L e2 h0);
let h13:=f1 (R e50 h18) (L e0 h0);
let h19:=f2 (R e63 h35) (R e62 h29);
let h7:=f0 (R e29 h13) (R e30 h15);
let h26:=f2 (L e31 h7) (L e20 h4);
let h39:=f1 (L e32 h7) (L e4 h0);
let h6:=f2 (R e27 h35) (R e28 h39);
let h16:=f0 (R e58 h39) (R e56 h26);
let h31:=f1 (L e57 h16) (L e26 h6);
let h37:=f0 (L e90 h31) (L e65 h19);
let h43:=f2 (L e94 h35) (L e91 h31);
B (R e14 h16) (R e17 h31) (R e15 h19))))) (fun h21=>let h9:=f2 (R e36 h12) (R e38 h21);
let h17:=f0 (L e41 h10) (L e37 h9);
let h34:=f0 (L e45 h11) (L e40 h9);
let h28:=f2 (R e82 h34) (L e69 h21);
let h29:=f1 (R e84 h34) (R e85 h40);
let h20:=f0 (R e67 h29) (R e66 h28);
s01 (R e55 h28) (fun h15=>let h1:=f2 (R e8 h15) (R e6 h10);
let h8:=f1 (R e34 h23) (L e5 h1);
let h18:=f2 (L e54 h15) (L e42 h10);
let h38:=f2 (L e60 h17) (L e35 h8);
let h0:=f0 (R e1 h21) (R e3 h38);
let h4:=f2 (R e19 h15) (R e18 h8);
let h13:=f1 (L e0 h0) (R e50 h18);
let h35:=f1 (L e2 h0) (L e83 h28);
let h43:=f2 (L e68 h20) (L e94 h35);
let h7:=f2 (R e30 h15) (R e29 h13);
let h39:=f1 (L e4 h0) (L e32 h7);
s01 (R e91 h43) (fun h31=>let h6:=f2 (R e26 h31) (R e27 h35);
let h16:=f2 (R e57 h31) (R e58 h39);
let h32:=f1 (L e89 h31) (R e92 h38);
let h2:=f0 (R e13 h32) (R e10 h4);
let h3:=f1 (R e16 h20) (R e14 h16);
let h14:=f2 (L e11 h2) (L e33 h8);
let h25:=f0 (R e77 h32) (L e52 h14);
let h27:=f1 (L e75 h23) (L e53 h14);
B (L e78 h25) (L e81 h27) (R e95 h40)) (fun h31=>let h3:=f2 (R e16 h20) (R e17 h31);
let h16:=f0 (R e57 h31) (L e14 h3);
let h19:=f0 (R e62 h29) (L e15 h3);
let h26:=f1 (L e56 h16) (L e20 h4);
let h32:=f0 (L e89 h31) (R e92 h38);
let h36:=f1 (L e64 h19) (R e95 h40);
let h37:=f2 (L e65 h19) (L e90 h31);
let h2:=f1 (R e13 h32) (R e10 h4);
B (R e77 h32) (R e78 h36) (R e79 h37))) (fun h15=>s12 (R e34 h23) (fun h8=>let h38:=f2 (L e60 h17) (L e35 h8);
let h0:=f0 (R e1 h21) (R e3 h38);
let h13:=f1 (L e0 h0) (R e51 h33);
let h35:=f1 (L e2 h0) (L e83 h28);
let h43:=f2 (L e68 h20) (L e94 h35);
s02 (R e62 h29) (fun h19=>let h36:=f1 (L e64 h19) (R e95 h40);
let h27:=f2 (L e75 h23) (R e81 h36);
let h14:=f0 (L e33 h8) (R e53 h27);
let h25:=f2 (L e52 h14) (R e78 h36);
let h37:=f1 (L e65 h19) (L e79 h25);
let h31:=f0 (R e90 h37) (R e91 h43);
let h32:=f1 (L e89 h31) (L e77 h25);
let h2:=f2 (R e11 h14) (R e13 h32);
let h4:=f0 (R e18 h8) (L e10 h2);
let h6:=f2 (R e26 h31) (R e27 h35);
let h22:=f1 (R e73 h31) (L e12 h2);
let h26:=f2 (L e20 h4) (L e72 h22);
let h39:=f1 (L e4 h0) (L e28 h6);
let h7:=f0 (R e29 h13) (R e31 h26);
B (R e57 h31) (R e58 h39) (R e56 h26)) (fun h19=>let h3:=f1 (R e16 h20) (R e15 h19);
let h31:=f0 (L e17 h3) (R e91 h43);
let h32:=f1 (L e89 h31) (R e92 h38);
let h37:=f1 (L e90 h31) (L e65 h19);
let h6:=f2 (R e26 h31) (R e27 h35);
let h16:=f2 (R e57 h31) (L e14 h3);
let h39:=f1 (L e4 h0) (L e28 h6);
s02 (R e77 h32) (fun h25=>let h14:=f2 (R e52 h25) (L e33 h8);
let h27:=f1 (L e75 h23) (L e53 h14);
B (L e78 h25) (L e81 h27) (L e64 h19)) (fun h25=>let h14:=f0 (L e33 h8) (R e52 h25);
let h22:=f1 (R e73 h31) (R e71 h25);
let h26:=f0 (L e72 h22) (L e56 h16);
let h2:=f2 (R e11 h14) (R e12 h22);
B (R e20 h26) (R e18 h8) (L e10 h2)))) (fun h8=>let h1:=f0 (R e6 h10) (R e5 h8);
let h4:=f0 (R e19 h15) (R e18 h8);
let h38:=f1 (L e60 h17) (L e35 h8);
s02 (R e62 h29) (fun h19=>let h35:=f1 (L e63 h19) (L e83 h28);
let h36:=f1 (L e64 h19) (R e95 h40);
let h43:=f2 (L e68 h20) (L e94 h35);
let h27:=f2 (L e75 h23) (R e81 h36);
s01 (R e91 h43) (fun h31=>let h6:=f2 (R e26 h31) (R e27 h35);
let h32:=f2 (L e89 h31) (R e92 h38);
let h2:=f1 (R e10 h4) (R e13 h32);
let h14:=f0 (L e11 h2) (L e33 h8);
let h22:=f2 (R e73 h31) (L e12 h2);
B (L e52 h14) (R e78 h36) (L e71 h22)) (fun h31=>let h3:=f2 (R e15 h19) (R e17 h31);
let h16:=f0 (R e57 h31) (L e14 h3);
let h37:=f2 (L e65 h19) (L e90 h31);
let h25:=f0 (R e78 h36) (R e79 h37);
let h32:=f2 (L e77 h25) (L e89 h31);
let h2:=f1 (R e10 h4) (R e13 h32);
B (R e52 h25) (L e11 h2) (L e33 h8))) (fun h19=>let h3:=f1 (R e16 h20) (R e15 h19);
s02 (L e17 h3) (fun h31=>let h16:=f2 (R e57 h31) (L e14 h3);
let h26:=f1 (L e20 h4) (L e56 h16);
let h32:=f2 (L e89 h31) (R e92 h38);
let h37:=f1 (L e90 h31) (L e65 h19);
let h2:=f1 (R e10 h4) (R e13 h32);
let h14:=f0 (L e11 h2) (L e33 h8);
let h22:=f2 (R e73 h31) (L e12 h2);
B (L e52 h14) (R e79 h37) (L e71 h22)) (fun h31=>let h16:=f0 (L e14 h3) (R e57 h31);
let h32:=f0 (R e92 h38) (L e89 h31);
let h43:=f1 (L e68 h20) (L e91 h31);
let h35:=f0 (R e94 h43) (L e63 h19);
let h0:=f2 (R e2 h35) (R e1 h21);
let h6:=f1 (R e27 h35) (R e26 h31);
B (L e58 h16) (L e28 h6) (L e4 h0))))))))
  )
