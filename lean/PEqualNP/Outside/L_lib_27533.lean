theorem PEqualNP.Outside.L_lib_27533 : (∀ (E : List (Nat × Nat)),
  E = [(0, 1), (0, 8), (0, 15), (0, 40), (1, 3), (1, 22), (1, 34), (1, 37), (2, 13), (2, 31), (2, 39), (3, 29), (3, 38), (3, 42), (4, 9), (4, 19), (4, 37), (5, 9), (5, 11), (5, 19), (5, 36), (6, 8), (6, 22), (6, 23), (6, 40), (7, 11), (7, 13), (7, 26), (7, 39), (7, 43), (8, 21), (8, 29), (8, 33), (9, 17), (9, 20), (10, 17), (10, 18), (10, 23), (10, 43), (11, 12), (11, 37), (11, 39), (12, 19), (12, 23), (12, 43), (13, 37), (13, 39), (14, 33), (14, 35), (14, 37), (14, 42), (15, 29), (15, 34), (15, 38), (16, 18), (16, 37), (16, 39), (17, 36), (17, 41), (18, 31), (18, 36), (19, 29), (20, 37), (20, 41), (21, 32), (21, 34), (21, 40), (22, 30), (22, 38), (22, 40), (23, 29), (23, 31), (24, 30), (24, 32), (24, 40), (25, 28), (25, 30), (25, 32), (26, 37), (26, 41), (27, 28), (27, 30), (27, 34), (27, 38), (28, 35), (28, 42), (31, 37), (32, 33), (32, 35), (34, 42), (36, 39), (41, 43)] →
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
  have ⟨_, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 7) (col 39) (col v)
  have e0 : c 0 ≠ c 1 := perm_ne he28 he0
  have e1 : c 0 ≠ c 8 := perm_ne he28 he1
  have e2 : c 0 ≠ c 15 := perm_ne he28 he2
  have e3 : c 0 ≠ c 40 := perm_ne he28 he3
  have e4 : c 1 ≠ c 3 := perm_ne he28 he4
  have e5 : c 1 ≠ c 22 := perm_ne he28 he5
  have e6 : c 1 ≠ c 34 := perm_ne he28 he6
  have e7 : c 1 ≠ c 37 := perm_ne he28 he7
  have e8 : c 2 ≠ c 13 := perm_ne he28 he8
  have e9 : c 2 ≠ c 31 := perm_ne he28 he9
  have e10 : c 2 ≠ c 39 := perm_ne he28 he10
  have e11 : c 3 ≠ c 29 := perm_ne he28 he11
  have e12 : c 3 ≠ c 38 := perm_ne he28 he12
  have e13 : c 3 ≠ c 42 := perm_ne he28 he13
  have e14 : c 4 ≠ c 9 := perm_ne he28 he14
  have e15 : c 4 ≠ c 19 := perm_ne he28 he15
  have e16 : c 4 ≠ c 37 := perm_ne he28 he16
  have e17 : c 5 ≠ c 9 := perm_ne he28 he17
  have e18 : c 5 ≠ c 11 := perm_ne he28 he18
  have e19 : c 5 ≠ c 19 := perm_ne he28 he19
  have e20 : c 5 ≠ c 36 := perm_ne he28 he20
  have e21 : c 6 ≠ c 8 := perm_ne he28 he21
  have e22 : c 6 ≠ c 22 := perm_ne he28 he22
  have e23 : c 6 ≠ c 23 := perm_ne he28 he23
  have e24 : c 6 ≠ c 40 := perm_ne he28 he24
  have e25 : c 7 ≠ c 11 := perm_ne he28 he25
  have e26 : c 7 ≠ c 13 := perm_ne he28 he26
  have e27 : c 7 ≠ c 26 := perm_ne he28 he27
  have e29 : c 7 ≠ c 43 := perm_ne he28 he29
  have e30 : c 8 ≠ c 21 := perm_ne he28 he30
  have e31 : c 8 ≠ c 29 := perm_ne he28 he31
  have e32 : c 8 ≠ c 33 := perm_ne he28 he32
  have e33 : c 9 ≠ c 17 := perm_ne he28 he33
  have e34 : c 9 ≠ c 20 := perm_ne he28 he34
  have e35 : c 10 ≠ c 17 := perm_ne he28 he35
  have e36 : c 10 ≠ c 18 := perm_ne he28 he36
  have e37 : c 10 ≠ c 23 := perm_ne he28 he37
  have e38 : c 10 ≠ c 43 := perm_ne he28 he38
  have e39 : c 11 ≠ c 12 := perm_ne he28 he39
  have e40 : c 11 ≠ c 37 := perm_ne he28 he40
  have e41 : c 11 ≠ c 39 := perm_ne he28 he41
  have e42 : c 12 ≠ c 19 := perm_ne he28 he42
  have e43 : c 12 ≠ c 23 := perm_ne he28 he43
  have e44 : c 12 ≠ c 43 := perm_ne he28 he44
  have e46 : c 13 ≠ c 39 := perm_ne he28 he46
  have e47 : c 14 ≠ c 33 := perm_ne he28 he47
  have e48 : c 14 ≠ c 35 := perm_ne he28 he48
  have e49 : c 14 ≠ c 37 := perm_ne he28 he49
  have e50 : c 14 ≠ c 42 := perm_ne he28 he50
  have e51 : c 15 ≠ c 29 := perm_ne he28 he51
  have e52 : c 15 ≠ c 34 := perm_ne he28 he52
  have e53 : c 15 ≠ c 38 := perm_ne he28 he53
  have e54 : c 16 ≠ c 18 := perm_ne he28 he54
  have e55 : c 16 ≠ c 37 := perm_ne he28 he55
  have e56 : c 16 ≠ c 39 := perm_ne he28 he56
  have e57 : c 17 ≠ c 36 := perm_ne he28 he57
  have e58 : c 17 ≠ c 41 := perm_ne he28 he58
  have e59 : c 18 ≠ c 31 := perm_ne he28 he59
  have e60 : c 18 ≠ c 36 := perm_ne he28 he60
  have e61 : c 19 ≠ c 29 := perm_ne he28 he61
  have e62 : c 20 ≠ c 37 := perm_ne he28 he62
  have e63 : c 20 ≠ c 41 := perm_ne he28 he63
  have e64 : c 21 ≠ c 32 := perm_ne he28 he64
  have e65 : c 21 ≠ c 34 := perm_ne he28 he65
  have e66 : c 21 ≠ c 40 := perm_ne he28 he66
  have e67 : c 22 ≠ c 30 := perm_ne he28 he67
  have e68 : c 22 ≠ c 38 := perm_ne he28 he68
  have e69 : c 22 ≠ c 40 := perm_ne he28 he69
  have e70 : c 23 ≠ c 29 := perm_ne he28 he70
  have e71 : c 23 ≠ c 31 := perm_ne he28 he71
  have e72 : c 24 ≠ c 30 := perm_ne he28 he72
  have e73 : c 24 ≠ c 32 := perm_ne he28 he73
  have e74 : c 24 ≠ c 40 := perm_ne he28 he74
  have e75 : c 25 ≠ c 28 := perm_ne he28 he75
  have e76 : c 25 ≠ c 30 := perm_ne he28 he76
  have e77 : c 25 ≠ c 32 := perm_ne he28 he77
  have e78 : c 26 ≠ c 37 := perm_ne he28 he78
  have e79 : c 26 ≠ c 41 := perm_ne he28 he79
  have e80 : c 27 ≠ c 28 := perm_ne he28 he80
  have e81 : c 27 ≠ c 30 := perm_ne he28 he81
  have e82 : c 27 ≠ c 34 := perm_ne he28 he82
  have e83 : c 27 ≠ c 38 := perm_ne he28 he83
  have e84 : c 28 ≠ c 35 := perm_ne he28 he84
  have e85 : c 28 ≠ c 42 := perm_ne he28 he85
  have e86 : c 31 ≠ c 37 := perm_ne he28 he86
  have e87 : c 32 ≠ c 33 := perm_ne he28 he87
  have e88 : c 32 ≠ c 35 := perm_ne he28 he88
  have e89 : c 34 ≠ c 42 := perm_ne he28 he89
  have e90 : c 36 ≠ c 39 := perm_ne he28 he90
  have e91 : c 41 ≠ c 43 := perm_ne he28 he91
  have h7 : c 7 = 0 := perm_a _ _
  have h39 : c 39 = 1 := perm_b he28
  exact (
let h11:=f2 (L e25 h7) (R e41 h39);
let h13:=f2 (L e26 h7) (R e46 h39);
let h2:=f0 (R e10 h39) (R e8 h13);
s12 (L e9 h2) (fun h31=>let h37:=f0 (L e86 h31) (L e40 h11);
let h16:=f2 (R e55 h37) (R e56 h39);
let h18:=f0 (R e59 h31) (L e54 h16);
let h36:=f2 (L e60 h18) (R e90 h39);
s02 (R e71 h31) (fun h23=>let h12:=f1 (R e43 h23) (L e39 h11);
let h43:=f2 (L e29 h7) (L e44 h12);
let h10:=f1 (R e36 h18) (R e38 h43);
let h17:=f0 (L e35 h10) (R e57 h36);
let h41:=f1 (L e58 h17) (R e91 h43);
let h20:=f2 (R e62 h37) (R e63 h41);
let h26:=f2 (L e27 h7) (R e79 h41);
let h9:=f1 (R e33 h17) (R e34 h20);
let h4:=f2 (R e16 h37) (R e14 h9);
let h5:=f0 (R e17 h9) (R e18 h11);
B (L e19 h5) (L e42 h12) (L e15 h4)) (fun h23=>let h10:=f1 (R e36 h18) (R e37 h23);
let h17:=f0 (L e35 h10) (R e57 h36);
let h43:=f2 (L e29 h7) (L e38 h10);
let h41:=f1 (L e58 h17) (R e91 h43);
let h20:=f2 (R e62 h37) (R e63 h41);
let h26:=f2 (L e27 h7) (R e79 h41);
let h9:=f1 (R e33 h17) (R e34 h20);
let h4:=f2 (R e16 h37) (R e14 h9);
let h5:=f0 (R e17 h9) (R e18 h11);
let h19:=f1 (L e19 h5) (L e15 h4);
let h29:=f0 (L e61 h19) (L e70 h23);
let h12:=f0 (R e42 h19) (L e39 h11);
s12 (R e7 h37) (fun h1=>let h3:=f2 (R e11 h29) (L e4 h1);
s01 (R e23 h23) (fun h6=>let h22:=f2 (L e22 h6) (L e5 h1);
let h40:=f1 (L e24 h6) (L e69 h22);
s02 (L e6 h1) (fun h34=>let h21:=f2 (R e65 h34) (R e66 h40);
let h42:=f1 (L e89 h34) (L e13 h3);
let h8:=f1 (L e21 h6) (R e30 h21);
let h14:=f2 (R e49 h37) (R e50 h42);
let h33:=f0 (L e32 h8) (L e47 h14);
let h32:=f1 (R e87 h33) (L e64 h21);
let h35:=f0 (L e88 h32) (L e48 h14);
let h28:=f2 (R e84 h35) (R e85 h42);
let h25:=f0 (R e77 h32) (R e75 h28);
let h27:=f1 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e81 h27) (L e67 h22)) (fun h34=>let h15:=f1 (R e51 h29) (R e52 h34);
let h21:=f0 (R e66 h40) (R e65 h34);
let h38:=f0 (L e53 h15) (L e12 h3);
let h27:=f1 (R e83 h38) (R e82 h34);
let h30:=f0 (L e81 h27) (L e67 h22);
let h24:=f2 (R e72 h30) (R e74 h40);
let h32:=f1 (L e64 h21) (L e73 h24);
let h25:=f2 (R e76 h30) (R e77 h32);
let h28:=f0 (L e80 h27) (L e75 h25);
let h35:=f2 (L e84 h28) (L e88 h32);
let h42:=f1 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e50 h42) (R e48 h35))) (fun h6=>let h8:=f2 (R e31 h29) (L e21 h6);
let h0:=f0 (R e0 h1) (R e1 h8);
let h40:=f2 (L e3 h0) (L e24 h6);
let h22:=f0 (L e5 h1) (R e69 h40);
let h38:=f1 (L e68 h22) (L e12 h3);
let h15:=f2 (L e2 h0) (R e53 h38);
let h34:=f0 (L e6 h1) (L e52 h15);
let h42:=f1 (L e89 h34) (L e13 h3);
let h14:=f2 (R e49 h37) (R e50 h42);
let h21:=f1 (R e65 h34) (L e30 h8);
let h27:=f2 (R e82 h34) (R e83 h38);
let h28:=f0 (R e85 h42) (L e80 h27);
let h30:=f1 (L e67 h22) (L e81 h27);
let h35:=f1 (L e84 h28) (L e48 h14);
let h24:=f0 (R e72 h30) (R e74 h40);
let h25:=f2 (R e75 h28) (R e76 h30);
B (L e73 h24) (L e64 h21) (L e77 h25))) (fun h1=>let h3:=f1 (R e11 h29) (L e4 h1);
s01 (L e5 h1) (fun h22=>let h6:=f1 (R e22 h22) (R e23 h23);
let h8:=f2 (R e31 h29) (L e21 h6);
let h38:=f2 (L e68 h22) (L e12 h3);
let h40:=f2 (L e69 h22) (L e24 h6);
let h15:=f1 (R e51 h29) (R e53 h38);
let h34:=f0 (L e52 h15) (L e6 h1);
let h42:=f2 (L e89 h34) (L e13 h3);
let h0:=f0 (R e2 h15) (R e0 h1);
let h14:=f1 (R e49 h37) (R e50 h42);
let h21:=f1 (R e65 h34) (L e30 h8);
let h27:=f1 (R e82 h34) (R e83 h38);
let h28:=f0 (L e80 h27) (R e85 h42);
let h30:=f2 (L e67 h22) (L e81 h27);
let h33:=f0 (L e47 h14) (L e32 h8);
let h35:=f2 (L e84 h28) (L e48 h14);
let h25:=f1 (R e75 h28) (R e76 h30);
B (R e87 h33) (L e64 h21) (R e88 h35)) (fun h22=>let h6:=f0 (R e22 h22) (R e23 h23);
let h40:=f2 (L e24 h6) (L e69 h22);
s01 (L e6 h1) (fun h34=>let h21:=f1 (R e65 h34) (R e66 h40);
let h42:=f2 (L e89 h34) (L e13 h3);
let h8:=f2 (L e21 h6) (R e30 h21);
let h14:=f1 (R e49 h37) (R e50 h42);
let h33:=f0 (L e47 h14) (L e32 h8);
let h32:=f2 (R e87 h33) (L e64 h21);
let h35:=f0 (L e48 h14) (L e88 h32);
let h28:=f1 (R e84 h35) (R e85 h42);
let h25:=f0 (R e75 h28) (R e77 h32);
let h27:=f2 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e67 h22) (L e81 h27)) (fun h34=>let h15:=f2 (R e51 h29) (R e52 h34);
let h21:=f0 (R e65 h34) (R e66 h40);
let h38:=f0 (L e12 h3) (L e53 h15);
let h27:=f2 (R e83 h38) (R e82 h34);
let h30:=f0 (L e67 h22) (L e81 h27);
let h24:=f1 (R e72 h30) (R e74 h40);
let h32:=f2 (L e64 h21) (L e73 h24);
let h25:=f1 (R e76 h30) (R e77 h32);
let h28:=f0 (L e75 h25) (L e80 h27);
let h35:=f1 (L e84 h28) (L e88 h32);
let h42:=f2 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e48 h35) (R e50 h42)))))) (fun h31=>s01 (R e71 h31) (fun h23=>let h12:=f1 (R e43 h23) (L e39 h11);
let h43:=f2 (L e29 h7) (L e44 h12);
let h10:=f1 (R e37 h23) (R e38 h43);
let h18:=f0 (L e36 h10) (R e59 h31);
let h36:=f2 (L e60 h18) (R e90 h39);
let h16:=f2 (R e54 h18) (R e56 h39);
let h17:=f0 (L e35 h10) (R e57 h36);
let h41:=f1 (L e58 h17) (R e91 h43);
let h26:=f2 (L e27 h7) (R e79 h41);
s02 (L e42 h12) (fun h19=>let h5:=f1 (R e19 h19) (R e18 h11);
let h9:=f2 (R e33 h17) (L e17 h5);
let h20:=f0 (R e63 h41) (L e34 h9);
let h37:=f1 (L e62 h20) (L e40 h11);
B (R e15 h19) (R e16 h37) (R e14 h9)) (fun h19=>let h29:=f1 (L e70 h23) (L e61 h19);
s01 (L e40 h11) (fun h37=>let h4:=f1 (R e16 h37) (R e15 h19);
let h9:=f2 (R e33 h17) (L e14 h4);
B (R e62 h37) (R e63 h41) (L e34 h9)) (fun h37=>let h4:=f0 (R e16 h37) (R e15 h19);
s02 (R e7 h37) (fun h1=>let h3:=f2 (L e4 h1) (R e11 h29);
s12 (L e5 h1) (fun h22=>let h6:=f2 (R e23 h23) (R e22 h22);
let h8:=f0 (R e31 h29) (L e21 h6);
let h38:=f0 (L e68 h22) (L e12 h3);
let h40:=f0 (L e69 h22) (L e24 h6);
let h15:=f2 (R e53 h38) (R e51 h29);
let h34:=f1 (L e6 h1) (L e52 h15);
let h42:=f0 (L e89 h34) (L e13 h3);
let h0:=f1 (R e0 h1) (R e2 h15);
let h14:=f2 (R e50 h42) (R e49 h37);
let h21:=f2 (L e30 h8) (R e65 h34);
let h27:=f2 (R e83 h38) (R e82 h34);
let h28:=f1 (R e85 h42) (L e80 h27);
let h30:=f0 (L e67 h22) (L e81 h27);
let h33:=f1 (L e32 h8) (L e47 h14);
let h35:=f0 (L e84 h28) (L e48 h14);
let h25:=f2 (R e76 h30) (R e75 h28);
B (R e88 h35) (R e87 h33) (L e64 h21)) (fun h22=>let h6:=f1 (R e23 h23) (R e22 h22);
let h40:=f0 (L e24 h6) (L e69 h22);
s12 (L e6 h1) (fun h34=>let h21:=f2 (R e66 h40) (R e65 h34);
let h42:=f0 (L e89 h34) (L e13 h3);
let h8:=f0 (L e21 h6) (R e30 h21);
let h14:=f2 (R e50 h42) (R e49 h37);
let h33:=f1 (L e32 h8) (L e47 h14);
let h32:=f0 (R e87 h33) (L e64 h21);
let h35:=f1 (L e88 h32) (L e48 h14);
let h28:=f2 (R e85 h42) (R e84 h35);
let h25:=f1 (R e77 h32) (R e75 h28);
let h27:=f0 (R e82 h34) (R e80 h28);
B (L e81 h27) (L e76 h25) (L e67 h22)) (fun h34=>let h15:=f0 (R e51 h29) (R e52 h34);
let h21:=f1 (R e66 h40) (R e65 h34);
let h38:=f1 (L e53 h15) (L e12 h3);
let h27:=f0 (R e83 h38) (R e82 h34);
let h30:=f1 (L e81 h27) (L e67 h22);
let h24:=f2 (R e74 h40) (R e72 h30);
let h32:=f0 (L e64 h21) (L e73 h24);
let h25:=f2 (R e77 h32) (R e76 h30);
let h28:=f1 (L e80 h27) (L e75 h25);
let h35:=f2 (L e88 h32) (L e84 h28);
let h42:=f0 (L e85 h28) (L e13 h3);
B (R e50 h42) (R e49 h37) (R e48 h35)))) (fun h1=>let h3:=f0 (R e11 h29) (L e4 h1);
s12 (R e23 h23) (fun h6=>let h22:=f0 (L e22 h6) (L e5 h1);
let h40:=f2 (L e69 h22) (L e24 h6);
s01 (L e6 h1) (fun h34=>let h15:=f2 (R e52 h34) (R e51 h29);
let h21:=f1 (R e65 h34) (R e66 h40);
let h38:=f1 (L e12 h3) (L e53 h15);
let h27:=f2 (R e82 h34) (R e83 h38);
let h30:=f1 (L e67 h22) (L e81 h27);
let h24:=f0 (R e72 h30) (R e74 h40);
let h32:=f2 (L e73 h24) (L e64 h21);
let h25:=f0 (R e76 h30) (R e77 h32);
let h28:=f1 (L e75 h25) (L e80 h27);
let h35:=f0 (L e84 h28) (L e88 h32);
let h42:=f2 (L e13 h3) (L e85 h28);
B (R e48 h35) (R e49 h37) (R e50 h42)) (fun h34=>let h21:=f0 (R e65 h34) (R e66 h40);
let h42:=f2 (L e13 h3) (L e89 h34);
let h8:=f2 (R e30 h21) (L e21 h6);
let h14:=f0 (R e49 h37) (R e50 h42);
let h33:=f1 (L e47 h14) (L e32 h8);
let h32:=f2 (L e64 h21) (R e87 h33);
let h35:=f1 (L e48 h14) (L e88 h32);
let h28:=f0 (R e84 h35) (R e85 h42);
let h25:=f1 (R e75 h28) (R e77 h32);
let h27:=f2 (R e80 h28) (R e82 h34);
B (L e67 h22) (L e76 h25) (L e81 h27))) (fun h6=>let h8:=f0 (R e31 h29) (L e21 h6);
let h0:=f1 (R e1 h8) (R e0 h1);
let h40:=f0 (L e3 h0) (L e24 h6);
let h22:=f1 (R e69 h40) (L e5 h1);
let h38:=f2 (L e12 h3) (L e68 h22);
let h15:=f0 (L e2 h0) (R e53 h38);
let h34:=f1 (L e52 h15) (L e6 h1);
let h42:=f2 (L e13 h3) (L e89 h34);
let h14:=f0 (R e49 h37) (R e50 h42);
let h21:=f2 (L e30 h8) (R e65 h34);
let h27:=f0 (R e82 h34) (R e83 h38);
let h28:=f1 (L e80 h27) (R e85 h42);
let h30:=f2 (L e81 h27) (L e67 h22);
let h35:=f2 (L e48 h14) (L e84 h28);
let h24:=f1 (R e74 h40) (R e72 h30);
let h25:=f0 (R e75 h28) (R e76 h30);
B (L e77 h25) (L e73 h24) (L e64 h21)))))) (fun h23=>let h12:=f0 (R e43 h23) (L e39 h11);
s01 (R e59 h31) (fun h18=>let h10:=f2 (R e36 h18) (R e37 h23);
let h16:=f2 (R e54 h18) (R e56 h39);
let h36:=f2 (L e60 h18) (R e90 h39);
let h43:=f1 (L e29 h7) (L e38 h10);
s01 (L e40 h11) (fun h37=>s12 (L e42 h12) (fun h19=>let h4:=f2 (R e16 h37) (R e15 h19);
let h5:=f0 (R e19 h19) (R e18 h11);
let h9:=f1 (L e17 h5) (L e14 h4);
let h17:=f0 (L e33 h9) (L e35 h10);
let h20:=f2 (R e62 h37) (L e34 h9);
B (L e58 h17) (R e91 h43) (L e63 h20)) (fun h19=>let h4:=f1 (R e16 h37) (R e15 h19);
let h29:=f0 (L e70 h23) (L e61 h19);
s02 (L e14 h4) (fun h9=>let h5:=f1 (R e17 h9) (R e18 h11);
let h17:=f1 (L e33 h9) (L e35 h10);
s12 (R e7 h37) (fun h1=>let h3:=f2 (R e11 h29) (L e4 h1);
s02 (L e5 h1) (fun h22=>let h6:=f2 (R e22 h22) (R e23 h23);
let h8:=f1 (R e31 h29) (L e21 h6);
let h38:=f1 (L e68 h22) (L e12 h3);
let h40:=f1 (L e69 h22) (L e24 h6);
let h15:=f2 (R e51 h29) (R e53 h38);
let h34:=f0 (L e6 h1) (L e52 h15);
let h42:=f1 (L e89 h34) (L e13 h3);
let h0:=f0 (R e0 h1) (R e2 h15);
let h14:=f2 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f2 (R e82 h34) (R e83 h38);
let h28:=f0 (R e85 h42) (L e80 h27);
let h30:=f1 (L e67 h22) (L e81 h27);
let h33:=f0 (L e32 h8) (L e47 h14);
let h35:=f1 (L e84 h28) (L e48 h14);
let h25:=f2 (R e75 h28) (R e76 h30);
B (R e87 h33) (R e88 h35) (L e64 h21)) (fun h22=>let h6:=f0 (R e23 h23) (R e22 h22);
let h40:=f1 (L e24 h6) (L e69 h22);
s02 (L e6 h1) (fun h34=>let h21:=f2 (R e65 h34) (R e66 h40);
let h42:=f1 (L e89 h34) (L e13 h3);
let h8:=f1 (L e21 h6) (R e30 h21);
let h14:=f2 (R e49 h37) (R e50 h42);
let h33:=f0 (L e32 h8) (L e47 h14);
let h32:=f1 (R e87 h33) (L e64 h21);
let h35:=f0 (L e88 h32) (L e48 h14);
let h28:=f2 (R e84 h35) (R e85 h42);
let h25:=f0 (R e77 h32) (R e75 h28);
let h27:=f1 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e81 h27) (L e67 h22)) (fun h34=>let h15:=f1 (R e51 h29) (R e52 h34);
let h21:=f0 (R e66 h40) (R e65 h34);
let h38:=f0 (L e53 h15) (L e12 h3);
let h27:=f1 (R e83 h38) (R e82 h34);
let h30:=f0 (L e81 h27) (L e67 h22);
let h24:=f2 (R e72 h30) (R e74 h40);
let h32:=f1 (L e64 h21) (L e73 h24);
let h25:=f2 (R e76 h30) (R e77 h32);
let h28:=f0 (L e80 h27) (L e75 h25);
let h35:=f2 (L e84 h28) (L e88 h32);
let h42:=f1 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e50 h42) (R e48 h35)))) (fun h1=>let h3:=f1 (R e11 h29) (L e4 h1);
s02 (R e23 h23) (fun h6=>let h22:=f1 (L e22 h6) (L e5 h1);
let h40:=f2 (L e24 h6) (L e69 h22);
s01 (L e6 h1) (fun h34=>let h21:=f1 (R e65 h34) (R e66 h40);
let h42:=f2 (L e89 h34) (L e13 h3);
let h8:=f2 (L e21 h6) (R e30 h21);
let h14:=f1 (R e49 h37) (R e50 h42);
let h33:=f0 (L e47 h14) (L e32 h8);
let h32:=f2 (R e87 h33) (L e64 h21);
let h35:=f0 (L e48 h14) (L e88 h32);
let h28:=f1 (R e84 h35) (R e85 h42);
let h25:=f0 (R e75 h28) (R e77 h32);
let h27:=f2 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e67 h22) (L e81 h27)) (fun h34=>let h15:=f2 (R e51 h29) (R e52 h34);
let h21:=f0 (R e65 h34) (R e66 h40);
let h38:=f0 (L e12 h3) (L e53 h15);
let h27:=f2 (R e83 h38) (R e82 h34);
let h30:=f0 (L e67 h22) (L e81 h27);
let h24:=f1 (R e72 h30) (R e74 h40);
let h32:=f2 (L e64 h21) (L e73 h24);
let h25:=f1 (R e76 h30) (R e77 h32);
let h28:=f0 (L e75 h25) (L e80 h27);
let h35:=f1 (L e84 h28) (L e88 h32);
let h42:=f2 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e48 h35) (R e50 h42))) (fun h6=>let h8:=f1 (R e31 h29) (L e21 h6);
let h0:=f0 (R e1 h8) (R e0 h1);
let h40:=f1 (L e3 h0) (L e24 h6);
let h22:=f0 (R e69 h40) (L e5 h1);
let h38:=f2 (L e68 h22) (L e12 h3);
let h15:=f1 (L e2 h0) (R e53 h38);
let h34:=f0 (L e52 h15) (L e6 h1);
let h42:=f2 (L e89 h34) (L e13 h3);
let h14:=f1 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f1 (R e82 h34) (R e83 h38);
let h28:=f0 (L e80 h27) (R e85 h42);
let h30:=f2 (L e67 h22) (L e81 h27);
let h35:=f2 (L e84 h28) (L e48 h14);
let h24:=f0 (R e74 h40) (R e72 h30);
let h25:=f1 (R e75 h28) (R e76 h30);
B (L e73 h24) (L e77 h25) (L e64 h21)))) (fun h9=>let h20:=f1 (R e62 h37) (L e34 h9);
s12 (R e7 h37) (fun h1=>let h3:=f2 (R e11 h29) (L e4 h1);
s02 (L e5 h1) (fun h22=>let h6:=f2 (R e22 h22) (R e23 h23);
let h8:=f1 (R e31 h29) (L e21 h6);
let h38:=f1 (L e68 h22) (L e12 h3);
let h40:=f1 (L e69 h22) (L e24 h6);
let h15:=f2 (R e51 h29) (R e53 h38);
let h34:=f0 (L e6 h1) (L e52 h15);
let h42:=f1 (L e89 h34) (L e13 h3);
let h0:=f0 (R e0 h1) (R e2 h15);
let h14:=f2 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f2 (R e82 h34) (R e83 h38);
let h28:=f0 (R e85 h42) (L e80 h27);
let h30:=f1 (L e67 h22) (L e81 h27);
let h33:=f0 (L e32 h8) (L e47 h14);
let h35:=f1 (L e84 h28) (L e48 h14);
let h25:=f2 (R e75 h28) (R e76 h30);
B (R e87 h33) (R e88 h35) (L e64 h21)) (fun h22=>let h6:=f0 (R e23 h23) (R e22 h22);
let h40:=f1 (L e24 h6) (L e69 h22);
s02 (L e6 h1) (fun h34=>let h21:=f2 (R e65 h34) (R e66 h40);
let h42:=f1 (L e89 h34) (L e13 h3);
let h8:=f1 (L e21 h6) (R e30 h21);
let h14:=f2 (R e49 h37) (R e50 h42);
let h33:=f0 (L e32 h8) (L e47 h14);
let h32:=f1 (R e87 h33) (L e64 h21);
let h35:=f0 (L e88 h32) (L e48 h14);
let h28:=f2 (R e84 h35) (R e85 h42);
let h25:=f0 (R e77 h32) (R e75 h28);
let h27:=f1 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e81 h27) (L e67 h22)) (fun h34=>let h15:=f1 (R e51 h29) (R e52 h34);
let h21:=f0 (R e66 h40) (R e65 h34);
let h38:=f0 (L e53 h15) (L e12 h3);
let h27:=f1 (R e83 h38) (R e82 h34);
let h30:=f0 (L e81 h27) (L e67 h22);
let h24:=f2 (R e72 h30) (R e74 h40);
let h32:=f1 (L e64 h21) (L e73 h24);
let h25:=f2 (R e76 h30) (R e77 h32);
let h28:=f0 (L e80 h27) (L e75 h25);
let h35:=f2 (L e84 h28) (L e88 h32);
let h42:=f1 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e50 h42) (R e48 h35)))) (fun h1=>let h3:=f1 (R e11 h29) (L e4 h1);
s02 (R e23 h23) (fun h6=>let h22:=f1 (L e22 h6) (L e5 h1);
let h40:=f2 (L e24 h6) (L e69 h22);
s01 (L e6 h1) (fun h34=>let h21:=f1 (R e65 h34) (R e66 h40);
let h42:=f2 (L e89 h34) (L e13 h3);
let h8:=f2 (L e21 h6) (R e30 h21);
let h14:=f1 (R e49 h37) (R e50 h42);
let h33:=f0 (L e47 h14) (L e32 h8);
let h32:=f2 (R e87 h33) (L e64 h21);
let h35:=f0 (L e48 h14) (L e88 h32);
let h28:=f1 (R e84 h35) (R e85 h42);
let h25:=f0 (R e75 h28) (R e77 h32);
let h27:=f2 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e67 h22) (L e81 h27)) (fun h34=>let h15:=f2 (R e51 h29) (R e52 h34);
let h21:=f0 (R e65 h34) (R e66 h40);
let h38:=f0 (L e12 h3) (L e53 h15);
let h27:=f2 (R e83 h38) (R e82 h34);
let h30:=f0 (L e67 h22) (L e81 h27);
let h24:=f1 (R e72 h30) (R e74 h40);
let h32:=f2 (L e64 h21) (L e73 h24);
let h25:=f1 (R e76 h30) (R e77 h32);
let h28:=f0 (L e75 h25) (L e80 h27);
let h35:=f1 (L e84 h28) (L e88 h32);
let h42:=f2 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e48 h35) (R e50 h42))) (fun h6=>let h8:=f1 (R e31 h29) (L e21 h6);
let h0:=f0 (R e1 h8) (R e0 h1);
let h40:=f1 (L e3 h0) (L e24 h6);
let h22:=f0 (R e69 h40) (L e5 h1);
let h38:=f2 (L e68 h22) (L e12 h3);
let h15:=f1 (L e2 h0) (R e53 h38);
let h34:=f0 (L e52 h15) (L e6 h1);
let h42:=f2 (L e89 h34) (L e13 h3);
let h14:=f1 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f1 (R e82 h34) (R e83 h38);
let h28:=f0 (L e80 h27) (R e85 h42);
let h30:=f2 (L e67 h22) (L e81 h27);
let h35:=f2 (L e84 h28) (L e48 h14);
let h24:=f0 (R e74 h40) (R e72 h30);
let h25:=f1 (R e75 h28) (R e76 h30);
B (L e73 h24) (L e77 h25) (L e64 h21)))))) (fun h37=>let h26:=f2 (L e27 h7) (R e78 h37);
let h41:=f0 (R e91 h43) (L e79 h26);
let h17:=f1 (R e58 h41) (L e35 h10);
let h20:=f2 (R e63 h41) (R e62 h37);
let h9:=f0 (R e33 h17) (R e34 h20);
let h4:=f2 (R e14 h9) (R e16 h37);
let h5:=f1 (R e17 h9) (R e18 h11);
B (L e42 h12) (L e19 h5) (L e15 h4))) (fun h18=>s02 (L e70 h23) (fun h29=>s01 (L e40 h11) (fun h37=>let h16:=f2 (R e55 h37) (R e54 h18);
s01 (R e18 h11) (fun h5=>let h36:=f2 (L e20 h5) (L e60 h18);
s12 (L e17 h5) (fun h9=>let h4:=f2 (R e16 h37) (R e14 h9);
let h17:=f0 (L e33 h9) (R e57 h36);
let h19:=f1 (L e19 h5) (L e15 h4);
let h20:=f2 (R e62 h37) (L e34 h9);
let h41:=f1 (L e58 h17) (L e63 h20);
let h43:=f2 (L e29 h7) (L e91 h41);
B (R e35 h17) (R e36 h18) (R e38 h43)) (fun h9=>let h4:=f1 (R e16 h37) (R e14 h9);
let h19:=f2 (L e19 h5) (L e15 h4);
let h20:=f1 (R e62 h37) (L e34 h9);
s01 (L e33 h9) (fun h17=>let h10:=f2 (R e35 h17) (R e36 h18);
let h41:=f2 (L e58 h17) (L e63 h20);
let h43:=f1 (L e29 h7) (L e38 h10);
let h26:=f1 (L e27 h7) (R e79 h41);
s12 (R e7 h37) (fun h1=>let h3:=f2 (R e11 h29) (L e4 h1);
s02 (L e5 h1) (fun h22=>let h6:=f2 (R e22 h22) (R e23 h23);
let h8:=f1 (R e31 h29) (L e21 h6);
let h38:=f1 (L e68 h22) (L e12 h3);
let h40:=f1 (L e69 h22) (L e24 h6);
let h15:=f2 (R e51 h29) (R e53 h38);
let h34:=f0 (L e6 h1) (L e52 h15);
let h42:=f1 (L e89 h34) (L e13 h3);
let h0:=f0 (R e0 h1) (R e2 h15);
let h14:=f2 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f2 (R e82 h34) (R e83 h38);
let h28:=f0 (R e85 h42) (L e80 h27);
let h30:=f1 (L e67 h22) (L e81 h27);
let h33:=f0 (L e32 h8) (L e47 h14);
let h35:=f1 (L e84 h28) (L e48 h14);
let h25:=f2 (R e75 h28) (R e76 h30);
B (R e87 h33) (R e88 h35) (L e64 h21)) (fun h22=>let h6:=f0 (R e23 h23) (R e22 h22);
let h40:=f1 (L e24 h6) (L e69 h22);
s02 (L e6 h1) (fun h34=>let h21:=f2 (R e65 h34) (R e66 h40);
let h42:=f1 (L e89 h34) (L e13 h3);
let h8:=f1 (L e21 h6) (R e30 h21);
let h14:=f2 (R e49 h37) (R e50 h42);
let h33:=f0 (L e32 h8) (L e47 h14);
let h32:=f1 (R e87 h33) (L e64 h21);
let h35:=f0 (L e88 h32) (L e48 h14);
let h28:=f2 (R e84 h35) (R e85 h42);
let h25:=f0 (R e77 h32) (R e75 h28);
let h27:=f1 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e81 h27) (L e67 h22)) (fun h34=>let h15:=f1 (R e51 h29) (R e52 h34);
let h21:=f0 (R e66 h40) (R e65 h34);
let h38:=f0 (L e53 h15) (L e12 h3);
let h27:=f1 (R e83 h38) (R e82 h34);
let h30:=f0 (L e81 h27) (L e67 h22);
let h24:=f2 (R e72 h30) (R e74 h40);
let h32:=f1 (L e64 h21) (L e73 h24);
let h25:=f2 (R e76 h30) (R e77 h32);
let h28:=f0 (L e80 h27) (L e75 h25);
let h35:=f2 (L e84 h28) (L e88 h32);
let h42:=f1 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e50 h42) (R e48 h35)))) (fun h1=>let h3:=f1 (R e11 h29) (L e4 h1);
s02 (R e23 h23) (fun h6=>let h22:=f1 (L e22 h6) (L e5 h1);
let h40:=f2 (L e24 h6) (L e69 h22);
s01 (L e6 h1) (fun h34=>let h21:=f1 (R e65 h34) (R e66 h40);
let h42:=f2 (L e89 h34) (L e13 h3);
let h8:=f2 (L e21 h6) (R e30 h21);
let h14:=f1 (R e49 h37) (R e50 h42);
let h33:=f0 (L e47 h14) (L e32 h8);
let h32:=f2 (R e87 h33) (L e64 h21);
let h35:=f0 (L e48 h14) (L e88 h32);
let h28:=f1 (R e84 h35) (R e85 h42);
let h25:=f0 (R e75 h28) (R e77 h32);
let h27:=f2 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e67 h22) (L e81 h27)) (fun h34=>let h15:=f2 (R e51 h29) (R e52 h34);
let h21:=f0 (R e65 h34) (R e66 h40);
let h38:=f0 (L e12 h3) (L e53 h15);
let h27:=f2 (R e83 h38) (R e82 h34);
let h30:=f0 (L e67 h22) (L e81 h27);
let h24:=f1 (R e72 h30) (R e74 h40);
let h32:=f2 (L e64 h21) (L e73 h24);
let h25:=f1 (R e76 h30) (R e77 h32);
let h28:=f0 (L e75 h25) (L e80 h27);
let h35:=f1 (L e84 h28) (L e88 h32);
let h42:=f2 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e48 h35) (R e50 h42))) (fun h6=>let h8:=f1 (R e31 h29) (L e21 h6);
let h0:=f0 (R e1 h8) (R e0 h1);
let h40:=f1 (L e3 h0) (L e24 h6);
let h22:=f0 (R e69 h40) (L e5 h1);
let h38:=f2 (L e68 h22) (L e12 h3);
let h15:=f1 (L e2 h0) (R e53 h38);
let h34:=f0 (L e52 h15) (L e6 h1);
let h42:=f2 (L e89 h34) (L e13 h3);
let h14:=f1 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f1 (R e82 h34) (R e83 h38);
let h28:=f0 (L e80 h27) (R e85 h42);
let h30:=f2 (L e67 h22) (L e81 h27);
let h35:=f2 (L e84 h28) (L e48 h14);
let h24:=f0 (R e74 h40) (R e72 h30);
let h25:=f1 (R e75 h28) (R e76 h30);
B (L e73 h24) (L e77 h25) (L e64 h21)))) (fun h17=>s12 (R e7 h37) (fun h1=>let h3:=f2 (R e11 h29) (L e4 h1);
s02 (L e5 h1) (fun h22=>let h6:=f2 (R e22 h22) (R e23 h23);
let h8:=f1 (R e31 h29) (L e21 h6);
let h38:=f1 (L e68 h22) (L e12 h3);
let h40:=f1 (L e69 h22) (L e24 h6);
let h15:=f2 (R e51 h29) (R e53 h38);
let h34:=f0 (L e6 h1) (L e52 h15);
let h42:=f1 (L e89 h34) (L e13 h3);
let h0:=f0 (R e0 h1) (R e2 h15);
let h14:=f2 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f2 (R e82 h34) (R e83 h38);
let h28:=f0 (R e85 h42) (L e80 h27);
let h30:=f1 (L e67 h22) (L e81 h27);
let h33:=f0 (L e32 h8) (L e47 h14);
let h35:=f1 (L e84 h28) (L e48 h14);
let h25:=f2 (R e75 h28) (R e76 h30);
B (R e87 h33) (R e88 h35) (L e64 h21)) (fun h22=>let h6:=f0 (R e23 h23) (R e22 h22);
let h40:=f1 (L e24 h6) (L e69 h22);
s02 (L e6 h1) (fun h34=>let h21:=f2 (R e65 h34) (R e66 h40);
let h42:=f1 (L e89 h34) (L e13 h3);
let h8:=f1 (L e21 h6) (R e30 h21);
let h14:=f2 (R e49 h37) (R e50 h42);
let h33:=f0 (L e32 h8) (L e47 h14);
let h32:=f1 (R e87 h33) (L e64 h21);
let h35:=f0 (L e88 h32) (L e48 h14);
let h28:=f2 (R e84 h35) (R e85 h42);
let h25:=f0 (R e77 h32) (R e75 h28);
let h27:=f1 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e81 h27) (L e67 h22)) (fun h34=>let h15:=f1 (R e51 h29) (R e52 h34);
let h21:=f0 (R e66 h40) (R e65 h34);
let h38:=f0 (L e53 h15) (L e12 h3);
let h27:=f1 (R e83 h38) (R e82 h34);
let h30:=f0 (L e81 h27) (L e67 h22);
let h24:=f2 (R e72 h30) (R e74 h40);
let h32:=f1 (L e64 h21) (L e73 h24);
let h25:=f2 (R e76 h30) (R e77 h32);
let h28:=f0 (L e80 h27) (L e75 h25);
let h35:=f2 (L e84 h28) (L e88 h32);
let h42:=f1 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e50 h42) (R e48 h35)))) (fun h1=>let h3:=f1 (R e11 h29) (L e4 h1);
s02 (R e23 h23) (fun h6=>let h22:=f1 (L e22 h6) (L e5 h1);
let h40:=f2 (L e24 h6) (L e69 h22);
s01 (L e6 h1) (fun h34=>let h21:=f1 (R e65 h34) (R e66 h40);
let h42:=f2 (L e89 h34) (L e13 h3);
let h8:=f2 (L e21 h6) (R e30 h21);
let h14:=f1 (R e49 h37) (R e50 h42);
let h33:=f0 (L e47 h14) (L e32 h8);
let h32:=f2 (R e87 h33) (L e64 h21);
let h35:=f0 (L e48 h14) (L e88 h32);
let h28:=f1 (R e84 h35) (R e85 h42);
let h25:=f0 (R e75 h28) (R e77 h32);
let h27:=f2 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e67 h22) (L e81 h27)) (fun h34=>let h15:=f2 (R e51 h29) (R e52 h34);
let h21:=f0 (R e65 h34) (R e66 h40);
let h38:=f0 (L e12 h3) (L e53 h15);
let h27:=f2 (R e83 h38) (R e82 h34);
let h30:=f0 (L e67 h22) (L e81 h27);
let h24:=f1 (R e72 h30) (R e74 h40);
let h32:=f2 (L e64 h21) (L e73 h24);
let h25:=f1 (R e76 h30) (R e77 h32);
let h28:=f0 (L e75 h25) (L e80 h27);
let h35:=f1 (L e84 h28) (L e88 h32);
let h42:=f2 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e48 h35) (R e50 h42))) (fun h6=>let h8:=f1 (R e31 h29) (L e21 h6);
let h0:=f0 (R e1 h8) (R e0 h1);
let h40:=f1 (L e3 h0) (L e24 h6);
let h22:=f0 (R e69 h40) (L e5 h1);
let h38:=f2 (L e68 h22) (L e12 h3);
let h15:=f1 (L e2 h0) (R e53 h38);
let h34:=f0 (L e52 h15) (L e6 h1);
let h42:=f2 (L e89 h34) (L e13 h3);
let h14:=f1 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f1 (R e82 h34) (R e83 h38);
let h28:=f0 (L e80 h27) (R e85 h42);
let h30:=f2 (L e67 h22) (L e81 h27);
let h35:=f2 (L e84 h28) (L e48 h14);
let h24:=f0 (R e74 h40) (R e72 h30);
let h25:=f1 (R e75 h28) (R e76 h30);
B (L e73 h24) (L e77 h25) (L e64 h21)))))) (fun h5=>let h19:=f2 (L e42 h12) (L e19 h5);
let h4:=f1 (R e16 h37) (R e15 h19);
s12 (R e7 h37) (fun h1=>let h3:=f2 (R e11 h29) (L e4 h1);
s02 (L e5 h1) (fun h22=>let h6:=f2 (R e22 h22) (R e23 h23);
let h8:=f1 (R e31 h29) (L e21 h6);
let h38:=f1 (L e68 h22) (L e12 h3);
let h40:=f1 (L e69 h22) (L e24 h6);
let h15:=f2 (R e51 h29) (R e53 h38);
let h34:=f0 (L e6 h1) (L e52 h15);
let h42:=f1 (L e89 h34) (L e13 h3);
let h0:=f0 (R e0 h1) (R e2 h15);
let h14:=f2 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f2 (R e82 h34) (R e83 h38);
let h28:=f0 (R e85 h42) (L e80 h27);
let h30:=f1 (L e67 h22) (L e81 h27);
let h33:=f0 (L e32 h8) (L e47 h14);
let h35:=f1 (L e84 h28) (L e48 h14);
let h25:=f2 (R e75 h28) (R e76 h30);
B (R e87 h33) (R e88 h35) (L e64 h21)) (fun h22=>let h6:=f0 (R e23 h23) (R e22 h22);
let h40:=f1 (L e24 h6) (L e69 h22);
s02 (L e6 h1) (fun h34=>let h21:=f2 (R e65 h34) (R e66 h40);
let h42:=f1 (L e89 h34) (L e13 h3);
let h8:=f1 (L e21 h6) (R e30 h21);
let h14:=f2 (R e49 h37) (R e50 h42);
let h33:=f0 (L e32 h8) (L e47 h14);
let h32:=f1 (R e87 h33) (L e64 h21);
let h35:=f0 (L e88 h32) (L e48 h14);
let h28:=f2 (R e84 h35) (R e85 h42);
let h25:=f0 (R e77 h32) (R e75 h28);
let h27:=f1 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e81 h27) (L e67 h22)) (fun h34=>let h15:=f1 (R e51 h29) (R e52 h34);
let h21:=f0 (R e66 h40) (R e65 h34);
let h38:=f0 (L e53 h15) (L e12 h3);
let h27:=f1 (R e83 h38) (R e82 h34);
let h30:=f0 (L e81 h27) (L e67 h22);
let h24:=f2 (R e72 h30) (R e74 h40);
let h32:=f1 (L e64 h21) (L e73 h24);
let h25:=f2 (R e76 h30) (R e77 h32);
let h28:=f0 (L e80 h27) (L e75 h25);
let h35:=f2 (L e84 h28) (L e88 h32);
let h42:=f1 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e50 h42) (R e48 h35)))) (fun h1=>let h3:=f1 (R e11 h29) (L e4 h1);
s02 (R e23 h23) (fun h6=>let h22:=f1 (L e22 h6) (L e5 h1);
let h40:=f2 (L e24 h6) (L e69 h22);
s01 (L e6 h1) (fun h34=>let h21:=f1 (R e65 h34) (R e66 h40);
let h42:=f2 (L e89 h34) (L e13 h3);
let h8:=f2 (L e21 h6) (R e30 h21);
let h14:=f1 (R e49 h37) (R e50 h42);
let h33:=f0 (L e47 h14) (L e32 h8);
let h32:=f2 (R e87 h33) (L e64 h21);
let h35:=f0 (L e48 h14) (L e88 h32);
let h28:=f1 (R e84 h35) (R e85 h42);
let h25:=f0 (R e75 h28) (R e77 h32);
let h27:=f2 (R e82 h34) (R e80 h28);
B (L e76 h25) (L e67 h22) (L e81 h27)) (fun h34=>let h15:=f2 (R e51 h29) (R e52 h34);
let h21:=f0 (R e65 h34) (R e66 h40);
let h38:=f0 (L e12 h3) (L e53 h15);
let h27:=f2 (R e83 h38) (R e82 h34);
let h30:=f0 (L e67 h22) (L e81 h27);
let h24:=f1 (R e72 h30) (R e74 h40);
let h32:=f2 (L e64 h21) (L e73 h24);
let h25:=f1 (R e76 h30) (R e77 h32);
let h28:=f0 (L e75 h25) (L e80 h27);
let h35:=f1 (L e84 h28) (L e88 h32);
let h42:=f2 (L e85 h28) (L e13 h3);
B (R e49 h37) (R e48 h35) (R e50 h42))) (fun h6=>let h8:=f1 (R e31 h29) (L e21 h6);
let h0:=f0 (R e1 h8) (R e0 h1);
let h40:=f1 (L e3 h0) (L e24 h6);
let h22:=f0 (R e69 h40) (L e5 h1);
let h38:=f2 (L e68 h22) (L e12 h3);
let h15:=f1 (L e2 h0) (R e53 h38);
let h34:=f0 (L e52 h15) (L e6 h1);
let h42:=f2 (L e89 h34) (L e13 h3);
let h14:=f1 (R e49 h37) (R e50 h42);
let h21:=f2 (R e65 h34) (L e30 h8);
let h27:=f1 (R e82 h34) (R e83 h38);
let h28:=f0 (L e80 h27) (R e85 h42);
let h30:=f2 (L e67 h22) (L e81 h27);
let h35:=f2 (L e84 h28) (L e48 h14);
let h24:=f0 (R e74 h40) (R e72 h30);
let h25:=f1 (R e75 h28) (R e76 h30);
B (L e73 h24) (L e77 h25) (L e64 h21))))) (fun h37=>let h26:=f2 (L e27 h7) (R e78 h37);
s01 (R e18 h11) (fun h5=>let h36:=f2 (L e20 h5) (L e60 h18);
s12 (L e17 h5) (fun h9=>let h17:=f0 (L e33 h9) (R e57 h36);
let h41:=f1 (L e58 h17) (L e79 h26);
let h43:=f2 (L e29 h7) (L e91 h41);
B (R e35 h17) (R e36 h18) (R e38 h43)) (fun h9=>let h4:=f0 (R e16 h37) (R e14 h9);
let h20:=f0 (R e62 h37) (L e34 h9);
let h41:=f1 (L e63 h20) (L e79 h26);
let h43:=f2 (L e29 h7) (L e91 h41);
let h10:=f0 (R e36 h18) (R e38 h43);
B (L e35 h10) (R e58 h41) (L e33 h9))) (fun h5=>let h19:=f2 (L e42 h12) (L e19 h5);
let h4:=f0 (R e16 h37) (R e15 h19);
let h9:=f2 (L e14 h4) (L e17 h5);
let h20:=f0 (R e62 h37) (L e34 h9);
let h41:=f1 (L e63 h20) (L e79 h26);
let h43:=f2 (L e29 h7) (L e91 h41);
let h10:=f0 (R e36 h18) (R e38 h43);
B (L e35 h10) (R e58 h41) (L e33 h9)))) (fun h29=>let h19:=f1 (L e42 h12) (R e61 h29);
let h5:=f0 (R e19 h19) (R e18 h11);
let h36:=f2 (L e20 h5) (L e60 h18);
s12 (L e17 h5) (fun h9=>let h17:=f0 (L e33 h9) (R e57 h36);
let h10:=f2 (R e35 h17) (R e36 h18);
let h43:=f1 (L e29 h7) (L e38 h10);
let h41:=f2 (L e58 h17) (R e91 h43);
let h20:=f0 (L e34 h9) (R e63 h41);
let h26:=f1 (L e27 h7) (R e79 h41);
B (L e62 h20) (L e78 h26) (L e40 h11)) (fun h9=>let h4:=f0 (R e15 h19) (R e14 h9);
let h37:=f1 (L e16 h4) (L e40 h11);
let h20:=f0 (R e62 h37) (L e34 h9);
let h26:=f2 (L e27 h7) (R e78 h37);
let h41:=f1 (L e63 h20) (L e79 h26);
let h43:=f2 (L e29 h7) (L e91 h41);
let h10:=f0 (R e36 h18) (R e38 h43);
B (L e35 h10) (R e58 h41) (L e33 h9))))))
  )
