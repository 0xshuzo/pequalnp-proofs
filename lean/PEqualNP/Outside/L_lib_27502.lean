theorem PEqualNP.Outside.L_lib_27502 : (∀ (E : List (Nat × Nat)),
  E = [(0, 5), (0, 11), (0, 17), (0, 26), (0, 39), (1, 9), (1, 24), (1, 27), (1, 32), (2, 10), (2, 19), (2, 27), (2, 35), (3, 6), (3, 28), (3, 32), (3, 40), (4, 15), (4, 20), (4, 25), (4, 29), (5, 14), (5, 18), (5, 31), (6, 8), (6, 13), (6, 22), (6, 29), (6, 38), (7, 16), (7, 17), (7, 33), (8, 10), (8, 12), (8, 19), (9, 14), (9, 18), (9, 23), (9, 36), (10, 13), (10, 31), (11, 12), (11, 13), (11, 25), (11, 31), (12, 17), (12, 28), (13, 28), (14, 20), (14, 39), (15, 26), (15, 34), (15, 37), (16, 26), (16, 30), (16, 37), (16, 38), (17, 32), (17, 36), (18, 35), (19, 28), (19, 40), (20, 21), (20, 22), (20, 33), (20, 36), (21, 27), (21, 30), (21, 34), (21, 37), (22, 25), (22, 34), (23, 24), (23, 39), (24, 32), (24, 40), (25, 26), (25, 38), (27, 36), (27, 40), (29, 33), (29, 34), (30, 33), (31, 33), (31, 35), (32, 39), (35, 36), (36, 40)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 36) (col 40) (col v)
  have e0 : c 0 ≠ c 5 := perm_ne he87 he0
  have e1 : c 0 ≠ c 11 := perm_ne he87 he1
  have e2 : c 0 ≠ c 17 := perm_ne he87 he2
  have e3 : c 0 ≠ c 26 := perm_ne he87 he3
  have e4 : c 0 ≠ c 39 := perm_ne he87 he4
  have e5 : c 1 ≠ c 9 := perm_ne he87 he5
  have e6 : c 1 ≠ c 24 := perm_ne he87 he6
  have e7 : c 1 ≠ c 27 := perm_ne he87 he7
  have e8 : c 1 ≠ c 32 := perm_ne he87 he8
  have e9 : c 2 ≠ c 10 := perm_ne he87 he9
  have e10 : c 2 ≠ c 19 := perm_ne he87 he10
  have e11 : c 2 ≠ c 27 := perm_ne he87 he11
  have e12 : c 2 ≠ c 35 := perm_ne he87 he12
  have e13 : c 3 ≠ c 6 := perm_ne he87 he13
  have e14 : c 3 ≠ c 28 := perm_ne he87 he14
  have e15 : c 3 ≠ c 32 := perm_ne he87 he15
  have e16 : c 3 ≠ c 40 := perm_ne he87 he16
  have e17 : c 4 ≠ c 15 := perm_ne he87 he17
  have e18 : c 4 ≠ c 20 := perm_ne he87 he18
  have e19 : c 4 ≠ c 25 := perm_ne he87 he19
  have e20 : c 4 ≠ c 29 := perm_ne he87 he20
  have e21 : c 5 ≠ c 14 := perm_ne he87 he21
  have e22 : c 5 ≠ c 18 := perm_ne he87 he22
  have e23 : c 5 ≠ c 31 := perm_ne he87 he23
  have e24 : c 6 ≠ c 8 := perm_ne he87 he24
  have e25 : c 6 ≠ c 13 := perm_ne he87 he25
  have e26 : c 6 ≠ c 22 := perm_ne he87 he26
  have e27 : c 6 ≠ c 29 := perm_ne he87 he27
  have e28 : c 6 ≠ c 38 := perm_ne he87 he28
  have e29 : c 7 ≠ c 16 := perm_ne he87 he29
  have e30 : c 7 ≠ c 17 := perm_ne he87 he30
  have e31 : c 7 ≠ c 33 := perm_ne he87 he31
  have e32 : c 8 ≠ c 10 := perm_ne he87 he32
  have e33 : c 8 ≠ c 12 := perm_ne he87 he33
  have e34 : c 8 ≠ c 19 := perm_ne he87 he34
  have e35 : c 9 ≠ c 14 := perm_ne he87 he35
  have e36 : c 9 ≠ c 18 := perm_ne he87 he36
  have e37 : c 9 ≠ c 23 := perm_ne he87 he37
  have e38 : c 9 ≠ c 36 := perm_ne he87 he38
  have e39 : c 10 ≠ c 13 := perm_ne he87 he39
  have e40 : c 10 ≠ c 31 := perm_ne he87 he40
  have e41 : c 11 ≠ c 12 := perm_ne he87 he41
  have e42 : c 11 ≠ c 13 := perm_ne he87 he42
  have e43 : c 11 ≠ c 25 := perm_ne he87 he43
  have e44 : c 11 ≠ c 31 := perm_ne he87 he44
  have e45 : c 12 ≠ c 17 := perm_ne he87 he45
  have e46 : c 12 ≠ c 28 := perm_ne he87 he46
  have e47 : c 13 ≠ c 28 := perm_ne he87 he47
  have e48 : c 14 ≠ c 20 := perm_ne he87 he48
  have e49 : c 14 ≠ c 39 := perm_ne he87 he49
  have e50 : c 15 ≠ c 26 := perm_ne he87 he50
  have e51 : c 15 ≠ c 34 := perm_ne he87 he51
  have e52 : c 15 ≠ c 37 := perm_ne he87 he52
  have e53 : c 16 ≠ c 26 := perm_ne he87 he53
  have e54 : c 16 ≠ c 30 := perm_ne he87 he54
  have e55 : c 16 ≠ c 37 := perm_ne he87 he55
  have e56 : c 16 ≠ c 38 := perm_ne he87 he56
  have e57 : c 17 ≠ c 32 := perm_ne he87 he57
  have e58 : c 17 ≠ c 36 := perm_ne he87 he58
  have e59 : c 18 ≠ c 35 := perm_ne he87 he59
  have e60 : c 19 ≠ c 28 := perm_ne he87 he60
  have e61 : c 19 ≠ c 40 := perm_ne he87 he61
  have e62 : c 20 ≠ c 21 := perm_ne he87 he62
  have e63 : c 20 ≠ c 22 := perm_ne he87 he63
  have e64 : c 20 ≠ c 33 := perm_ne he87 he64
  have e65 : c 20 ≠ c 36 := perm_ne he87 he65
  have e66 : c 21 ≠ c 27 := perm_ne he87 he66
  have e67 : c 21 ≠ c 30 := perm_ne he87 he67
  have e68 : c 21 ≠ c 34 := perm_ne he87 he68
  have e69 : c 21 ≠ c 37 := perm_ne he87 he69
  have e70 : c 22 ≠ c 25 := perm_ne he87 he70
  have e71 : c 22 ≠ c 34 := perm_ne he87 he71
  have e72 : c 23 ≠ c 24 := perm_ne he87 he72
  have e73 : c 23 ≠ c 39 := perm_ne he87 he73
  have e74 : c 24 ≠ c 32 := perm_ne he87 he74
  have e75 : c 24 ≠ c 40 := perm_ne he87 he75
  have e76 : c 25 ≠ c 26 := perm_ne he87 he76
  have e77 : c 25 ≠ c 38 := perm_ne he87 he77
  have e78 : c 27 ≠ c 36 := perm_ne he87 he78
  have e79 : c 27 ≠ c 40 := perm_ne he87 he79
  have e80 : c 29 ≠ c 33 := perm_ne he87 he80
  have e81 : c 29 ≠ c 34 := perm_ne he87 he81
  have e82 : c 30 ≠ c 33 := perm_ne he87 he82
  have e83 : c 31 ≠ c 33 := perm_ne he87 he83
  have e84 : c 31 ≠ c 35 := perm_ne he87 he84
  have e85 : c 32 ≠ c 39 := perm_ne he87 he85
  have e86 : c 35 ≠ c 36 := perm_ne he87 he86
  have h36 : c 36 = 0 := perm_a _ _
  have h40 : c 40 = 1 := perm_b he87
  exact (
let h27:=f2 (R e78 h36) (R e79 h40);
s12 (R e38 h36) (fun h9=>let h1:=f0 (R e5 h9) (R e7 h27);
let h24:=f2 (L e6 h1) (R e75 h40);
let h32:=f1 (L e8 h1) (L e74 h24);
let h17:=f2 (R e58 h36) (R e57 h32);
let h23:=f0 (L e37 h9) (R e72 h24);
let h39:=f2 (L e73 h23) (L e85 h32);
let h14:=f0 (L e35 h9) (R e49 h39);
s01 (R e11 h27) (fun h2=>let h19:=f2 (L e10 h2) (R e61 h40);
s01 (R e34 h19) (fun h8=>let h12:=f1 (L e33 h8) (R e45 h17);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
let h13:=f2 (R e47 h28) (L e25 h6);
let h10:=f1 (L e9 h2) (R e39 h13);
let h11:=f0 (R e41 h12) (R e42 h13);
let h31:=f2 (L e44 h11) (L e40 h10);
let h35:=f1 (L e12 h2) (L e84 h31);
let h0:=f1 (R e1 h11) (R e2 h17);
B (R e21 h14) (L e0 h0) (R e23 h31)) (fun h8=>let h10:=f2 (L e9 h2) (L e32 h8);
let h12:=f0 (L e33 h8) (R e45 h17);
let h28:=f1 (L e46 h12) (L e60 h19);
let h13:=f0 (R e47 h28) (L e39 h10);
let h6:=f2 (R e25 h13) (R e24 h8);
let h3:=f0 (R e14 h28) (R e13 h6);
s01 (L e40 h10) (fun h31=>s01 (R e66 h27) (fun h21=>s12 (L e48 h14) (fun h20=>let h22:=f0 (L e63 h20) (L e26 h6);
let h33:=f2 (L e83 h31) (L e64 h20);
let h30:=f1 (L e67 h21) (R e82 h33);
s12 (R e41 h12) (fun h11=>let h0:=f0 (R e1 h11) (R e2 h17);
let h25:=f2 (L e70 h22) (L e43 h11);
let h26:=f1 (L e3 h0) (L e76 h25);
let h4:=f0 (R e18 h20) (R e19 h25);
let h15:=f2 (L e17 h4) (R e50 h26);
let h29:=f1 (L e20 h4) (L e27 h6);
B (L e68 h21) (L e81 h29) (L e51 h15)) (fun h11=>let h25:=f1 (L e70 h22) (L e43 h11);
let h38:=f0 (L e77 h25) (L e28 h6);
let h16:=f2 (R e56 h38) (R e54 h30);
let h26:=f0 (L e76 h25) (L e53 h16);
let h37:=f1 (L e69 h21) (L e55 h16);
let h0:=f1 (R e3 h26) (R e1 h11);
let h5:=f2 (R e21 h14) (L e0 h0);
let h15:=f2 (R e50 h26) (R e52 h37);
let h18:=f0 (L e36 h9) (L e22 h5);
let h34:=f1 (L e68 h21) (L e51 h15);
let h4:=f0 (R e18 h20) (R e17 h15);
B (L e20 h4) (R e81 h34) (L e27 h6))) (fun h20=>let h33:=f1 (L e83 h31) (L e64 h20);
let h7:=f0 (R e31 h33) (R e30 h17);
let h29:=f0 (R e80 h33) (L e27 h6);
let h30:=f2 (L e67 h21) (R e82 h33);
let h4:=f1 (R e20 h29) (R e18 h20);
let h16:=f1 (L e29 h7) (R e54 h30);
let h37:=f2 (L e69 h21) (L e55 h16);
let h38:=f0 (L e56 h16) (L e28 h6);
let h15:=f0 (L e17 h4) (R e52 h37);
let h25:=f2 (R e77 h38) (L e19 h4);
B (L e50 h15) (L e53 h16) (L e76 h25))) (fun h21=>let h20:=f2 (L e48 h14) (R e62 h21);
let h33:=f1 (L e83 h31) (L e64 h20);
let h7:=f0 (R e31 h33) (R e30 h17);
let h29:=f0 (R e80 h33) (L e27 h6);
let h34:=f2 (L e81 h29) (L e68 h21);
let h4:=f1 (R e20 h29) (R e18 h20);
let h15:=f0 (L e17 h4) (R e51 h34);
let h37:=f2 (L e52 h15) (L e69 h21);
let h16:=f1 (L e29 h7) (R e55 h37);
let h26:=f2 (L e50 h15) (L e53 h16);
let h38:=f0 (L e56 h16) (L e28 h6);
B (R e77 h38) (L e19 h4) (R e76 h26))) (fun h31=>let h5:=f2 (R e21 h14) (R e23 h31);
let h11:=f2 (R e41 h12) (R e44 h31);
let h18:=f0 (L e36 h9) (L e22 h5);
let h35:=f2 (L e12 h2) (L e84 h31);
s12 (L e48 h14) (fun h20=>let h21:=f0 (L e62 h20) (R e66 h27);
let h22:=f0 (L e63 h20) (L e26 h6);
let h25:=f1 (L e70 h22) (L e43 h11);
let h38:=f0 (L e77 h25) (L e28 h6);
s12 (R e56 h38) (fun h16=>let h7:=f0 (R e29 h16) (R e30 h17);
let h30:=f2 (L e67 h21) (L e54 h16);
B (L e31 h7) (L e64 h20) (L e82 h30)) (fun h16=>let h26:=f0 (L e76 h25) (L e53 h16);
let h30:=f1 (L e67 h21) (L e54 h16);
let h37:=f1 (L e69 h21) (L e55 h16);
let h0:=f1 (R e3 h26) (R e0 h5);
let h15:=f2 (R e50 h26) (R e52 h37);
let h34:=f1 (L e68 h21) (L e51 h15);
let h4:=f0 (R e18 h20) (R e17 h15);
B (L e20 h4) (R e81 h34) (L e27 h6))) (fun h20=>let h33:=f0 (L e83 h31) (L e64 h20);
let h7:=f1 (R e31 h33) (R e30 h17);
let h29:=f1 (R e80 h33) (L e27 h6);
let h4:=f0 (R e20 h29) (R e18 h20);
let h25:=f1 (L e19 h4) (L e43 h11);
let h38:=f0 (L e77 h25) (L e28 h6);
let h16:=f2 (R e56 h38) (L e29 h7);
let h22:=f0 (R e70 h25) (L e26 h6);
let h26:=f0 (L e76 h25) (L e53 h16);
let h30:=f1 (R e82 h33) (L e54 h16);
let h34:=f2 (L e71 h22) (L e81 h29);
let h0:=f1 (R e3 h26) (R e0 h5);
let h15:=f1 (L e17 h4) (R e51 h34);
let h21:=f0 (R e67 h30) (L e62 h20);
B (L e69 h21) (L e52 h15) (L e55 h16))))) (fun h2=>let h35:=f2 (R e86 h36) (L e12 h2);
let h18:=f0 (L e36 h9) (R e59 h35);
s12 (R e21 h14) (fun h5=>let h0:=f0 (R e0 h5) (R e2 h17);
let h31:=f0 (L e23 h5) (R e84 h35);
let h10:=f2 (R e40 h31) (L e9 h2);
s01 (R e32 h10) (fun h8=>let h12:=f1 (L e33 h8) (R e45 h17);
let h19:=f2 (L e34 h8) (L e10 h2);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
let h11:=f2 (L e1 h0) (R e41 h12);
B (R e47 h28) (L e25 h6) (L e39 h10)) (fun h8=>let h12:=f0 (L e33 h8) (R e45 h17);
s02 (R e24 h8) (fun h6=>let h3:=f2 (R e13 h6) (R e15 h32);
let h13:=f1 (L e25 h6) (L e39 h10);
B (L e46 h12) (L e47 h13) (L e14 h3)) (fun h6=>let h3:=f0 (R e15 h32) (R e13 h6);
s01 (R e66 h27) (fun h21=>s12 (L e48 h14) (fun h20=>let h22:=f0 (L e63 h20) (L e26 h6);
let h33:=f2 (L e83 h31) (L e64 h20);
let h30:=f1 (L e67 h21) (R e82 h33);
s12 (L e1 h0) (fun h11=>let h13:=f0 (L e42 h11) (L e25 h6);
let h25:=f2 (L e70 h22) (L e43 h11);
let h26:=f1 (L e3 h0) (L e76 h25);
let h4:=f0 (R e18 h20) (R e19 h25);
let h15:=f2 (L e17 h4) (R e50 h26);
let h29:=f1 (L e20 h4) (L e27 h6);
B (L e68 h21) (L e81 h29) (L e51 h15)) (fun h11=>let h25:=f1 (L e70 h22) (L e43 h11);
let h26:=f2 (L e3 h0) (L e76 h25);
let h38:=f0 (L e77 h25) (L e28 h6);
B (R e56 h38) (R e54 h30) (R e53 h26))) (fun h20=>let h33:=f1 (L e83 h31) (L e64 h20);
let h7:=f0 (R e31 h33) (R e30 h17);
let h29:=f0 (R e80 h33) (L e27 h6);
let h30:=f2 (L e67 h21) (R e82 h33);
let h4:=f1 (R e20 h29) (R e18 h20);
let h16:=f1 (L e29 h7) (R e54 h30);
let h26:=f2 (L e3 h0) (L e53 h16);
let h37:=f2 (L e69 h21) (L e55 h16);
let h38:=f0 (L e56 h16) (L e28 h6);
let h15:=f0 (L e17 h4) (R e50 h26);
B (R e77 h38) (L e19 h4) (R e76 h26))) (fun h21=>let h20:=f2 (L e48 h14) (R e62 h21);
let h33:=f1 (L e83 h31) (L e64 h20);
let h7:=f0 (R e31 h33) (R e30 h17);
let h29:=f0 (R e80 h33) (L e27 h6);
let h34:=f2 (L e81 h29) (L e68 h21);
let h4:=f1 (R e20 h29) (R e18 h20);
let h15:=f0 (L e17 h4) (R e51 h34);
let h37:=f2 (L e52 h15) (L e69 h21);
let h16:=f1 (L e29 h7) (R e55 h37);
let h26:=f2 (L e3 h0) (L e53 h16);
let h38:=f0 (L e56 h16) (L e28 h6);
B (R e77 h38) (L e19 h4) (R e76 h26))))) (fun h5=>s12 (L e48 h14) (fun h20=>let h21:=f0 (L e62 h20) (R e66 h27);
s01 (L e23 h5) (fun h31=>let h10:=f2 (R e40 h31) (L e9 h2);
let h33:=f2 (L e83 h31) (L e64 h20);
let h30:=f1 (L e67 h21) (R e82 h33);
s01 (R e32 h10) (fun h8=>let h12:=f1 (L e33 h8) (R e45 h17);
let h19:=f2 (L e34 h8) (L e10 h2);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
let h11:=f2 (R e44 h31) (R e41 h12);
B (R e47 h28) (L e25 h6) (L e39 h10)) (fun h8=>let h12:=f0 (L e33 h8) (R e45 h17);
s01 (L e39 h10) (fun h13=>let h6:=f2 (R e25 h13) (R e24 h8);
let h22:=f0 (L e63 h20) (L e26 h6);
let h3:=f0 (R e15 h32) (R e13 h6);
s12 (R e41 h12) (fun h11=>let h0:=f0 (R e1 h11) (R e0 h5);
let h25:=f2 (L e70 h22) (L e43 h11);
let h26:=f1 (L e3 h0) (L e76 h25);
let h4:=f0 (R e18 h20) (R e19 h25);
let h15:=f2 (L e17 h4) (R e50 h26);
let h29:=f1 (L e20 h4) (L e27 h6);
B (L e68 h21) (L e81 h29) (L e51 h15)) (fun h11=>let h25:=f1 (L e70 h22) (L e43 h11);
let h38:=f0 (L e77 h25) (L e28 h6);
let h16:=f2 (R e56 h38) (R e54 h30);
let h26:=f0 (L e76 h25) (L e53 h16);
let h37:=f1 (L e69 h21) (L e55 h16);
let h0:=f1 (R e3 h26) (R e0 h5);
let h15:=f2 (R e50 h26) (R e52 h37);
let h34:=f1 (L e68 h21) (L e51 h15);
let h4:=f0 (R e18 h20) (R e17 h15);
B (L e20 h4) (R e81 h34) (L e27 h6))) (fun h13=>let h11:=f2 (R e41 h12) (R e42 h13);
let h28:=f2 (L e46 h12) (L e47 h13);
let h3:=f0 (R e15 h32) (R e14 h28);
let h6:=f2 (L e13 h3) (R e24 h8);
let h19:=f0 (L e10 h2) (R e60 h28);
let h22:=f0 (L e63 h20) (L e26 h6);
let h25:=f1 (L e70 h22) (L e43 h11);
let h38:=f0 (L e77 h25) (L e28 h6);
let h16:=f2 (R e56 h38) (R e54 h30);
let h26:=f0 (L e76 h25) (L e53 h16);
let h37:=f1 (L e69 h21) (L e55 h16);
let h0:=f1 (R e3 h26) (R e0 h5);
let h15:=f2 (R e50 h26) (R e52 h37);
let h34:=f1 (L e68 h21) (L e51 h15);
let h4:=f0 (R e18 h20) (R e17 h15);
B (L e20 h4) (R e81 h34) (L e27 h6)))) (fun h31=>s02 (R e44 h31) (fun h11=>let h0:=f1 (R e1 h11) (R e0 h5);
let h12:=f1 (L e41 h11) (R e45 h17);
s02 (R e15 h32) (fun h3=>let h28:=f2 (L e14 h3) (L e46 h12);
let h13:=f1 (L e42 h11) (R e47 h28);
let h19:=f0 (L e10 h2) (R e60 h28);
let h6:=f2 (L e13 h3) (R e25 h13);
B (R e34 h19) (R e33 h12) (L e24 h6)) (fun h3=>let h28:=f0 (L e46 h12) (L e14 h3);
let h19:=f2 (R e60 h28) (L e10 h2);
let h8:=f0 (R e33 h12) (R e34 h19);
let h10:=f2 (L e32 h8) (L e9 h2);
let h13:=f1 (L e42 h11) (L e39 h10);
B (R e24 h8) (R e25 h13) (L e13 h3))) (fun h11=>s01 (L e43 h11) (fun h25=>let h4:=f2 (R e19 h25) (R e18 h20);
let h22:=f2 (R e70 h25) (L e63 h20);
let h34:=f1 (L e68 h21) (L e71 h22);
let h15:=f0 (R e51 h34) (L e17 h4);
let h29:=f0 (R e81 h34) (L e20 h4);
let h33:=f2 (L e80 h29) (L e64 h20);
let h6:=f1 (R e27 h29) (R e26 h22);
let h13:=f0 (L e25 h6) (L e42 h11);
let h30:=f1 (L e67 h21) (R e82 h33);
let h38:=f2 (L e77 h25) (L e28 h6);
let h10:=f2 (R e39 h13) (L e9 h2);
let h16:=f0 (R e54 h30) (R e56 h38);
let h7:=f1 (R e29 h16) (R e30 h17);
let h8:=f0 (L e24 h6) (R e32 h10);
let h12:=f1 (L e33 h8) (L e41 h11);
let h19:=f2 (L e34 h8) (L e10 h2);
B (L e47 h13) (L e46 h12) (L e60 h19)) (fun h25=>s02 (L e64 h20) (fun h33=>let h7:=f1 (R e31 h33) (R e30 h17);
s02 (L e29 h7) (fun h16=>let h26:=f2 (L e53 h16) (L e76 h25);
let h38:=f2 (L e56 h16) (L e77 h25);
s01 (R e28 h38) (fun h6=>let h3:=f2 (R e13 h6) (R e15 h32);
let h13:=f1 (L e25 h6) (L e42 h11);
let h22:=f2 (L e26 h6) (L e63 h20);
let h28:=f0 (L e47 h13) (L e14 h3);
let h34:=f1 (L e68 h21) (L e71 h22);
let h12:=f1 (R e46 h28) (L e41 h11);
let h15:=f0 (R e51 h34) (R e50 h26);
let h19:=f2 (R e60 h28) (L e10 h2);
let h29:=f2 (L e27 h6) (R e81 h34);
B (R e17 h15) (R e18 h20) (R e20 h29)) (fun h6=>let h13:=f0 (L e25 h6) (L e42 h11);
let h29:=f2 (R e80 h33) (L e27 h6);
let h34:=f1 (L e68 h21) (L e81 h29);
let h4:=f0 (R e18 h20) (R e20 h29);
let h10:=f2 (R e39 h13) (L e9 h2);
B (L e17 h4) (R e51 h34) (R e50 h26))) (fun h16=>let h26:=f0 (L e76 h25) (L e53 h16);
let h30:=f1 (L e67 h21) (L e54 h16);
let h37:=f1 (L e69 h21) (L e55 h16);
let h38:=f0 (L e77 h25) (L e56 h16);
let h0:=f1 (R e3 h26) (R e0 h5);
let h15:=f2 (R e50 h26) (R e52 h37);
let h34:=f1 (L e68 h21) (L e51 h15);
let h4:=f0 (R e18 h20) (R e17 h15);
let h29:=f2 (L e20 h4) (R e81 h34);
let h6:=f1 (R e28 h38) (R e27 h29);
let h13:=f0 (L e25 h6) (L e42 h11);
let h10:=f2 (R e39 h13) (L e9 h2);
let h8:=f0 (L e24 h6) (R e32 h10);
let h12:=f1 (L e33 h8) (L e41 h11);
let h19:=f2 (L e34 h8) (L e10 h2);
B (L e47 h13) (L e46 h12) (L e60 h19))) (fun h33=>let h30:=f1 (L e67 h21) (R e82 h33);
s02 (R e54 h30) (fun h16=>let h7:=f1 (R e29 h16) (R e30 h17);
let h26:=f2 (L e53 h16) (L e76 h25);
let h38:=f2 (L e56 h16) (L e77 h25);
s01 (R e28 h38) (fun h6=>let h3:=f2 (R e13 h6) (R e15 h32);
let h13:=f1 (L e25 h6) (L e42 h11);
let h22:=f2 (L e26 h6) (L e63 h20);
let h28:=f0 (L e47 h13) (L e14 h3);
let h29:=f1 (L e27 h6) (R e80 h33);
B (L e68 h21) (L e81 h29) (L e71 h22)) (fun h6=>let h13:=f0 (L e25 h6) (L e42 h11);
let h29:=f0 (L e27 h6) (R e80 h33);
let h4:=f2 (R e20 h29) (R e18 h20);
let h10:=f2 (R e39 h13) (L e9 h2);
let h8:=f0 (L e24 h6) (R e32 h10);
let h12:=f1 (L e33 h8) (L e41 h11);
let h19:=f2 (L e34 h8) (L e10 h2);
B (L e47 h13) (L e46 h12) (L e60 h19))) (fun h16=>let h26:=f0 (L e76 h25) (L e53 h16);
let h37:=f1 (L e69 h21) (L e55 h16);
let h38:=f0 (L e77 h25) (L e56 h16);
let h0:=f1 (R e3 h26) (R e0 h5);
let h15:=f2 (R e50 h26) (R e52 h37);
let h34:=f1 (L e68 h21) (L e51 h15);
let h4:=f0 (R e18 h20) (R e17 h15);
B (L e20 h4) (R e81 h34) (R e80 h33))))))) (fun h20=>s01 (L e23 h5) (fun h31=>let h10:=f2 (R e40 h31) (L e9 h2);
let h33:=f1 (L e83 h31) (L e64 h20);
let h7:=f0 (R e31 h33) (R e30 h17);
s01 (R e32 h10) (fun h8=>let h12:=f1 (L e33 h8) (R e45 h17);
let h19:=f2 (L e34 h8) (L e10 h2);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
let h11:=f2 (R e44 h31) (R e41 h12);
B (R e47 h28) (L e25 h6) (L e39 h10)) (fun h8=>let h12:=f0 (L e33 h8) (R e45 h17);
s01 (L e39 h10) (fun h13=>let h6:=f2 (R e25 h13) (R e24 h8);
let h29:=f0 (R e80 h33) (L e27 h6);
let h3:=f0 (R e15 h32) (R e13 h6);
let h4:=f1 (R e20 h29) (R e18 h20);
s12 (L e29 h7) (fun h16=>let h38:=f0 (L e56 h16) (L e28 h6);
let h25:=f2 (R e77 h38) (L e19 h4);
let h26:=f0 (L e53 h16) (L e76 h25);
let h0:=f1 (R e3 h26) (R e0 h5);
B (R e41 h12) (L e1 h0) (R e43 h25)) (fun h16=>let h30:=f0 (R e82 h33) (L e54 h16);
let h21:=f1 (R e67 h30) (L e62 h20);
let h34:=f2 (L e81 h29) (L e68 h21);
let h37:=f0 (L e69 h21) (L e55 h16);
B (R e52 h37) (L e17 h4) (R e51 h34))) (fun h13=>let h11:=f2 (R e41 h12) (R e42 h13);
let h28:=f2 (L e46 h12) (L e47 h13);
let h3:=f0 (R e15 h32) (R e14 h28);
let h6:=f2 (L e13 h3) (R e24 h8);
let h19:=f0 (L e10 h2) (R e60 h28);
let h29:=f0 (R e80 h33) (L e27 h6);
let h4:=f1 (R e20 h29) (R e18 h20);
let h25:=f0 (L e19 h4) (L e43 h11);
let h38:=f1 (L e77 h25) (L e28 h6);
let h16:=f2 (L e29 h7) (R e56 h38);
let h22:=f1 (R e70 h25) (L e26 h6);
let h26:=f1 (L e76 h25) (L e53 h16);
let h30:=f0 (R e82 h33) (L e54 h16);
let h34:=f2 (L e81 h29) (L e71 h22);
let h0:=f0 (R e3 h26) (R e0 h5);
let h15:=f0 (L e17 h4) (R e51 h34);
let h21:=f1 (R e67 h30) (L e62 h20);
B (L e52 h15) (L e69 h21) (L e55 h16)))) (fun h31=>let h33:=f0 (L e83 h31) (L e64 h20);
let h7:=f1 (R e31 h33) (R e30 h17);
s02 (L e29 h7) (fun h16=>s02 (R e44 h31) (fun h11=>let h0:=f1 (R e1 h11) (R e0 h5);
let h12:=f1 (L e41 h11) (R e45 h17);
let h26:=f2 (L e53 h16) (L e3 h0);
let h25:=f1 (L e43 h11) (R e76 h26);
let h38:=f2 (L e56 h16) (L e77 h25);
let h4:=f0 (R e19 h25) (R e18 h20);
let h15:=f1 (L e17 h4) (R e50 h26);
let h22:=f0 (R e70 h25) (L e63 h20);
let h34:=f2 (L e71 h22) (L e51 h15);
let h37:=f2 (L e55 h16) (L e52 h15);
let h6:=f1 (R e26 h22) (R e28 h38);
let h13:=f2 (L e42 h11) (L e25 h6);
let h28:=f0 (L e46 h12) (L e47 h13);
B (L e20 h4) (L e27 h6) (R e81 h34)) (fun h11=>s01 (L e43 h11) (fun h25=>let h4:=f1 (R e19 h25) (R e18 h20);
let h22:=f1 (R e70 h25) (L e63 h20);
let h29:=f2 (R e80 h33) (L e20 h4);
let h34:=f0 (L e71 h22) (L e81 h29);
let h6:=f0 (R e26 h22) (R e27 h29);
let h13:=f1 (L e25 h6) (L e42 h11);
let h15:=f2 (R e51 h34) (L e17 h4);
let h21:=f1 (R e68 h34) (L e62 h20);
let h26:=f1 (L e53 h16) (L e50 h15);
let h30:=f2 (L e54 h16) (L e67 h21);
B (L e55 h16) (L e69 h21) (L e52 h15)) (fun h25=>let h4:=f0 (R e19 h25) (R e18 h20);
let h22:=f0 (R e70 h25) (L e63 h20);
let h26:=f2 (L e53 h16) (L e76 h25);
let h38:=f2 (L e56 h16) (L e77 h25);
let h6:=f1 (R e26 h22) (R e28 h38);
let h13:=f0 (L e25 h6) (L e42 h11);
let h15:=f1 (L e17 h4) (R e50 h26);
let h29:=f2 (L e20 h4) (L e27 h6);
B (L e71 h22) (L e51 h15) (L e81 h29)))) (fun h16=>let h30:=f1 (R e82 h33) (L e54 h16);
let h21:=f0 (R e67 h30) (L e62 h20);
let h37:=f1 (L e69 h21) (L e55 h16);
s01 (R e0 h5) (fun h0=>let h11:=f2 (L e1 h0) (R e44 h31);
let h26:=f1 (L e3 h0) (L e53 h16);
let h25:=f0 (R e76 h26) (L e43 h11);
let h38:=f1 (L e77 h25) (L e56 h16);
let h4:=f1 (R e19 h25) (R e18 h20);
let h22:=f1 (R e70 h25) (L e63 h20);
let h29:=f2 (R e80 h33) (L e20 h4);
B (L e68 h21) (L e71 h22) (L e81 h29)) (fun h0=>let h26:=f0 (L e3 h0) (L e53 h16);
let h15:=f2 (R e50 h26) (R e52 h37);
let h34:=f1 (L e68 h21) (L e51 h15);
let h22:=f0 (R e71 h34) (L e63 h20);
let h29:=f2 (R e80 h33) (R e81 h34);
let h6:=f1 (R e26 h22) (R e27 h29);
let h38:=f0 (L e28 h6) (L e56 h16);
s02 (L e1 h0) (fun h11=>let h12:=f1 (L e41 h11) (R e45 h17);
let h13:=f2 (L e42 h11) (L e25 h6);
let h28:=f0 (L e46 h12) (L e47 h13);
let h3:=f2 (R e14 h28) (R e13 h6);
let h10:=f0 (L e9 h2) (R e39 h13);
let h19:=f2 (R e60 h28) (L e10 h2);
B (R e32 h10) (L e24 h6) (R e34 h19)) (fun h11=>let h13:=f0 (L e25 h6) (L e42 h11);
let h25:=f1 (L e70 h22) (L e43 h11);
let h4:=f0 (R e19 h25) (R e17 h15);
let h10:=f2 (R e39 h13) (L e9 h2);
let h8:=f0 (L e24 h6) (R e32 h10);
let h12:=f1 (L e33 h8) (L e41 h11);
let h19:=f2 (L e34 h8) (L e10 h2);
B (L e47 h13) (L e46 h12) (L e60 h19))))))))) (fun h9=>s01 (R e5 h9) (fun h1=>let h24:=f2 (L e6 h1) (R e75 h40);
let h32:=f1 (L e8 h1) (L e74 h24);
let h17:=f2 (R e58 h36) (R e57 h32);
s12 (R e65 h36) (fun h20=>let h14:=f0 (R e48 h20) (L e35 h9);
let h21:=f0 (L e62 h20) (R e66 h27);
let h39:=f2 (L e49 h14) (L e85 h32);
s02 (L e64 h20) (fun h33=>let h7:=f1 (R e31 h33) (R e30 h17);
s12 (R e83 h33) (fun h31=>let h5:=f2 (R e21 h14) (R e23 h31);
let h35:=f2 (R e86 h36) (L e84 h31);
s02 (R e18 h20) (fun h4=>s01 (R e0 h5) (fun h0=>let h11:=f2 (L e1 h0) (R e44 h31);
let h25:=f1 (L e19 h4) (L e43 h11);
let h26:=f2 (L e3 h0) (L e76 h25);
let h15:=f1 (L e17 h4) (R e50 h26);
let h16:=f0 (L e29 h7) (R e53 h26);
let h34:=f2 (L e68 h21) (L e51 h15);
let h37:=f2 (L e55 h16) (L e52 h15);
let h38:=f2 (L e56 h16) (L e77 h25);
let h22:=f0 (L e63 h20) (R e71 h34);
let h29:=f1 (L e20 h4) (R e81 h34);
B (R e26 h22) (R e27 h29) (R e28 h38)) (fun h0=>s02 (L e29 h7) (fun h16=>let h26:=f2 (L e53 h16) (L e3 h0);
let h15:=f1 (L e17 h4) (R e50 h26);
let h25:=f1 (L e19 h4) (R e76 h26);
let h34:=f2 (L e68 h21) (L e51 h15);
let h37:=f2 (L e55 h16) (L e52 h15);
let h38:=f2 (L e56 h16) (L e77 h25);
let h22:=f0 (L e63 h20) (R e71 h34);
let h29:=f1 (L e20 h4) (R e81 h34);
B (R e26 h22) (R e27 h29) (R e28 h38)) (fun h16=>let h26:=f0 (L e3 h0) (L e53 h16);
let h30:=f1 (L e67 h21) (L e54 h16);
let h37:=f1 (L e69 h21) (L e55 h16);
let h15:=f2 (L e17 h4) (R e52 h37);
let h34:=f1 (L e68 h21) (L e51 h15);
let h29:=f2 (L e20 h4) (R e81 h34);
s12 (L e19 h4) (fun h25=>let h38:=f0 (L e77 h25) (L e56 h16);
let h6:=f1 (R e28 h38) (R e27 h29);
s02 (L e1 h0) (fun h11=>let h12:=f1 (L e41 h11) (R e45 h17);
let h13:=f2 (L e42 h11) (L e25 h6);
let h28:=f0 (L e46 h12) (L e47 h13);
let h3:=f2 (R e14 h28) (R e13 h6);
let h10:=f0 (R e40 h31) (R e39 h13);
let h19:=f2 (R e60 h28) (R e61 h40);
let h2:=f1 (R e9 h10) (R e10 h19);
B (R e32 h10) (L e24 h6) (R e34 h19)) (fun h11=>let h13:=f0 (L e25 h6) (L e42 h11);
let h10:=f2 (R e39 h13) (R e40 h31);
let h8:=f0 (L e24 h6) (R e32 h10);
let h12:=f1 (L e33 h8) (L e41 h11);
let h19:=f2 (L e34 h8) (R e61 h40);
B (L e47 h13) (L e46 h12) (L e60 h19))) (fun h25=>let h11:=f0 (L e1 h0) (R e43 h25);
let h12:=f1 (L e41 h11) (R e45 h17);
let h22:=f0 (L e63 h20) (R e70 h25);
let h6:=f1 (R e26 h22) (R e27 h29);
let h13:=f2 (L e42 h11) (L e25 h6);
let h28:=f0 (L e46 h12) (L e47 h13);
let h38:=f0 (L e28 h6) (L e56 h16);
let h3:=f2 (R e14 h28) (R e13 h6);
let h10:=f0 (R e40 h31) (R e39 h13);
let h19:=f2 (R e60 h28) (R e61 h40);
let h2:=f1 (R e9 h10) (R e10 h19);
B (R e32 h10) (L e24 h6) (R e34 h19))))) (fun h4=>let h29:=f1 (R e80 h33) (L e20 h4);
let h34:=f2 (L e68 h21) (L e81 h29);
let h22:=f0 (L e63 h20) (R e71 h34);
let h25:=f1 (L e70 h22) (L e19 h4);
let h6:=f2 (R e26 h22) (R e27 h29);
let h38:=f0 (L e77 h25) (L e28 h6);
let h3:=f0 (R e15 h32) (R e13 h6);
let h16:=f2 (R e56 h38) (L e29 h7);
let h26:=f0 (L e76 h25) (L e53 h16);
let h30:=f1 (L e67 h21) (L e54 h16);
let h37:=f1 (L e69 h21) (L e55 h16);
let h0:=f1 (R e3 h26) (R e0 h5);
B (R e50 h26) (R e52 h37) (L e17 h4))) (fun h31=>let h5:=f1 (R e21 h14) (R e23 h31);
let h18:=f0 (L e22 h5) (L e36 h9);
let h35:=f1 (L e59 h18) (L e84 h31);
let h0:=f0 (R e0 h5) (R e2 h17);
let h2:=f0 (R e12 h35) (R e11 h27);
let h10:=f1 (L e9 h2) (R e40 h31);
let h11:=f1 (L e1 h0) (R e44 h31);
let h12:=f0 (L e41 h11) (R e45 h17);
let h19:=f2 (L e10 h2) (R e61 h40);
let h28:=f1 (L e46 h12) (L e60 h19);
B (R e33 h12) (R e32 h10) (R e34 h19))) (fun h33=>let h30:=f1 (L e67 h21) (R e82 h33);
s02 (R e18 h20) (fun h4=>let h29:=f1 (L e20 h4) (R e80 h33);
let h34:=f2 (L e68 h21) (L e81 h29);
let h15:=f1 (L e17 h4) (R e51 h34);
let h22:=f0 (L e63 h20) (R e71 h34);
let h37:=f2 (L e69 h21) (L e52 h15);
let h6:=f2 (R e26 h22) (R e27 h29);
let h16:=f0 (R e54 h30) (R e55 h37);
let h26:=f2 (L e53 h16) (L e50 h15);
let h38:=f1 (L e56 h16) (L e28 h6);
let h3:=f0 (R e15 h32) (R e13 h6);
let h7:=f1 (R e29 h16) (R e30 h17);
B (L e19 h4) (R e77 h38) (R e76 h26)) (fun h4=>s02 (R e54 h30) (fun h16=>let h7:=f1 (R e29 h16) (R e30 h17);
s01 (L e19 h4) (fun h25=>let h22:=f2 (R e70 h25) (L e63 h20);
let h34:=f1 (L e68 h21) (L e71 h22);
let h15:=f0 (R e51 h34) (L e17 h4);
let h29:=f0 (R e81 h34) (L e20 h4);
let h6:=f1 (R e27 h29) (R e26 h22);
let h38:=f2 (L e56 h16) (L e28 h6);
s02 (L e24 h6) (fun h8=>let h12:=f1 (L e33 h8) (R e45 h17);
let h19:=f2 (L e34 h8) (R e61 h40);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e13 h6);
let h11:=f2 (R e43 h25) (R e41 h12);
B (R e47 h28) (L e25 h6) (L e42 h11)) (fun h8=>let h19:=f0 (R e61 h40) (L e34 h8);
let h2:=f1 (R e10 h19) (R e11 h27);
let h10:=f0 (L e9 h2) (L e32 h8);
let h13:=f2 (L e39 h10) (L e25 h6);
let h28:=f1 (L e60 h19) (L e47 h13);
let h31:=f1 (L e40 h10) (R e83 h33);
let h35:=f2 (R e86 h36) (L e12 h2);
let h5:=f2 (R e21 h14) (R e23 h31);
B (R e43 h25) (R e44 h31) (R e42 h13))) (fun h25=>let h26:=f2 (L e53 h16) (L e76 h25);
let h38:=f2 (L e56 h16) (L e77 h25);
s01 (R e28 h38) (fun h6=>let h3:=f2 (R e13 h6) (R e15 h32);
let h22:=f2 (L e26 h6) (L e63 h20);
let h29:=f1 (L e27 h6) (L e20 h4);
B (L e68 h21) (L e81 h29) (L e71 h22)) (fun h6=>let h29:=f0 (L e27 h6) (L e20 h4);
s02 (L e24 h6) (fun h8=>let h12:=f1 (L e33 h8) (R e45 h17);
let h19:=f2 (L e34 h8) (R e61 h40);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e13 h6);
let h13:=f2 (R e47 h28) (L e25 h6);
let h10:=f1 (L e32 h8) (R e39 h13);
let h11:=f0 (R e41 h12) (R e42 h13);
B (L e44 h11) (L e40 h10) (R e83 h33)) (fun h8=>let h19:=f0 (R e61 h40) (L e34 h8);
let h2:=f1 (R e10 h19) (R e11 h27);
let h10:=f0 (L e9 h2) (L e32 h8);
let h13:=f2 (L e39 h10) (L e25 h6);
let h28:=f1 (L e60 h19) (L e47 h13);
let h31:=f1 (L e40 h10) (R e83 h33);
let h35:=f2 (R e86 h36) (L e12 h2);
let h5:=f2 (R e21 h14) (R e23 h31);
let h11:=f0 (R e43 h25) (R e42 h13);
B (L e41 h11) (R e46 h28) (L e33 h8))))) (fun h16=>let h37:=f1 (L e69 h21) (L e55 h16);
let h15:=f0 (R e52 h37) (L e17 h4);
let h26:=f1 (L e50 h15) (L e53 h16);
let h0:=f0 (R e3 h26) (R e2 h17);
let h25:=f0 (R e76 h26) (L e19 h4);
let h38:=f1 (L e77 h25) (L e56 h16);
let h22:=f2 (R e70 h25) (L e63 h20);
let h34:=f1 (L e51 h15) (L e71 h22);
let h6:=f0 (R e28 h38) (R e26 h22);
B (L e27 h6) (R e81 h34) (L e20 h4))))) (fun h20=>s01 (L e64 h20) (fun h33=>let h7:=f1 (R e31 h33) (R e30 h17);
s12 (R e83 h33) (fun h31=>let h35:=f2 (R e86 h36) (L e84 h31);
s01 (R e2 h17) (fun h0=>let h5:=f2 (L e0 h0) (R e23 h31);
let h11:=f2 (L e1 h0) (R e44 h31);
let h39:=f2 (L e4 h0) (L e85 h32);
s01 (L e43 h11) (fun h25=>let h4:=f1 (R e19 h25) (R e18 h20);
let h22:=f1 (R e70 h25) (L e63 h20);
let h29:=f2 (R e80 h33) (L e20 h4);
let h34:=f0 (L e71 h22) (L e81 h29);
let h6:=f0 (R e26 h22) (R e27 h29);
let h13:=f1 (L e25 h6) (L e42 h11);
let h15:=f2 (R e51 h34) (L e17 h4);
let h21:=f1 (R e68 h34) (L e62 h20);
let h26:=f1 (L e3 h0) (L e50 h15);
let h30:=f2 (R e82 h33) (L e67 h21);
let h37:=f0 (L e69 h21) (L e52 h15);
let h3:=f2 (R e13 h6) (R e15 h32);
B (R e55 h37) (L e29 h7) (R e54 h30)) (fun h25=>let h4:=f0 (R e19 h25) (R e18 h20);
let h22:=f0 (R e70 h25) (L e63 h20);
let h26:=f2 (L e3 h0) (L e76 h25);
let h15:=f1 (L e17 h4) (R e50 h26);
let h16:=f0 (L e29 h7) (R e53 h26);
let h34:=f2 (L e71 h22) (L e51 h15);
let h37:=f2 (L e55 h16) (L e52 h15);
let h38:=f2 (L e56 h16) (L e77 h25);
let h6:=f1 (R e26 h22) (R e28 h38);
let h13:=f0 (L e25 h6) (L e42 h11);
B (L e20 h4) (L e27 h6) (R e81 h34))) (fun h0=>s02 (L e29 h7) (fun h16=>let h26:=f2 (L e53 h16) (L e3 h0);
s01 (R e76 h26) (fun h25=>let h4:=f1 (R e19 h25) (R e18 h20);
let h11:=f2 (R e43 h25) (L e1 h0);
let h15:=f0 (L e17 h4) (R e50 h26);
let h22:=f1 (R e70 h25) (L e63 h20);
let h29:=f2 (R e80 h33) (L e20 h4);
B (L e51 h15) (L e71 h22) (L e81 h29)) (fun h25=>let h4:=f0 (R e19 h25) (R e18 h20);
let h15:=f1 (L e17 h4) (R e50 h26);
let h22:=f0 (R e70 h25) (L e63 h20);
let h34:=f2 (L e71 h22) (L e51 h15);
let h37:=f2 (L e55 h16) (L e52 h15);
let h38:=f2 (L e56 h16) (L e77 h25);
let h6:=f1 (R e26 h22) (R e28 h38);
B (L e20 h4) (L e27 h6) (R e81 h34))) (fun h16=>let h26:=f0 (L e3 h0) (L e53 h16);
let h30:=f1 (R e82 h33) (L e54 h16);
let h21:=f0 (R e67 h30) (L e62 h20);
let h37:=f1 (L e69 h21) (L e55 h16);
let h15:=f2 (R e50 h26) (R e52 h37);
let h34:=f1 (L e68 h21) (L e51 h15);
let h22:=f0 (R e71 h34) (L e63 h20);
let h29:=f2 (R e80 h33) (R e81 h34);
let h6:=f1 (R e26 h22) (R e27 h29);
let h38:=f0 (L e28 h6) (L e56 h16);
s02 (L e1 h0) (fun h11=>let h12:=f1 (L e41 h11) (R e45 h17);
let h13:=f2 (L e42 h11) (L e25 h6);
let h28:=f0 (L e46 h12) (L e47 h13);
let h3:=f2 (R e14 h28) (R e13 h6);
let h10:=f0 (R e40 h31) (R e39 h13);
let h19:=f2 (R e60 h28) (R e61 h40);
let h2:=f1 (R e9 h10) (R e10 h19);
B (R e32 h10) (L e24 h6) (R e34 h19)) (fun h11=>let h13:=f0 (L e25 h6) (L e42 h11);
let h25:=f1 (L e70 h22) (L e43 h11);
let h4:=f0 (R e19 h25) (R e17 h15);
let h10:=f2 (R e39 h13) (R e40 h31);
let h8:=f0 (L e24 h6) (R e32 h10);
let h12:=f1 (L e33 h8) (L e41 h11);
let h19:=f2 (L e34 h8) (R e61 h40);
B (L e47 h13) (L e46 h12) (L e60 h19))))) (fun h31=>let h35:=f1 (R e86 h36) (L e84 h31);
let h2:=f0 (R e12 h35) (R e11 h27);
let h10:=f1 (L e9 h2) (R e40 h31);
let h18:=f0 (R e59 h35) (L e36 h9);
let h19:=f2 (L e10 h2) (R e61 h40);
let h5:=f1 (R e22 h18) (R e23 h31);
let h8:=f0 (R e32 h10) (R e34 h19);
let h12:=f1 (L e33 h8) (R e45 h17);
let h14:=f0 (L e21 h5) (L e35 h9);
let h28:=f0 (L e46 h12) (L e60 h19);
let h39:=f2 (L e49 h14) (L e85 h32);
let h0:=f0 (R e0 h5) (R e2 h17);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
B (L e1 h0) (R e41 h12) (R e44 h31))) (fun h33=>let h7:=f0 (R e31 h33) (R e30 h17);
s02 (R e83 h33) (fun h31=>s12 (R e23 h31) (fun h5=>let h0:=f0 (R e0 h5) (R e2 h17);
let h14:=f0 (L e21 h5) (L e35 h9);
let h18:=f0 (L e22 h5) (L e36 h9);
let h39:=f2 (L e4 h0) (L e85 h32);
s12 (R e40 h31) (fun h10=>let h2:=f0 (R e9 h10) (R e11 h27);
let h19:=f2 (L e10 h2) (R e61 h40);
let h8:=f0 (R e32 h10) (R e34 h19);
let h12:=f1 (L e33 h8) (R e45 h17);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
let h11:=f2 (L e1 h0) (R e41 h12);
B (R e47 h28) (L e25 h6) (L e42 h11)) (fun h10=>s12 (L e29 h7) (fun h16=>let h26:=f2 (L e3 h0) (L e53 h16);
s01 (R e76 h26) (fun h25=>let h4:=f1 (R e19 h25) (R e18 h20);
let h15:=f0 (L e17 h4) (R e50 h26);
let h22:=f1 (R e70 h25) (L e63 h20);
let h34:=f2 (L e51 h15) (L e71 h22);
let h37:=f2 (L e52 h15) (L e55 h16);
let h38:=f2 (L e77 h25) (L e56 h16);
let h6:=f0 (R e26 h22) (R e28 h38);
let h8:=f1 (L e24 h6) (R e32 h10);
let h12:=f0 (L e33 h8) (R e45 h17);
let h13:=f1 (L e25 h6) (L e39 h10);
let h28:=f2 (L e46 h12) (L e47 h13);
B (L e27 h6) (L e20 h4) (R e81 h34)) (fun h25=>let h4:=f0 (R e19 h25) (R e18 h20);
let h11:=f2 (L e1 h0) (R e43 h25);
let h15:=f1 (L e17 h4) (R e50 h26);
let h22:=f0 (R e70 h25) (L e63 h20);
let h29:=f2 (L e20 h4) (R e80 h33);
B (L e71 h22) (L e51 h15) (L e81 h29))) (fun h16=>let h26:=f1 (L e3 h0) (L e53 h16);
let h30:=f0 (R e82 h33) (L e54 h16);
let h21:=f1 (R e67 h30) (L e62 h20);
let h37:=f0 (L e69 h21) (L e55 h16);
let h15:=f2 (R e52 h37) (R e50 h26);
let h34:=f0 (L e68 h21) (L e51 h15);
let h22:=f1 (R e71 h34) (L e63 h20);
let h29:=f2 (R e81 h34) (R e80 h33);
let h6:=f0 (R e26 h22) (R e27 h29);
let h8:=f1 (L e24 h6) (R e32 h10);
let h12:=f0 (L e33 h8) (R e45 h17);
let h13:=f1 (L e25 h6) (L e39 h10);
let h28:=f2 (L e46 h12) (L e47 h13);
let h38:=f1 (L e28 h6) (L e56 h16);
B (R e13 h6) (R e15 h32) (R e14 h28)))) (fun h5=>s12 (R e40 h31) (fun h10=>let h2:=f0 (R e9 h10) (R e11 h27);
let h19:=f2 (L e10 h2) (R e61 h40);
let h8:=f0 (R e32 h10) (R e34 h19);
let h12:=f1 (L e33 h8) (R e45 h17);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
let h11:=f2 (R e44 h31) (R e41 h12);
B (R e47 h28) (L e25 h6) (L e42 h11)) (fun h10=>s01 (R e32 h10) (fun h8=>let h12:=f1 (L e33 h8) (R e45 h17);
let h19:=f2 (L e34 h8) (R e61 h40);
let h28:=f0 (L e46 h12) (L e60 h19);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
let h11:=f2 (R e44 h31) (R e41 h12);
B (R e47 h28) (L e25 h6) (L e39 h10)) (fun h8=>let h12:=f0 (L e33 h8) (R e45 h17);
s02 (R e24 h8) (fun h6=>let h3:=f2 (R e13 h6) (R e15 h32);
let h13:=f1 (L e25 h6) (L e39 h10);
let h22:=f1 (L e26 h6) (L e63 h20);
B (L e46 h12) (L e47 h13) (L e14 h3)) (fun h6=>let h3:=f0 (R e15 h32) (R e13 h6);
let h29:=f0 (R e80 h33) (L e27 h6);
let h4:=f1 (R e20 h29) (R e18 h20);
s12 (L e29 h7) (fun h16=>let h38:=f0 (L e56 h16) (L e28 h6);
let h25:=f2 (R e77 h38) (L e19 h4);
let h26:=f0 (L e53 h16) (L e76 h25);
let h0:=f1 (R e3 h26) (R e0 h5);
B (R e41 h12) (L e1 h0) (R e43 h25)) (fun h16=>let h30:=f0 (R e82 h33) (L e54 h16);
let h21:=f1 (R e67 h30) (L e62 h20);
let h34:=f2 (L e81 h29) (L e68 h21);
let h37:=f0 (L e69 h21) (L e55 h16);
B (R e52 h37) (L e17 h4) (R e51 h34))))))) (fun h31=>let h35:=f1 (R e86 h36) (L e84 h31);
let h2:=f0 (R e12 h35) (R e11 h27);
let h10:=f1 (L e9 h2) (R e40 h31);
let h18:=f0 (R e59 h35) (L e36 h9);
let h19:=f2 (L e10 h2) (R e61 h40);
let h5:=f1 (R e22 h18) (R e23 h31);
let h8:=f0 (R e32 h10) (R e34 h19);
let h12:=f1 (L e33 h8) (R e45 h17);
let h14:=f0 (L e21 h5) (L e35 h9);
let h28:=f0 (L e46 h12) (L e60 h19);
let h39:=f2 (L e49 h14) (L e85 h32);
let h0:=f0 (R e0 h5) (R e2 h17);
let h3:=f2 (R e14 h28) (R e15 h32);
let h6:=f1 (R e24 h8) (L e13 h3);
B (L e1 h0) (R e41 h12) (R e44 h31))))) (fun h1=>s02 (L e8 h1) (fun h32=>let h3:=f2 (R e15 h32) (R e16 h40);
let h24:=f2 (R e74 h32) (L e6 h1);
s02 (R e61 h40) (fun h19=>let h2:=f1 (R e10 h19) (R e11 h27);
let h28:=f1 (L e60 h19) (L e14 h3);
let h35:=f2 (R e86 h36) (L e12 h2);
s01 (L e13 h3) (fun h6=>let h13:=f2 (L e25 h6) (R e47 h28);
let h10:=f0 (L e9 h2) (R e39 h13);
let h31:=f1 (L e40 h10) (R e84 h35);
let h11:=f0 (R e44 h31) (R e42 h13);
let h12:=f2 (L e41 h11) (R e46 h28);
let h17:=f1 (R e57 h32) (L e45 h12);
let h0:=f2 (R e1 h11) (R e2 h17);
let h5:=f0 (R e23 h31) (L e0 h0);
let h8:=f1 (L e24 h6) (R e33 h12);
let h14:=f1 (L e21 h5) (L e35 h9);
let h18:=f1 (L e22 h5) (L e36 h9);
let h20:=f2 (R e65 h36) (L e48 h14);
let h22:=f1 (L e26 h6) (L e63 h20);
let h25:=f2 (L e43 h11) (L e70 h22);
let h33:=f0 (L e83 h31) (L e64 h20);
let h38:=f1 (L e28 h6) (L e77 h25);
B (L e85 h32) (L e49 h14) (L e4 h0)) (fun h6=>let h8:=f2 (R e34 h19) (L e24 h6);
let h10:=f0 (L e9 h2) (L e32 h8);
let h12:=f0 (R e46 h28) (L e33 h8);
let h13:=f2 (L e39 h10) (L e25 h6);
let h31:=f1 (L e40 h10) (R e84 h35);
B (R e41 h12) (R e44 h31) (R e42 h13))) (fun h19=>s01 (L e13 h3) (fun h6=>let h8:=f1 (L e24 h6) (R e34 h19);
s12 (L e25 h6) (fun h13=>let h28:=f0 (L e47 h13) (L e14 h3);
let h12:=f2 (R e46 h28) (L e33 h8);
let h17:=f1 (R e57 h32) (L e45 h12);
let h11:=f0 (R e42 h13) (R e41 h12);
let h0:=f2 (R e1 h11) (R e2 h17);
let h39:=f1 (L e85 h32) (L e4 h0);
let h14:=f0 (R e49 h39) (L e35 h9);
let h23:=f0 (R e73 h39) (L e37 h9);
let h5:=f1 (R e21 h14) (L e0 h0);
let h18:=f0 (L e22 h5) (L e36 h9);
let h31:=f2 (L e44 h11) (L e23 h5);
let h35:=f1 (L e59 h18) (L e84 h31);
let h2:=f0 (R e12 h35) (R e10 h19);
B (L e9 h2) (L e32 h8) (R e40 h31)) (fun h13=>let h10:=f0 (L e32 h8) (R e39 h13);
let h2:=f1 (R e9 h10) (R e10 h19);
let h35:=f2 (R e86 h36) (L e12 h2);
let h31:=f1 (L e40 h10) (R e84 h35);
let h11:=f0 (R e44 h31) (R e42 h13);
let h12:=f2 (L e41 h11) (L e33 h8);
let h17:=f1 (R e57 h32) (L e45 h12);
let h0:=f2 (R e1 h11) (R e2 h17);
let h5:=f0 (R e23 h31) (L e0 h0);
let h14:=f1 (L e21 h5) (L e35 h9);
let h18:=f1 (L e22 h5) (L e36 h9);
let h20:=f2 (R e65 h36) (L e48 h14);
let h22:=f1 (L e26 h6) (L e63 h20);
let h25:=f2 (L e43 h11) (L e70 h22);
let h33:=f0 (L e83 h31) (L e64 h20);
let h38:=f1 (L e28 h6) (L e77 h25);
B (L e85 h32) (L e49 h14) (L e4 h0))) (fun h6=>let h8:=f0 (L e24 h6) (R e34 h19);
s12 (R e57 h32) (fun h17=>let h12:=f2 (L e33 h8) (R e45 h17);
s01 (R e66 h27) (fun h21=>s01 (L e35 h9) (fun h14=>s01 (R e41 h12) (fun h11=>let h0:=f2 (R e1 h11) (R e2 h17);
let h5:=f1 (R e21 h14) (L e0 h0);
let h13:=f2 (L e42 h11) (L e25 h6);
let h18:=f0 (L e22 h5) (L e36 h9);
let h31:=f2 (L e44 h11) (L e23 h5);
let h35:=f1 (L e59 h18) (L e84 h31);
let h39:=f1 (L e49 h14) (L e4 h0);
let h2:=f0 (R e12 h35) (R e10 h19);
let h10:=f1 (L e9 h2) (R e39 h13);
let h23:=f0 (R e73 h39) (L e37 h9);
s12 (L e48 h14) (fun h20=>let h33:=f0 (L e64 h20) (L e83 h31);
let h7:=f2 (R e31 h33) (R e30 h17);
let h29:=f2 (R e80 h33) (L e27 h6);
let h34:=f1 (L e68 h21) (L e81 h29);
let h4:=f0 (R e18 h20) (R e20 h29);
let h15:=f2 (L e17 h4) (R e51 h34);
let h37:=f1 (L e69 h21) (L e52 h15);
let h16:=f0 (R e55 h37) (L e29 h7);
let h26:=f1 (L e53 h16) (L e3 h0);
let h38:=f2 (L e56 h16) (L e28 h6);
B (L e19 h4) (R e76 h26) (R e77 h38)) (fun h20=>let h22:=f0 (L e26 h6) (L e63 h20);
s12 (L e43 h11) (fun h25=>let h4:=f0 (R e19 h25) (R e18 h20);
let h26:=f0 (L e76 h25) (L e3 h0);
let h29:=f2 (L e20 h4) (L e27 h6);
let h34:=f1 (L e68 h21) (L e81 h29);
let h15:=f2 (L e17 h4) (R e51 h34);
let h37:=f1 (L e69 h21) (L e52 h15);
let h16:=f2 (R e53 h26) (R e55 h37);
let h30:=f1 (L e67 h21) (L e54 h16);
let h33:=f0 (L e82 h30) (L e64 h20);
let h38:=f0 (L e28 h6) (L e56 h16);
B (R e31 h33) (R e30 h17) (R e29 h16)) (fun h25=>let h38:=f0 (L e28 h6) (L e77 h25);
s12 (R e56 h38) (fun h16=>let h26:=f0 (L e53 h16) (L e3 h0);
let h30:=f2 (L e67 h21) (L e54 h16);
let h37:=f2 (L e69 h21) (L e55 h16);
let h15:=f1 (R e50 h26) (R e52 h37);
let h34:=f2 (L e68 h21) (L e51 h15);
let h4:=f0 (R e17 h15) (R e18 h20);
B (L e20 h4) (L e27 h6) (R e81 h34)) (fun h16=>let h7:=f0 (R e30 h17) (R e29 h16);
let h30:=f1 (L e67 h21) (L e54 h16);
B (L e31 h7) (L e82 h30) (L e64 h20))))) (fun h11=>s02 (L e43 h11) (fun h25=>let h22:=f2 (R e70 h25) (L e26 h6);
let h34:=f1 (L e68 h21) (L e71 h22);
let h38:=f2 (L e77 h25) (L e28 h6);
let h20:=f1 (L e48 h14) (R e63 h22);
let h4:=f2 (R e19 h25) (R e18 h20);
let h15:=f0 (R e51 h34) (L e17 h4);
let h29:=f0 (L e27 h6) (L e20 h4);
let h33:=f2 (L e80 h29) (L e64 h20);
let h7:=f0 (R e30 h17) (R e31 h33);
let h16:=f1 (L e29 h7) (R e56 h38);
let h26:=f2 (L e50 h15) (L e53 h16);
B (L e67 h21) (L e54 h16) (R e82 h33)) (fun h25=>let h22:=f0 (L e26 h6) (R e70 h25);
let h38:=f0 (L e28 h6) (L e77 h25);
s12 (R e56 h38) (fun h16=>let h26:=f0 (L e53 h16) (L e76 h25);
let h30:=f2 (L e67 h21) (L e54 h16);
let h37:=f2 (L e69 h21) (L e55 h16);
let h0:=f2 (R e3 h26) (R e1 h11);
let h5:=f1 (R e21 h14) (L e0 h0);
let h15:=f1 (R e50 h26) (R e52 h37);
let h18:=f0 (L e22 h5) (L e36 h9);
let h34:=f2 (L e68 h21) (L e51 h15);
let h39:=f1 (L e49 h14) (L e4 h0);
let h4:=f0 (R e17 h15) (R e19 h25);
let h23:=f0 (R e73 h39) (L e37 h9);
B (L e20 h4) (L e27 h6) (R e81 h34)) (fun h16=>let h7:=f0 (R e30 h17) (R e29 h16);
let h30:=f1 (L e67 h21) (L e54 h16);
let h33:=f2 (L e31 h7) (L e82 h30);
let h37:=f1 (L e69 h21) (L e55 h16);
let h20:=f1 (L e48 h14) (R e64 h33);
let h29:=f0 (L e27 h6) (R e80 h33);
let h31:=f0 (L e44 h11) (R e83 h33);
B (R e20 h29) (R e18 h20) (R e19 h25))))) (fun h14=>let h20:=f2 (R e62 h21) (L e48 h14);
let h22:=f0 (L e26 h6) (L e63 h20);
let h39:=f2 (L e85 h32) (L e49 h14);
let h0:=f0 (R e2 h17) (R e4 h39);
let h5:=f2 (L e0 h0) (R e21 h14);
let h11:=f1 (L e1 h0) (R e41 h12);
let h25:=f2 (L e70 h22) (L e43 h11);
let h26:=f1 (L e3 h0) (L e76 h25);
let h31:=f0 (L e44 h11) (L e23 h5);
let h33:=f1 (L e83 h31) (L e64 h20);
let h38:=f0 (L e28 h6) (L e77 h25);
let h16:=f2 (R e56 h38) (R e53 h26);
B (L e67 h21) (R e82 h33) (L e54 h16))) (fun h21=>let h20:=f2 (R e65 h36) (R e62 h21);
let h22:=f0 (L e26 h6) (L e63 h20);
let h34:=f2 (L e71 h22) (L e68 h21);
let h29:=f0 (L e27 h6) (R e81 h34);
let h33:=f1 (L e80 h29) (L e64 h20);
let h4:=f1 (R e20 h29) (R e18 h20);
let h15:=f0 (L e17 h4) (R e51 h34);
let h25:=f2 (L e70 h22) (L e19 h4);
let h26:=f1 (L e50 h15) (L e76 h25);
let h37:=f2 (L e52 h15) (L e69 h21);
let h38:=f0 (L e28 h6) (L e77 h25);
B (R e56 h38) (R e53 h26) (R e55 h37))) (fun h17=>let h12:=f1 (L e33 h8) (R e45 h17);
let h28:=f0 (L e46 h12) (L e14 h3);
let h13:=f2 (R e47 h28) (L e25 h6);
let h10:=f1 (L e32 h8) (R e39 h13);
let h11:=f0 (R e41 h12) (R e42 h13);
let h31:=f2 (L e44 h11) (L e40 h10);
let h35:=f1 (R e86 h36) (L e84 h31);
let h0:=f1 (R e1 h11) (R e2 h17);
let h2:=f0 (R e9 h10) (R e10 h19);
let h5:=f0 (L e0 h0) (R e23 h31);
let h14:=f1 (L e21 h5) (L e35 h9);
B (L e22 h5) (R e59 h35) (L e36 h9))))) (fun h32=>let h3:=f0 (R e16 h40) (R e15 h32);
let h17:=f1 (R e58 h36) (R e57 h32);
let h24:=f0 (L e6 h1) (R e74 h32);
let h23:=f1 (R e72 h24) (L e37 h9);
let h39:=f0 (L e73 h23) (L e85 h32);
let h0:=f2 (R e4 h39) (R e2 h17);
let h14:=f1 (R e49 h39) (L e35 h9);
let h20:=f2 (R e65 h36) (L e48 h14);
let h5:=f0 (R e21 h14) (L e0 h0);
let h18:=f1 (L e22 h5) (L e36 h9);
let h35:=f2 (R e86 h36) (L e59 h18);
let h31:=f1 (L e23 h5) (R e84 h35);
let h33:=f0 (L e83 h31) (L e64 h20);
let h7:=f2 (R e31 h33) (R e30 h17);
let h11:=f0 (R e44 h31) (L e1 h0);
let h12:=f2 (L e41 h11) (R e45 h17);
let h28:=f1 (L e14 h3) (L e46 h12);
let h13:=f2 (L e42 h11) (R e47 h28);
let h6:=f1 (L e13 h3) (R e25 h13);
let h8:=f0 (L e24 h6) (R e33 h12);
B (L e32 h8) (R e40 h31) (R e39 h13))))
  )
