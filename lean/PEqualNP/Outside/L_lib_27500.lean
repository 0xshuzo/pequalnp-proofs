import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27500 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 14), (0, 16), (0, 21), (0, 38), (0, 40), (1, 6), (1, 12), (1, 18), (1, 27), (2, 8), (2, 20), (2, 21), (2, 33), (3, 5), (3, 11), (3, 12), (3, 26), (3, 34), (4, 15), (4, 26), (4, 30), (5, 25), (5, 30), (6, 8), (6, 32), (6, 37), (7, 13), (7, 25), (7, 30), (7, 39), (8, 12), (8, 40), (9, 19), (9, 35), (9, 38), (10, 13), (10, 15), (10, 29), (10, 31), (11, 13), (11, 28), (11, 30), (11, 39), (12, 14), (12, 21), (13, 22), (13, 24), (14, 22), (14, 27), (14, 36), (15, 24), (15, 28), (16, 20), (16, 23), (17, 26), (17, 30), (17, 34), (18, 24), (18, 32), (18, 35), (19, 20), (19, 23), (19, 33), (20, 38), (20, 40), (21, 37), (22, 25), (22, 29), (22, 40), (23, 32), (23, 35), (24, 30), (25, 34), (26, 28), (27, 35), (28, 31), (29, 30), (30, 31), (30, 40), (31, 36), (32, 33), (33, 37), (33, 39), (34, 37), (35, 36), (36, 38)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 5) (col 30) (col v)
  have e0 : c 0 ≠ c 14 := perm_ne he22 he0
  have e1 : c 0 ≠ c 16 := perm_ne he22 he1
  have e2 : c 0 ≠ c 21 := perm_ne he22 he2
  have e3 : c 0 ≠ c 38 := perm_ne he22 he3
  have e4 : c 0 ≠ c 40 := perm_ne he22 he4
  have e5 : c 1 ≠ c 6 := perm_ne he22 he5
  have e6 : c 1 ≠ c 12 := perm_ne he22 he6
  have e7 : c 1 ≠ c 18 := perm_ne he22 he7
  have e8 : c 1 ≠ c 27 := perm_ne he22 he8
  have e9 : c 2 ≠ c 8 := perm_ne he22 he9
  have e10 : c 2 ≠ c 20 := perm_ne he22 he10
  have e11 : c 2 ≠ c 21 := perm_ne he22 he11
  have e12 : c 2 ≠ c 33 := perm_ne he22 he12
  have e13 : c 3 ≠ c 5 := perm_ne he22 he13
  have e14 : c 3 ≠ c 11 := perm_ne he22 he14
  have e15 : c 3 ≠ c 12 := perm_ne he22 he15
  have e16 : c 3 ≠ c 26 := perm_ne he22 he16
  have e17 : c 3 ≠ c 34 := perm_ne he22 he17
  have e18 : c 4 ≠ c 15 := perm_ne he22 he18
  have e19 : c 4 ≠ c 26 := perm_ne he22 he19
  have e20 : c 4 ≠ c 30 := perm_ne he22 he20
  have e21 : c 5 ≠ c 25 := perm_ne he22 he21
  have e23 : c 6 ≠ c 8 := perm_ne he22 he23
  have e24 : c 6 ≠ c 32 := perm_ne he22 he24
  have e25 : c 6 ≠ c 37 := perm_ne he22 he25
  have e26 : c 7 ≠ c 13 := perm_ne he22 he26
  have e27 : c 7 ≠ c 25 := perm_ne he22 he27
  have e28 : c 7 ≠ c 30 := perm_ne he22 he28
  have e29 : c 7 ≠ c 39 := perm_ne he22 he29
  have e30 : c 8 ≠ c 12 := perm_ne he22 he30
  have e31 : c 8 ≠ c 40 := perm_ne he22 he31
  have e32 : c 9 ≠ c 19 := perm_ne he22 he32
  have e33 : c 9 ≠ c 35 := perm_ne he22 he33
  have e34 : c 9 ≠ c 38 := perm_ne he22 he34
  have e35 : c 10 ≠ c 13 := perm_ne he22 he35
  have e36 : c 10 ≠ c 15 := perm_ne he22 he36
  have e37 : c 10 ≠ c 29 := perm_ne he22 he37
  have e38 : c 10 ≠ c 31 := perm_ne he22 he38
  have e39 : c 11 ≠ c 13 := perm_ne he22 he39
  have e40 : c 11 ≠ c 28 := perm_ne he22 he40
  have e41 : c 11 ≠ c 30 := perm_ne he22 he41
  have e42 : c 11 ≠ c 39 := perm_ne he22 he42
  have e43 : c 12 ≠ c 14 := perm_ne he22 he43
  have e44 : c 12 ≠ c 21 := perm_ne he22 he44
  have e45 : c 13 ≠ c 22 := perm_ne he22 he45
  have e46 : c 13 ≠ c 24 := perm_ne he22 he46
  have e47 : c 14 ≠ c 22 := perm_ne he22 he47
  have e48 : c 14 ≠ c 27 := perm_ne he22 he48
  have e49 : c 14 ≠ c 36 := perm_ne he22 he49
  have e50 : c 15 ≠ c 24 := perm_ne he22 he50
  have e51 : c 15 ≠ c 28 := perm_ne he22 he51
  have e52 : c 16 ≠ c 20 := perm_ne he22 he52
  have e53 : c 16 ≠ c 23 := perm_ne he22 he53
  have e54 : c 17 ≠ c 26 := perm_ne he22 he54
  have e55 : c 17 ≠ c 30 := perm_ne he22 he55
  have e56 : c 17 ≠ c 34 := perm_ne he22 he56
  have e57 : c 18 ≠ c 24 := perm_ne he22 he57
  have e58 : c 18 ≠ c 32 := perm_ne he22 he58
  have e59 : c 18 ≠ c 35 := perm_ne he22 he59
  have e60 : c 19 ≠ c 20 := perm_ne he22 he60
  have e61 : c 19 ≠ c 23 := perm_ne he22 he61
  have e62 : c 19 ≠ c 33 := perm_ne he22 he62
  have e63 : c 20 ≠ c 38 := perm_ne he22 he63
  have e64 : c 20 ≠ c 40 := perm_ne he22 he64
  have e65 : c 21 ≠ c 37 := perm_ne he22 he65
  have e66 : c 22 ≠ c 25 := perm_ne he22 he66
  have e67 : c 22 ≠ c 29 := perm_ne he22 he67
  have e68 : c 22 ≠ c 40 := perm_ne he22 he68
  have e69 : c 23 ≠ c 32 := perm_ne he22 he69
  have e70 : c 23 ≠ c 35 := perm_ne he22 he70
  have e71 : c 24 ≠ c 30 := perm_ne he22 he71
  have e72 : c 25 ≠ c 34 := perm_ne he22 he72
  have e73 : c 26 ≠ c 28 := perm_ne he22 he73
  have e74 : c 27 ≠ c 35 := perm_ne he22 he74
  have e75 : c 28 ≠ c 31 := perm_ne he22 he75
  have e76 : c 29 ≠ c 30 := perm_ne he22 he76
  have e77 : c 30 ≠ c 31 := perm_ne he22 he77
  have e78 : c 30 ≠ c 40 := perm_ne he22 he78
  have e79 : c 31 ≠ c 36 := perm_ne he22 he79
  have e80 : c 32 ≠ c 33 := perm_ne he22 he80
  have e81 : c 33 ≠ c 37 := perm_ne he22 he81
  have e82 : c 33 ≠ c 39 := perm_ne he22 he82
  have e83 : c 34 ≠ c 37 := perm_ne he22 he83
  have e84 : c 35 ≠ c 36 := perm_ne he22 he84
  have e85 : c 36 ≠ c 38 := perm_ne he22 he85
  have h5 : c 5 = 0 := perm_a _ _
  have h30 : c 30 = 1 := perm_b he22
  exact (
s12 (R e13 h5) (fun h3=>s02 (R e20 h30) (fun h4=>let h26:=f2 (L e19 h4) (L e16 h3);
let h17:=f0 (R e55 h30) (R e54 h26);
let h34:=f2 (L e56 h17) (L e17 h3);
let h25:=f1 (L e21 h5) (R e72 h34);
s02 (L e77 h30) (fun h31=>let h28:=f1 (R e75 h31) (L e73 h26);
let h15:=f2 (L e18 h4) (R e51 h28);
let h10:=f1 (R e38 h31) (R e36 h15);
let h24:=f0 (R e71 h30) (L e50 h15);
let h13:=f2 (R e46 h24) (L e35 h10);
let h7:=f0 (R e27 h25) (R e26 h13);
let h11:=f0 (L e14 h3) (R e39 h13);
let h22:=f0 (R e66 h25) (L e45 h13);
let h29:=f2 (L e67 h22) (L e37 h10);
let h40:=f2 (L e68 h22) (L e78 h30);
s02 (L e15 h3) (fun h12=>let h8:=f1 (R e30 h12) (R e31 h40);
s02 (R e23 h8) (fun h6=>let h37:=f1 (L e25 h6) (L e83 h34);
let h21:=f2 (L e44 h12) (R e65 h37);
let h2:=f0 (R e9 h8) (R e11 h21);
let h20:=f1 (L e10 h2) (R e64 h40);
let h33:=f2 (L e12 h2) (R e81 h37);
let h19:=f0 (R e60 h20) (R e62 h33);
let h32:=f1 (L e24 h6) (R e80 h33);
let h18:=f2 (R e57 h24) (R e58 h32);
let h1:=f1 (R e5 h6) (R e7 h18);
let h23:=f2 (L e61 h19) (R e69 h32);
let h16:=f0 (R e52 h20) (R e53 h23);
let h0:=f1 (R e1 h16) (R e2 h21);
let h14:=f2 (L e43 h12) (L e0 h0);
let h27:=f0 (L e8 h1) (L e48 h14);
let h35:=f1 (L e74 h27) (L e59 h18);
B (L e79 h31) (L e84 h35) (L e49 h14)) (fun h6=>let h1:=f1 (R e6 h12) (R e5 h6);
let h18:=f2 (R e57 h24) (L e7 h1);
s12 (L e43 h12) (fun h14=>let h0:=f0 (R e0 h14) (R e4 h40);
let h36:=f2 (L e79 h31) (L e49 h14);
let h38:=f1 (L e3 h0) (L e85 h36);
let h20:=f0 (R e63 h38) (R e64 h40);
let h2:=f2 (R e10 h20) (R e9 h8);
let h21:=f1 (L e2 h0) (L e11 h2);
let h37:=f0 (L e65 h21) (L e25 h6);
let h33:=f1 (R e81 h37) (L e12 h2);
let h19:=f2 (R e60 h20) (R e62 h33);
let h9:=f0 (R e34 h38) (R e32 h19);
let h32:=f0 (R e80 h33) (L e24 h6);
let h23:=f1 (R e69 h32) (L e61 h19);
B (L e33 h9) (L e70 h23) (L e59 h18)) (fun h14=>let h27:=f0 (L e8 h1) (L e48 h14);
let h35:=f1 (L e74 h27) (L e59 h18);
B (L e79 h31) (L e84 h35) (L e49 h14)))) (fun h12=>let h14:=f1 (R e47 h22) (L e43 h12);
let h0:=f0 (R e0 h14) (R e4 h40);
let h21:=f1 (L e2 h0) (L e44 h12);
let h36:=f2 (L e79 h31) (L e49 h14);
let h37:=f0 (L e65 h21) (L e83 h34);
let h38:=f1 (L e3 h0) (L e85 h36);
let h20:=f0 (R e63 h38) (R e64 h40);
let h2:=f2 (R e10 h20) (R e11 h21);
let h33:=f1 (R e81 h37) (L e12 h2);
let h19:=f2 (R e60 h20) (R e62 h33);
let h9:=f0 (R e34 h38) (R e32 h19);
let h35:=f1 (L e33 h9) (R e84 h36);
let h18:=f2 (R e57 h24) (R e59 h35);
let h23:=f0 (R e70 h35) (L e61 h19);
B (L e69 h23) (R e80 h33) (L e58 h18))) (fun h31=>s02 (R e66 h25) (fun h22=>let h29:=f2 (L e67 h22) (R e76 h30);
let h40:=f2 (L e68 h22) (L e78 h30);
s01 (R e31 h40) (fun h8=>let h12:=f2 (L e30 h8) (L e15 h3);
let h14:=f1 (R e47 h22) (L e43 h12);
let h0:=f0 (R e0 h14) (R e4 h40);
let h21:=f1 (L e2 h0) (L e44 h12);
let h2:=f2 (R e9 h8) (R e11 h21);
let h36:=f0 (L e49 h14) (L e79 h31);
let h37:=f0 (L e65 h21) (L e83 h34);
let h33:=f1 (R e81 h37) (L e12 h2);
s01 (R e6 h12) (fun h1=>let h27:=f2 (L e8 h1) (L e48 h14);
let h35:=f1 (R e84 h36) (L e74 h27);
let h18:=f2 (L e7 h1) (R e59 h35);
let h24:=f0 (R e71 h30) (L e57 h18);
let h32:=f0 (R e80 h33) (L e58 h18);
let h23:=f2 (R e69 h32) (R e70 h35);
let h16:=f1 (L e1 h0) (R e53 h23);
let h19:=f0 (R e62 h33) (R e61 h23);
B (L e60 h19) (L e52 h16) (L e10 h2)) (fun h1=>let h6:=f2 (R e23 h8) (L e5 h1);
let h32:=f0 (R e80 h33) (L e24 h6);
let h18:=f2 (R e58 h32) (L e7 h1);
let h24:=f0 (R e71 h30) (L e57 h18);
let h35:=f1 (R e84 h36) (L e59 h18);
let h23:=f2 (R e69 h32) (R e70 h35);
let h16:=f1 (L e1 h0) (R e53 h23);
let h19:=f0 (R e62 h33) (R e61 h23);
B (L e60 h19) (L e52 h16) (L e10 h2))) (fun h8=>s01 (R e37 h29) (fun h10=>s02 (L e15 h3) (fun h12=>s12 (R e6 h12) (fun h1=>s02 (L e5 h1) (fun h6=>let h37:=f1 (L e25 h6) (L e83 h34);
let h21:=f2 (L e44 h12) (R e65 h37);
let h2:=f0 (R e9 h8) (R e11 h21);
let h20:=f1 (L e10 h2) (R e64 h40);
let h33:=f2 (L e12 h2) (R e81 h37);
let h19:=f0 (R e60 h20) (R e62 h33);
let h32:=f1 (L e24 h6) (R e80 h33);
let h23:=f2 (L e61 h19) (R e69 h32);
let h16:=f0 (R e52 h20) (R e53 h23);
let h0:=f1 (R e1 h16) (R e2 h21);
let h14:=f2 (L e43 h12) (L e0 h0);
let h27:=f0 (L e8 h1) (L e48 h14);
let h35:=f1 (L e74 h27) (L e70 h23);
let h9:=f2 (R e32 h19) (R e33 h35);
let h36:=f0 (L e84 h35) (L e49 h14);
B (L e85 h36) (L e3 h0) (L e34 h9)) (fun h6=>s01 (R e64 h40) (fun h20=>let h2:=f2 (R e10 h20) (R e9 h8);
let h21:=f1 (L e44 h12) (L e11 h2);
let h0:=f0 (R e2 h21) (R e4 h40);
let h37:=f0 (L e65 h21) (L e25 h6);
let h33:=f1 (R e81 h37) (L e12 h2);
let h19:=f2 (R e60 h20) (R e62 h33);
let h32:=f0 (R e80 h33) (L e24 h6);
let h18:=f2 (R e58 h32) (L e7 h1);
let h23:=f1 (R e69 h32) (L e61 h19);
let h16:=f2 (L e1 h0) (R e53 h23);
let h24:=f0 (R e71 h30) (L e57 h18);
let h35:=f0 (L e70 h23) (L e59 h18);
let h9:=f1 (R e33 h35) (R e32 h19);
let h27:=f2 (R e74 h35) (L e8 h1);
let h14:=f1 (L e0 h0) (R e48 h27);
B (L e84 h35) (L e49 h14) (L e79 h31)) (fun h20=>s01 (L e79 h31) (fun h36=>let h38:=f2 (L e85 h36) (L e63 h20);
s12 (R e84 h36) (fun h35=>let h9:=f0 (R e33 h35) (R e34 h38);
let h19:=f2 (L e32 h9) (R e60 h20);
let h23:=f0 (R e70 h35) (L e61 h19);
let h16:=f2 (R e53 h23) (R e52 h20);
let h32:=f1 (L e69 h23) (L e24 h6);
let h33:=f0 (L e80 h32) (L e62 h19);
let h2:=f2 (R e12 h33) (R e9 h8);
let h21:=f1 (L e44 h12) (L e11 h2);
B (L e81 h33) (L e65 h21) (L e25 h6)) (fun h35=>let h18:=f0 (L e7 h1) (R e59 h35);
let h24:=f2 (L e57 h18) (R e71 h30);
let h13:=f1 (L e35 h10) (R e46 h24);
let h15:=f1 (L e18 h4) (R e50 h24);
let h27:=f0 (L e8 h1) (R e74 h35);
let h28:=f0 (L e51 h15) (L e73 h26);
let h11:=f2 (R e40 h28) (L e14 h3);
let h32:=f1 (L e58 h18) (L e24 h6);
let h23:=f0 (R e69 h32) (R e70 h35);
let h16:=f2 (R e53 h23) (R e52 h20);
let h19:=f2 (R e61 h23) (R e60 h20);
let h33:=f0 (L e80 h32) (L e62 h19);
let h2:=f2 (R e12 h33) (R e9 h8);
let h21:=f1 (L e44 h12) (L e11 h2);
B (L e81 h33) (L e65 h21) (L e25 h6))) (fun h36=>let h14:=f2 (L e43 h12) (R e49 h36);
let h27:=f0 (L e8 h1) (L e48 h14);
let h35:=f2 (L e74 h27) (R e84 h36);
let h18:=f0 (L e7 h1) (R e59 h35);
let h24:=f2 (L e57 h18) (R e71 h30);
let h13:=f1 (L e35 h10) (R e46 h24);
let h15:=f1 (L e18 h4) (R e50 h24);
let h28:=f0 (L e51 h15) (L e73 h26);
let h11:=f2 (R e40 h28) (L e14 h3);
let h32:=f1 (L e58 h18) (L e24 h6);
let h23:=f0 (R e69 h32) (R e70 h35);
let h16:=f2 (R e53 h23) (R e52 h20);
let h19:=f2 (R e61 h23) (R e60 h20);
let h33:=f0 (L e80 h32) (L e62 h19);
let h2:=f2 (R e12 h33) (R e9 h8);
let h21:=f1 (L e44 h12) (L e11 h2);
B (L e81 h33) (L e65 h21) (L e25 h6))))) (fun h1=>let h6:=f0 (R e23 h8) (L e5 h1);
let h37:=f1 (L e25 h6) (L e83 h34);
let h21:=f2 (L e44 h12) (R e65 h37);
let h2:=f0 (R e9 h8) (R e11 h21);
let h20:=f1 (L e10 h2) (R e64 h40);
let h33:=f2 (L e12 h2) (R e81 h37);
let h19:=f0 (R e60 h20) (R e62 h33);
let h32:=f1 (L e24 h6) (R e80 h33);
let h18:=f0 (R e58 h32) (L e7 h1);
let h23:=f2 (L e61 h19) (R e69 h32);
let h16:=f0 (R e52 h20) (R e53 h23);
let h0:=f1 (R e1 h16) (R e2 h21);
let h14:=f2 (L e43 h12) (L e0 h0);
let h24:=f2 (L e57 h18) (R e71 h30);
let h13:=f1 (L e35 h10) (R e46 h24);
let h15:=f1 (L e18 h4) (R e50 h24);
let h28:=f0 (L e51 h15) (L e73 h26);
let h11:=f2 (R e40 h28) (L e14 h3);
let h35:=f1 (L e59 h18) (L e70 h23);
let h9:=f2 (R e32 h19) (R e33 h35);
let h27:=f0 (R e74 h35) (L e8 h1);
let h36:=f0 (L e84 h35) (L e49 h14);
B (L e85 h36) (L e3 h0) (L e34 h9))) (fun h12=>let h14:=f1 (R e47 h22) (L e43 h12);
let h0:=f0 (R e0 h14) (R e4 h40);
let h21:=f1 (L e2 h0) (L e44 h12);
let h36:=f0 (L e49 h14) (L e79 h31);
let h37:=f0 (L e65 h21) (L e83 h34);
let h6:=f2 (R e25 h37) (R e23 h8);
s01 (R e64 h40) (fun h20=>let h2:=f2 (R e10 h20) (R e9 h8);
let h33:=f1 (R e81 h37) (L e12 h2);
let h19:=f2 (R e60 h20) (R e62 h33);
let h32:=f0 (R e80 h33) (L e24 h6);
let h23:=f1 (R e69 h32) (L e61 h19);
let h16:=f2 (L e1 h0) (R e53 h23);
let h35:=f2 (R e84 h36) (L e70 h23);
let h18:=f1 (R e58 h32) (R e59 h35);
let h1:=f0 (R e7 h18) (R e5 h6);
B (L e8 h1) (L e48 h14) (R e74 h35)) (fun h20=>let h16:=f2 (L e1 h0) (R e52 h20);
let h38:=f2 (L e3 h0) (L e63 h20);
s01 (R e34 h38) (fun h9=>let h19:=f2 (L e32 h9) (R e60 h20);
let h33:=f1 (R e81 h37) (L e62 h19);
let h32:=f0 (R e80 h33) (L e24 h6);
let h23:=f1 (R e69 h32) (L e53 h16);
let h35:=f2 (L e33 h9) (L e70 h23);
let h18:=f1 (R e58 h32) (R e59 h35);
let h1:=f0 (R e7 h18) (R e5 h6);
B (L e8 h1) (L e48 h14) (R e74 h35)) (fun h9=>let h35:=f2 (R e84 h36) (L e33 h9);
let h27:=f0 (L e48 h14) (R e74 h35);
let h1:=f1 (R e8 h27) (R e5 h6);
let h18:=f0 (L e7 h1) (R e59 h35);
let h24:=f2 (L e57 h18) (R e71 h30);
let h13:=f1 (L e35 h10) (R e46 h24);
let h15:=f1 (L e18 h4) (R e50 h24);
let h28:=f0 (L e51 h15) (L e73 h26);
let h11:=f2 (R e40 h28) (L e14 h3);
let h32:=f1 (L e58 h18) (L e24 h6);
let h23:=f0 (R e69 h32) (L e53 h16);
let h19:=f2 (R e61 h23) (L e32 h9);
B (R e81 h37) (L e80 h32) (L e62 h19))))) (fun h10=>let h13:=f2 (R e45 h22) (L e35 h10);
let h7:=f0 (R e27 h25) (R e26 h13);
let h11:=f0 (L e14 h3) (R e39 h13);
let h15:=f2 (L e18 h4) (L e36 h10);
let h24:=f0 (R e71 h30) (L e46 h13);
let h28:=f1 (L e40 h11) (L e51 h15);
s02 (L e15 h3) (fun h12=>s02 (R e23 h8) (fun h6=>let h37:=f1 (L e25 h6) (L e83 h34);
let h21:=f2 (L e44 h12) (R e65 h37);
let h2:=f0 (R e9 h8) (R e11 h21);
let h20:=f1 (L e10 h2) (R e64 h40);
let h33:=f2 (L e12 h2) (R e81 h37);
let h19:=f0 (R e60 h20) (R e62 h33);
let h32:=f1 (L e24 h6) (R e80 h33);
let h18:=f2 (R e57 h24) (R e58 h32);
let h1:=f1 (R e5 h6) (R e7 h18);
let h23:=f2 (L e61 h19) (R e69 h32);
let h16:=f0 (R e52 h20) (R e53 h23);
let h0:=f1 (R e1 h16) (R e2 h21);
let h14:=f2 (L e43 h12) (L e0 h0);
let h27:=f0 (L e8 h1) (L e48 h14);
let h35:=f1 (L e74 h27) (L e59 h18);
let h9:=f2 (R e32 h19) (R e33 h35);
let h36:=f0 (L e84 h35) (L e49 h14);
B (L e85 h36) (L e3 h0) (L e34 h9)) (fun h6=>let h1:=f1 (R e6 h12) (R e5 h6);
let h18:=f2 (R e57 h24) (L e7 h1);
s01 (L e59 h18) (fun h35=>let h27:=f2 (R e74 h35) (L e8 h1);
let h14:=f1 (L e43 h12) (R e48 h27);
B (L e84 h35) (L e49 h14) (L e79 h31)) (fun h35=>let h36:=f0 (L e84 h35) (L e79 h31);
s02 (R e9 h8) (fun h2=>let h20:=f1 (L e10 h2) (R e64 h40);
let h38:=f2 (L e85 h36) (L e63 h20);
let h9:=f0 (R e33 h35) (R e34 h38);
let h19:=f2 (L e32 h9) (R e60 h20);
let h23:=f0 (R e70 h35) (L e61 h19);
let h16:=f2 (R e53 h23) (R e52 h20);
let h32:=f1 (L e69 h23) (L e24 h6);
B (L e12 h2) (L e80 h32) (L e62 h19)) (fun h2=>let h21:=f1 (L e44 h12) (L e11 h2);
let h0:=f0 (R e2 h21) (R e4 h40);
let h37:=f0 (L e65 h21) (L e25 h6);
let h33:=f1 (R e81 h37) (L e12 h2);
let h32:=f0 (R e80 h33) (L e24 h6);
let h23:=f2 (R e69 h32) (R e70 h35);
let h16:=f1 (L e1 h0) (R e53 h23);
let h19:=f0 (R e62 h33) (R e61 h23);
B (L e60 h19) (L e52 h16) (L e10 h2))))) (fun h12=>let h14:=f1 (R e47 h22) (L e43 h12);
let h0:=f0 (R e0 h14) (R e4 h40);
let h21:=f1 (L e2 h0) (L e44 h12);
let h36:=f0 (L e49 h14) (L e79 h31);
let h37:=f0 (L e65 h21) (L e83 h34);
let h6:=f2 (R e25 h37) (R e23 h8);
s01 (R e64 h40) (fun h20=>let h2:=f2 (R e10 h20) (R e9 h8);
let h33:=f1 (R e81 h37) (L e12 h2);
let h19:=f2 (R e60 h20) (R e62 h33);
let h32:=f0 (R e80 h33) (L e24 h6);
let h23:=f1 (R e69 h32) (L e61 h19);
let h16:=f2 (L e1 h0) (R e53 h23);
let h35:=f2 (R e84 h36) (L e70 h23);
let h18:=f1 (R e57 h24) (R e59 h35);
let h1:=f0 (R e7 h18) (R e5 h6);
B (L e8 h1) (L e48 h14) (R e74 h35)) (fun h20=>let h16:=f2 (L e1 h0) (R e52 h20);
let h38:=f2 (L e3 h0) (L e63 h20);
s01 (R e5 h6) (fun h1=>let h27:=f2 (L e8 h1) (L e48 h14);
let h35:=f1 (R e84 h36) (L e74 h27);
let h9:=f0 (R e33 h35) (R e34 h38);
let h18:=f2 (L e7 h1) (R e59 h35);
let h19:=f2 (L e32 h9) (R e60 h20);
let h23:=f0 (R e70 h35) (L e53 h16);
let h32:=f1 (L e69 h23) (L e24 h6);
B (R e81 h37) (L e80 h32) (L e62 h19)) (fun h1=>let h18:=f2 (R e57 h24) (L e7 h1);
let h35:=f1 (R e84 h36) (L e59 h18);
let h9:=f0 (R e33 h35) (R e34 h38);
let h19:=f2 (L e32 h9) (R e60 h20);
let h23:=f0 (R e70 h35) (L e53 h16);
let h32:=f1 (L e69 h23) (L e24 h6);
B (R e81 h37) (L e80 h32) (L e62 h19))))))) (fun h22=>let h29:=f0 (R e76 h30) (L e67 h22);
let h10:=f1 (R e37 h29) (R e38 h31);
let h13:=f0 (L e35 h10) (R e45 h22);
let h7:=f2 (R e26 h13) (R e27 h25);
let h11:=f2 (R e39 h13) (L e14 h3);
let h15:=f2 (L e18 h4) (L e36 h10);
B (L e46 h13) (R e71 h30) (L e50 h15)))) (fun h4=>let h26:=f0 (L e16 h3) (L e19 h4);
let h17:=f2 (R e54 h26) (R e55 h30);
let h34:=f0 (L e17 h3) (L e56 h17);
s02 (L e77 h30) (fun h31=>s02 (R e76 h30) (fun h29=>s12 (R e67 h29) (fun h22=>let h25:=f2 (L e21 h5) (L e66 h22);
let h7:=f0 (R e28 h30) (R e27 h25);
let h13:=f2 (L e26 h7) (R e45 h22);
let h10:=f1 (R e37 h29) (R e35 h13);
let h11:=f0 (L e14 h3) (R e39 h13);
let h15:=f0 (L e36 h10) (L e18 h4);
B (L e50 h15) (R e71 h30) (L e46 h13)) (fun h22=>let h25:=f1 (L e21 h5) (L e66 h22);
let h40:=f0 (L e78 h30) (L e68 h22);
s12 (R e31 h40) (fun h8=>s12 (R e37 h29) (fun h10=>let h13:=f0 (L e35 h10) (R e45 h22);
let h7:=f2 (R e26 h13) (R e27 h25);
let h11:=f2 (R e39 h13) (L e14 h3);
let h15:=f0 (L e36 h10) (L e18 h4);
let h24:=f2 (L e46 h13) (R e71 h30);
let h28:=f1 (L e51 h15) (L e40 h11);
s02 (L e15 h3) (fun h12=>let h14:=f1 (L e43 h12) (R e47 h22);
let h0:=f2 (R e4 h40) (R e0 h14);
let h21:=f1 (L e44 h12) (L e2 h0);
let h36:=f2 (L e79 h31) (L e49 h14);
let h37:=f2 (L e83 h34) (L e65 h21);
let h6:=f0 (R e23 h8) (R e25 h37);
s12 (R e64 h40) (fun h20=>let h16:=f0 (R e52 h20) (L e1 h0);
let h38:=f0 (L e63 h20) (L e3 h0);
s12 (R e5 h6) (fun h1=>let h18:=f0 (L e7 h1) (R e57 h24);
let h35:=f1 (L e59 h18) (R e84 h36);
let h9:=f2 (R e34 h38) (R e33 h35);
let h19:=f0 (R e60 h20) (L e32 h9);
let h23:=f2 (L e53 h16) (R e70 h35);
let h32:=f1 (L e24 h6) (L e69 h23);
B (L e62 h19) (L e80 h32) (R e81 h37)) (fun h1=>let h27:=f0 (L e48 h14) (L e8 h1);
let h35:=f1 (L e74 h27) (R e84 h36);
let h9:=f2 (R e34 h38) (R e33 h35);
let h18:=f0 (R e59 h35) (L e7 h1);
let h19:=f0 (R e60 h20) (L e32 h9);
let h23:=f2 (L e53 h16) (R e70 h35);
let h32:=f1 (L e24 h6) (L e69 h23);
B (L e62 h19) (L e80 h32) (R e81 h37))) (fun h20=>let h2:=f0 (R e9 h8) (R e10 h20);
let h33:=f1 (L e12 h2) (R e81 h37);
let h19:=f0 (R e62 h33) (R e60 h20);
let h32:=f2 (L e24 h6) (R e80 h33);
let h23:=f1 (L e61 h19) (R e69 h32);
let h16:=f0 (R e53 h23) (L e1 h0);
let h35:=f0 (L e70 h23) (R e84 h36);
let h18:=f1 (R e59 h35) (R e57 h24);
let h1:=f2 (R e5 h6) (R e7 h18);
B (R e74 h35) (L e48 h14) (L e8 h1))) (fun h12=>s02 (R e23 h8) (fun h6=>let h1:=f1 (R e5 h6) (R e6 h12);
let h18:=f0 (L e7 h1) (R e57 h24);
s12 (L e59 h18) (fun h35=>let h36:=f2 (L e79 h31) (L e84 h35);
s02 (R e9 h8) (fun h2=>let h21:=f1 (L e11 h2) (L e44 h12);
let h0:=f2 (R e4 h40) (R e2 h21);
let h37:=f2 (L e25 h6) (L e65 h21);
let h33:=f1 (L e12 h2) (R e81 h37);
let h32:=f2 (L e24 h6) (R e80 h33);
let h23:=f0 (R e70 h35) (R e69 h32);
let h16:=f1 (R e53 h23) (L e1 h0);
let h19:=f2 (R e61 h23) (R e62 h33);
B (L e10 h2) (L e52 h16) (L e60 h19)) (fun h2=>let h20:=f1 (R e64 h40) (L e10 h2);
let h38:=f0 (L e63 h20) (L e85 h36);
let h9:=f2 (R e34 h38) (R e33 h35);
let h19:=f0 (R e60 h20) (L e32 h9);
let h23:=f2 (L e61 h19) (R e70 h35);
let h16:=f0 (R e52 h20) (R e53 h23);
let h32:=f1 (L e24 h6) (L e69 h23);
B (L e62 h19) (L e80 h32) (L e12 h2))) (fun h35=>let h27:=f0 (L e8 h1) (R e74 h35);
let h14:=f1 (R e48 h27) (L e43 h12);
B (L e79 h31) (L e49 h14) (L e84 h35))) (fun h6=>let h37:=f1 (L e83 h34) (L e25 h6);
let h21:=f0 (R e65 h37) (L e44 h12);
let h2:=f2 (R e11 h21) (R e9 h8);
let h20:=f1 (R e64 h40) (L e10 h2);
let h33:=f0 (R e81 h37) (L e12 h2);
let h19:=f2 (R e62 h33) (R e60 h20);
let h32:=f1 (R e80 h33) (L e24 h6);
let h18:=f0 (R e58 h32) (R e57 h24);
let h1:=f1 (R e7 h18) (R e5 h6);
let h23:=f0 (R e69 h32) (L e61 h19);
let h16:=f2 (R e53 h23) (R e52 h20);
let h0:=f1 (R e2 h21) (R e1 h16);
let h14:=f0 (L e0 h0) (L e43 h12);
let h27:=f2 (L e48 h14) (L e8 h1);
let h35:=f1 (L e59 h18) (L e74 h27);
let h9:=f0 (R e33 h35) (R e32 h19);
let h36:=f2 (L e49 h14) (L e84 h35);
B (L e34 h9) (L e3 h0) (L e85 h36)))) (fun h10=>s02 (L e15 h3) (fun h12=>let h14:=f1 (L e43 h12) (R e47 h22);
let h0:=f2 (R e4 h40) (R e0 h14);
let h21:=f1 (L e44 h12) (L e2 h0);
let h36:=f2 (L e79 h31) (L e49 h14);
let h37:=f2 (L e83 h34) (L e65 h21);
let h6:=f0 (R e23 h8) (R e25 h37);
s12 (R e64 h40) (fun h20=>let h16:=f0 (R e52 h20) (L e1 h0);
let h38:=f0 (L e63 h20) (L e3 h0);
s12 (R e34 h38) (fun h9=>let h35:=f0 (L e33 h9) (R e84 h36);
let h27:=f2 (R e74 h35) (L e48 h14);
let h1:=f1 (R e5 h6) (R e8 h27);
let h18:=f2 (R e59 h35) (L e7 h1);
let h24:=f0 (R e71 h30) (L e57 h18);
let h13:=f1 (R e46 h24) (L e35 h10);
let h15:=f1 (R e50 h24) (L e18 h4);
let h28:=f2 (L e73 h26) (L e51 h15);
let h11:=f0 (L e14 h3) (R e40 h28);
let h32:=f1 (L e24 h6) (L e58 h18);
let h23:=f2 (L e53 h16) (R e69 h32);
let h19:=f0 (L e32 h9) (R e61 h23);
B (L e62 h19) (L e80 h32) (R e81 h37)) (fun h9=>let h19:=f0 (R e60 h20) (L e32 h9);
let h33:=f1 (L e62 h19) (R e81 h37);
let h32:=f2 (L e24 h6) (R e80 h33);
let h23:=f1 (L e53 h16) (R e69 h32);
let h35:=f0 (L e70 h23) (L e33 h9);
let h18:=f1 (R e59 h35) (R e58 h32);
let h1:=f2 (R e5 h6) (R e7 h18);
B (R e74 h35) (L e48 h14) (L e8 h1))) (fun h20=>let h2:=f0 (R e9 h8) (R e10 h20);
let h33:=f1 (L e12 h2) (R e81 h37);
let h19:=f0 (R e62 h33) (R e60 h20);
let h32:=f2 (L e24 h6) (R e80 h33);
let h23:=f1 (L e61 h19) (R e69 h32);
let h16:=f0 (R e53 h23) (L e1 h0);
let h35:=f0 (L e70 h23) (R e84 h36);
let h18:=f1 (R e59 h35) (R e58 h32);
let h1:=f2 (R e5 h6) (R e7 h18);
B (R e74 h35) (L e48 h14) (L e8 h1))) (fun h12=>s01 (R e6 h12) (fun h1=>let h6:=f2 (L e5 h1) (R e23 h8);
let h37:=f1 (L e83 h34) (L e25 h6);
let h21:=f0 (R e65 h37) (L e44 h12);
let h2:=f2 (R e11 h21) (R e9 h8);
let h20:=f1 (R e64 h40) (L e10 h2);
let h33:=f0 (R e81 h37) (L e12 h2);
let h19:=f2 (R e62 h33) (R e60 h20);
let h32:=f1 (R e80 h33) (L e24 h6);
let h18:=f2 (L e7 h1) (R e58 h32);
let h23:=f0 (R e69 h32) (L e61 h19);
let h16:=f2 (R e53 h23) (R e52 h20);
let h0:=f1 (R e2 h21) (R e1 h16);
let h14:=f0 (L e0 h0) (L e43 h12);
let h24:=f0 (R e71 h30) (L e57 h18);
let h13:=f1 (R e46 h24) (L e35 h10);
let h15:=f1 (R e50 h24) (L e18 h4);
let h28:=f2 (L e73 h26) (L e51 h15);
let h11:=f0 (L e14 h3) (R e40 h28);
let h35:=f1 (L e70 h23) (L e59 h18);
let h9:=f0 (R e33 h35) (R e32 h19);
let h27:=f2 (L e8 h1) (R e74 h35);
let h36:=f2 (L e49 h14) (L e84 h35);
B (L e34 h9) (L e3 h0) (L e85 h36)) (fun h1=>s02 (L e5 h1) (fun h6=>s12 (R e64 h40) (fun h20=>s12 (L e79 h31) (fun h36=>let h14:=f0 (R e49 h36) (L e43 h12);
let h27:=f2 (L e48 h14) (L e8 h1);
let h35:=f0 (R e84 h36) (L e74 h27);
let h18:=f2 (R e59 h35) (L e7 h1);
let h24:=f0 (R e71 h30) (L e57 h18);
let h13:=f1 (R e46 h24) (L e35 h10);
let h15:=f1 (R e50 h24) (L e18 h4);
let h28:=f2 (L e73 h26) (L e51 h15);
let h11:=f0 (L e14 h3) (R e40 h28);
let h32:=f1 (L e24 h6) (L e58 h18);
let h23:=f2 (R e70 h35) (R e69 h32);
let h16:=f0 (R e52 h20) (R e53 h23);
let h19:=f0 (R e60 h20) (R e61 h23);
let h33:=f2 (L e62 h19) (L e80 h32);
let h2:=f0 (R e9 h8) (R e12 h33);
let h21:=f1 (L e11 h2) (L e44 h12);
B (L e25 h6) (L e65 h21) (L e81 h33)) (fun h36=>let h38:=f0 (L e63 h20) (L e85 h36);
s01 (R e84 h36) (fun h35=>let h18:=f2 (R e59 h35) (L e7 h1);
let h24:=f0 (R e71 h30) (L e57 h18);
let h13:=f1 (R e46 h24) (L e35 h10);
let h15:=f1 (R e50 h24) (L e18 h4);
let h27:=f2 (R e74 h35) (L e8 h1);
let h28:=f2 (L e73 h26) (L e51 h15);
let h11:=f0 (L e14 h3) (R e40 h28);
let h32:=f1 (L e24 h6) (L e58 h18);
let h23:=f2 (R e70 h35) (R e69 h32);
let h16:=f0 (R e52 h20) (R e53 h23);
let h19:=f0 (R e60 h20) (R e61 h23);
let h33:=f2 (L e62 h19) (L e80 h32);
let h2:=f0 (R e9 h8) (R e12 h33);
let h21:=f1 (L e11 h2) (L e44 h12);
B (L e25 h6) (L e65 h21) (L e81 h33)) (fun h35=>let h9:=f2 (R e34 h38) (R e33 h35);
let h19:=f0 (R e60 h20) (L e32 h9);
let h23:=f2 (L e61 h19) (R e70 h35);
let h16:=f0 (R e52 h20) (R e53 h23);
let h32:=f1 (L e24 h6) (L e69 h23);
let h33:=f2 (L e62 h19) (L e80 h32);
let h2:=f0 (R e9 h8) (R e12 h33);
let h21:=f1 (L e11 h2) (L e44 h12);
B (L e25 h6) (L e65 h21) (L e81 h33)))) (fun h20=>let h2:=f0 (R e9 h8) (R e10 h20);
let h21:=f1 (L e11 h2) (L e44 h12);
let h0:=f2 (R e4 h40) (R e2 h21);
let h37:=f2 (L e25 h6) (L e65 h21);
let h33:=f1 (L e12 h2) (R e81 h37);
let h19:=f0 (R e62 h33) (R e60 h20);
let h32:=f2 (L e24 h6) (R e80 h33);
let h18:=f0 (L e7 h1) (R e58 h32);
let h23:=f1 (L e61 h19) (R e69 h32);
let h16:=f0 (R e53 h23) (L e1 h0);
let h24:=f2 (L e57 h18) (R e71 h30);
let h35:=f2 (L e59 h18) (L e70 h23);
let h9:=f1 (R e32 h19) (R e33 h35);
let h27:=f0 (L e8 h1) (R e74 h35);
let h14:=f1 (R e48 h27) (L e0 h0);
B (L e79 h31) (L e49 h14) (L e84 h35))) (fun h6=>let h37:=f1 (L e83 h34) (L e25 h6);
let h21:=f0 (R e65 h37) (L e44 h12);
let h2:=f2 (R e11 h21) (R e9 h8);
let h20:=f1 (R e64 h40) (L e10 h2);
let h33:=f0 (R e81 h37) (L e12 h2);
let h19:=f2 (R e62 h33) (R e60 h20);
let h32:=f1 (R e80 h33) (L e24 h6);
let h23:=f0 (R e69 h32) (L e61 h19);
let h16:=f2 (R e53 h23) (R e52 h20);
let h0:=f1 (R e2 h21) (R e1 h16);
let h14:=f0 (L e0 h0) (L e43 h12);
let h27:=f2 (L e48 h14) (L e8 h1);
let h35:=f1 (L e70 h23) (L e74 h27);
let h9:=f0 (R e33 h35) (R e32 h19);
let h36:=f2 (L e49 h14) (L e84 h35);
B (L e34 h9) (L e3 h0) (L e85 h36)))))) (fun h8=>let h12:=f0 (L e15 h3) (L e30 h8);
let h14:=f1 (L e43 h12) (R e47 h22);
let h0:=f2 (R e4 h40) (R e0 h14);
let h21:=f1 (L e44 h12) (L e2 h0);
let h2:=f0 (R e11 h21) (R e9 h8);
let h36:=f2 (L e79 h31) (L e49 h14);
let h37:=f2 (L e83 h34) (L e65 h21);
let h33:=f1 (L e12 h2) (R e81 h37);
s12 (R e6 h12) (fun h1=>let h6:=f0 (L e5 h1) (R e23 h8);
let h32:=f2 (L e24 h6) (R e80 h33);
let h18:=f0 (L e7 h1) (R e58 h32);
let h24:=f2 (L e57 h18) (R e71 h30);
let h35:=f1 (L e59 h18) (R e84 h36);
let h23:=f0 (R e70 h35) (R e69 h32);
let h16:=f1 (R e53 h23) (L e1 h0);
let h19:=f2 (R e61 h23) (R e62 h33);
B (L e10 h2) (L e52 h16) (L e60 h19)) (fun h1=>let h27:=f0 (L e48 h14) (L e8 h1);
let h35:=f1 (L e74 h27) (R e84 h36);
let h18:=f0 (R e59 h35) (L e7 h1);
let h24:=f2 (L e57 h18) (R e71 h30);
let h32:=f2 (L e58 h18) (R e80 h33);
let h23:=f0 (R e70 h35) (R e69 h32);
let h16:=f1 (R e53 h23) (L e1 h0);
let h19:=f2 (R e61 h23) (R e62 h33);
B (L e10 h2) (L e52 h16) (L e60 h19))))) (fun h29=>let h10:=f1 (R e38 h31) (R e37 h29);
let h15:=f0 (L e36 h10) (L e18 h4);
let h24:=f2 (L e50 h15) (R e71 h30);
let h13:=f0 (L e35 h10) (R e46 h24);
let h7:=f2 (R e26 h13) (R e28 h30);
let h11:=f2 (R e39 h13) (L e14 h3);
let h22:=f1 (L e45 h13) (R e67 h29);
B (L e21 h5) (L e66 h22) (L e27 h7))) (fun h31=>let h28:=f1 (L e73 h26) (R e75 h31);
let h15:=f0 (R e51 h28) (L e18 h4);
let h10:=f1 (R e36 h15) (R e38 h31);
let h24:=f2 (L e50 h15) (R e71 h30);
let h13:=f0 (L e35 h10) (R e46 h24);
let h7:=f2 (R e26 h13) (R e28 h30);
let h11:=f2 (R e39 h13) (L e14 h3);
let h25:=f1 (L e21 h5) (L e27 h7);
let h22:=f2 (L e45 h13) (R e66 h25);
let h29:=f0 (L e37 h10) (L e67 h22);
let h40:=f0 (L e78 h30) (L e68 h22);
s02 (L e15 h3) (fun h12=>let h14:=f1 (L e43 h12) (R e47 h22);
let h0:=f2 (R e4 h40) (R e0 h14);
let h21:=f1 (L e44 h12) (L e2 h0);
let h36:=f0 (L e49 h14) (L e79 h31);
let h37:=f2 (L e83 h34) (L e65 h21);
let h38:=f1 (L e85 h36) (L e3 h0);
let h20:=f2 (R e64 h40) (R e63 h38);
let h2:=f0 (R e11 h21) (R e10 h20);
let h33:=f1 (L e12 h2) (R e81 h37);
let h19:=f0 (R e62 h33) (R e60 h20);
let h9:=f2 (R e32 h19) (R e34 h38);
let h35:=f1 (R e84 h36) (L e33 h9);
let h18:=f0 (R e59 h35) (R e57 h24);
let h23:=f2 (L e61 h19) (R e70 h35);
B (L e58 h18) (R e80 h33) (L e69 h23)) (fun h12=>let h8:=f1 (R e31 h40) (R e30 h12);
s02 (R e23 h8) (fun h6=>let h1:=f1 (R e5 h6) (R e6 h12);
let h18:=f0 (L e7 h1) (R e57 h24);
s01 (L e43 h12) (fun h14=>let h27:=f2 (L e48 h14) (L e8 h1);
let h35:=f1 (L e59 h18) (L e74 h27);
B (L e49 h14) (L e84 h35) (L e79 h31)) (fun h14=>let h0:=f2 (R e4 h40) (R e0 h14);
let h36:=f0 (L e49 h14) (L e79 h31);
let h38:=f1 (L e85 h36) (L e3 h0);
let h20:=f2 (R e64 h40) (R e63 h38);
let h2:=f0 (R e9 h8) (R e10 h20);
let h21:=f1 (L e11 h2) (L e2 h0);
let h37:=f2 (L e25 h6) (L e65 h21);
let h33:=f1 (L e12 h2) (R e81 h37);
let h19:=f0 (R e62 h33) (R e60 h20);
let h9:=f2 (R e32 h19) (R e34 h38);
let h32:=f2 (L e24 h6) (R e80 h33);
let h23:=f1 (L e61 h19) (R e69 h32);
B (L e59 h18) (L e70 h23) (L e33 h9))) (fun h6=>let h37:=f1 (L e83 h34) (L e25 h6);
let h21:=f0 (R e65 h37) (L e44 h12);
let h2:=f2 (R e11 h21) (R e9 h8);
let h20:=f1 (R e64 h40) (L e10 h2);
let h33:=f0 (R e81 h37) (L e12 h2);
let h19:=f2 (R e62 h33) (R e60 h20);
let h32:=f1 (R e80 h33) (L e24 h6);
let h18:=f0 (R e58 h32) (R e57 h24);
let h1:=f1 (R e7 h18) (R e5 h6);
let h23:=f0 (R e69 h32) (L e61 h19);
let h16:=f2 (R e53 h23) (R e52 h20);
let h0:=f1 (R e2 h21) (R e1 h16);
let h14:=f0 (L e0 h0) (L e43 h12);
let h27:=f2 (L e48 h14) (L e8 h1);
let h35:=f1 (L e59 h18) (L e74 h27);
B (L e49 h14) (L e84 h35) (L e79 h31)))))) (fun h3=>let h11:=f0 (R e41 h30) (L e14 h3);
s02 (L e77 h30) (fun h31=>s12 (R e38 h31) (fun h10=>let h13:=f2 (L e39 h11) (L e35 h10);
let h7:=f0 (R e28 h30) (R e26 h13);
let h24:=f0 (R e71 h30) (L e46 h13);
let h15:=f2 (R e50 h24) (L e36 h10);
let h4:=f0 (R e20 h30) (R e18 h15);
let h26:=f1 (L e19 h4) (L e16 h3);
B (L e40 h11) (L e73 h26) (L e51 h15)) (fun h10=>let h13:=f1 (L e39 h11) (L e35 h10);
let h29:=f0 (R e76 h30) (L e37 h10);
let h22:=f2 (R e67 h29) (L e45 h13);
let h25:=f1 (L e21 h5) (L e66 h22);
let h34:=f0 (L e72 h25) (L e17 h3);
let h17:=f2 (R e56 h34) (R e55 h30);
let h40:=f0 (L e78 h30) (L e68 h22);
s12 (R e31 h40) (fun h8=>let h12:=f0 (L e30 h8) (L e15 h3);
let h14:=f1 (L e43 h12) (R e47 h22);
let h0:=f2 (R e4 h40) (R e0 h14);
let h21:=f1 (L e44 h12) (L e2 h0);
let h36:=f2 (L e79 h31) (L e49 h14);
let h37:=f2 (L e83 h34) (L e65 h21);
let h6:=f0 (R e23 h8) (R e25 h37);
s01 (R e81 h37) (fun h33=>let h2:=f2 (R e12 h33) (R e9 h8);
let h20:=f1 (R e64 h40) (L e10 h2);
let h16:=f0 (R e52 h20) (L e1 h0);
let h19:=f2 (R e62 h33) (R e60 h20);
let h23:=f1 (L e53 h16) (L e61 h19);
let h32:=f2 (L e24 h6) (L e69 h23);
let h35:=f0 (L e70 h23) (R e84 h36);
let h9:=f1 (R e33 h35) (R e32 h19);
let h18:=f1 (R e59 h35) (R e58 h32);
let h1:=f2 (R e5 h6) (R e7 h18);
B (R e74 h35) (L e48 h14) (L e8 h1)) (fun h33=>let h32:=f2 (L e24 h6) (R e80 h33);
let h39:=f2 (L e42 h11) (L e82 h33);
let h7:=f0 (R e26 h13) (R e29 h39);
s12 (R e5 h6) (fun h1=>let h18:=f0 (L e7 h1) (R e58 h32);
let h24:=f2 (L e57 h18) (L e46 h13);
let h35:=f1 (L e59 h18) (R e84 h36);
let h23:=f0 (R e70 h35) (R e69 h32);
let h16:=f1 (R e53 h23) (L e1 h0);
let h19:=f2 (R e61 h23) (R e62 h33);
B (R e64 h40) (L e52 h16) (L e60 h19)) (fun h1=>let h27:=f0 (L e48 h14) (L e8 h1);
let h35:=f1 (L e74 h27) (R e84 h36);
let h18:=f0 (R e59 h35) (L e7 h1);
let h23:=f0 (R e70 h35) (R e69 h32);
let h16:=f1 (R e53 h23) (L e1 h0);
let h19:=f2 (R e61 h23) (R e62 h33);
B (R e64 h40) (L e52 h16) (L e60 h19)))) (fun h8=>s01 (L e15 h3) (fun h12=>let h14:=f1 (L e43 h12) (R e47 h22);
let h0:=f2 (R e4 h40) (R e0 h14);
let h21:=f1 (L e44 h12) (L e2 h0);
let h2:=f0 (R e11 h21) (R e9 h8);
let h36:=f2 (L e79 h31) (L e49 h14);
let h37:=f2 (L e83 h34) (L e65 h21);
let h33:=f1 (L e12 h2) (R e81 h37);
let h39:=f2 (L e42 h11) (L e82 h33);
let h7:=f0 (R e26 h13) (R e29 h39);
s12 (R e6 h12) (fun h1=>let h6:=f0 (L e5 h1) (R e23 h8);
let h32:=f2 (L e24 h6) (R e80 h33);
let h18:=f0 (L e7 h1) (R e58 h32);
let h24:=f2 (L e57 h18) (L e46 h13);
let h35:=f1 (L e59 h18) (R e84 h36);
let h23:=f0 (R e70 h35) (R e69 h32);
let h16:=f1 (R e53 h23) (L e1 h0);
let h19:=f2 (R e61 h23) (R e62 h33);
B (L e10 h2) (L e52 h16) (L e60 h19)) (fun h1=>let h27:=f0 (L e48 h14) (L e8 h1);
let h35:=f1 (L e74 h27) (R e84 h36);
let h18:=f0 (R e59 h35) (L e7 h1);
let h24:=f2 (L e57 h18) (L e46 h13);
let h32:=f2 (L e58 h18) (R e80 h33);
let h23:=f0 (R e70 h35) (R e69 h32);
let h16:=f1 (R e53 h23) (L e1 h0);
let h19:=f2 (R e61 h23) (R e62 h33);
B (L e10 h2) (L e52 h16) (L e60 h19))) (fun h12=>let h14:=f0 (L e43 h12) (R e47 h22);
s02 (R e6 h12) (fun h1=>let h6:=f1 (L e5 h1) (R e23 h8);
let h37:=f2 (L e83 h34) (L e25 h6);
let h21:=f0 (L e44 h12) (R e65 h37);
let h2:=f1 (R e11 h21) (R e9 h8);
let h20:=f2 (R e64 h40) (L e10 h2);
let h33:=f0 (L e12 h2) (R e81 h37);
let h19:=f1 (R e62 h33) (R e60 h20);
let h32:=f2 (R e80 h33) (L e24 h6);
let h18:=f1 (L e7 h1) (R e58 h32);
let h23:=f0 (L e61 h19) (R e69 h32);
let h16:=f1 (R e53 h23) (R e52 h20);
let h0:=f2 (R e0 h14) (R e1 h16);
let h35:=f2 (L e70 h23) (L e59 h18);
let h9:=f0 (R e32 h19) (R e33 h35);
let h27:=f1 (L e8 h1) (R e74 h35);
let h36:=f1 (L e49 h14) (L e84 h35);
B (L e34 h9) (L e85 h36) (L e3 h0)) (fun h1=>let h27:=f1 (L e48 h14) (L e8 h1);
s01 (R e9 h8) (fun h2=>let h21:=f2 (L e11 h2) (L e44 h12);
let h0:=f1 (R e0 h14) (R e2 h21);
let h37:=f1 (L e83 h34) (L e65 h21);
let h6:=f0 (R e25 h37) (L e5 h1);
let h33:=f2 (L e12 h2) (R e81 h37);
let h32:=f1 (L e24 h6) (R e80 h33);
let h18:=f0 (R e58 h32) (L e7 h1);
let h24:=f2 (L e57 h18) (L e46 h13);
let h35:=f2 (L e59 h18) (L e74 h27);
let h23:=f0 (R e69 h32) (R e70 h35);
let h16:=f2 (R e53 h23) (L e1 h0);
let h19:=f1 (R e61 h23) (R e62 h33);
B (L e10 h2) (L e60 h19) (L e52 h16)) (fun h2=>let h20:=f2 (R e64 h40) (L e10 h2);
s02 (L e12 h2) (fun h33=>let h19:=f1 (R e62 h33) (R e60 h20);
s02 (R e32 h19) (fun h9=>let h35:=f2 (L e33 h9) (L e74 h27);
let h23:=f0 (L e61 h19) (R e70 h35);
let h16:=f1 (R e53 h23) (R e52 h20);
let h0:=f2 (R e0 h14) (R e1 h16);
let h21:=f0 (L e11 h2) (L e2 h0);
let h36:=f1 (L e49 h14) (L e84 h35);
B (L e34 h9) (L e85 h36) (L e3 h0)) (fun h9=>let h35:=f0 (L e74 h27) (L e33 h9);
let h18:=f1 (R e59 h35) (L e7 h1);
let h23:=f2 (R e70 h35) (L e61 h19);
B (R e80 h33) (L e58 h18) (L e69 h23))) (fun h33=>let h37:=f1 (L e83 h34) (L e81 h33);
let h6:=f0 (R e25 h37) (L e5 h1);
let h32:=f1 (L e24 h6) (R e80 h33);
let h18:=f0 (R e58 h32) (L e7 h1);
let h24:=f2 (L e57 h18) (L e46 h13);
let h35:=f2 (L e59 h18) (L e74 h27);
let h23:=f0 (R e69 h32) (R e70 h35);
let h16:=f1 (R e53 h23) (R e52 h20);
let h0:=f2 (R e0 h14) (R e1 h16);
let h19:=f1 (R e61 h23) (R e60 h20);
let h9:=f0 (R e32 h19) (R e33 h35);
let h21:=f0 (L e11 h2) (L e2 h0);
let h36:=f1 (L e49 h14) (L e84 h35);
B (L e34 h9) (L e85 h36) (L e3 h0)))))))) (fun h31=>let h28:=f1 (L e40 h11) (R e75 h31);
let h26:=f0 (R e73 h28) (L e16 h3);
let h4:=f2 (R e19 h26) (R e20 h30);
let h15:=f0 (R e51 h28) (L e18 h4);
let h10:=f1 (R e36 h15) (R e38 h31);
let h13:=f2 (L e39 h11) (L e35 h10);
B (L e50 h15) (R e71 h30) (L e46 h13)))
  )
