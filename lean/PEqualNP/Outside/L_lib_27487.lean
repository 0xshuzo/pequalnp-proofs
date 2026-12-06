import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27487 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 5), (0, 25), (0, 29), (0, 36), (1, 35), (1, 37), (2, 22), (2, 37), (3, 6), (3, 19), (3, 23), (3, 27), (3, 29), (4, 5), (4, 6), (4, 8), (4, 15), (4, 32), (5, 9), (5, 20), (5, 22), (5, 34), (6, 10), (6, 21), (6, 25), (7, 23), (7, 28), (7, 29), (7, 36), (8, 33), (8, 36), (9, 26), (9, 37), (10, 15), (10, 29), (10, 34), (11, 12), (11, 14), (11, 21), (11, 30), (12, 23), (12, 36), (13, 16), (13, 24), (13, 36), (14, 33), (14, 36), (15, 31), (15, 33), (15, 38), (16, 28), (16, 31), (16, 39), (17, 29), (17, 34), (17, 36), (18, 22), (18, 26), (18, 37), (19, 20), (19, 21), (19, 24), (19, 25), (20, 35), (20, 37), (21, 23), (21, 28), (22, 27), (22, 35), (23, 35), (23, 39), (24, 26), (24, 28), (25, 32), (26, 35), (28, 30), (30, 31), (30, 33), (31, 34), (32, 36), (32, 38), (34, 38), (34, 39), (36, 39)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 32) (col 36) (col v)
  have e0 : c 0 ≠ c 1 := perm_ne he81 he0
  have e1 : c 0 ≠ c 2 := perm_ne he81 he1
  have e2 : c 0 ≠ c 5 := perm_ne he81 he2
  have e3 : c 0 ≠ c 25 := perm_ne he81 he3
  have e4 : c 0 ≠ c 29 := perm_ne he81 he4
  have e5 : c 0 ≠ c 36 := perm_ne he81 he5
  have e6 : c 1 ≠ c 35 := perm_ne he81 he6
  have e7 : c 1 ≠ c 37 := perm_ne he81 he7
  have e8 : c 2 ≠ c 22 := perm_ne he81 he8
  have e9 : c 2 ≠ c 37 := perm_ne he81 he9
  have e10 : c 3 ≠ c 6 := perm_ne he81 he10
  have e11 : c 3 ≠ c 19 := perm_ne he81 he11
  have e12 : c 3 ≠ c 23 := perm_ne he81 he12
  have e13 : c 3 ≠ c 27 := perm_ne he81 he13
  have e14 : c 3 ≠ c 29 := perm_ne he81 he14
  have e15 : c 4 ≠ c 5 := perm_ne he81 he15
  have e16 : c 4 ≠ c 6 := perm_ne he81 he16
  have e17 : c 4 ≠ c 8 := perm_ne he81 he17
  have e18 : c 4 ≠ c 15 := perm_ne he81 he18
  have e19 : c 4 ≠ c 32 := perm_ne he81 he19
  have e20 : c 5 ≠ c 9 := perm_ne he81 he20
  have e21 : c 5 ≠ c 20 := perm_ne he81 he21
  have e22 : c 5 ≠ c 22 := perm_ne he81 he22
  have e23 : c 5 ≠ c 34 := perm_ne he81 he23
  have e24 : c 6 ≠ c 10 := perm_ne he81 he24
  have e25 : c 6 ≠ c 21 := perm_ne he81 he25
  have e26 : c 6 ≠ c 25 := perm_ne he81 he26
  have e27 : c 7 ≠ c 23 := perm_ne he81 he27
  have e28 : c 7 ≠ c 28 := perm_ne he81 he28
  have e29 : c 7 ≠ c 29 := perm_ne he81 he29
  have e30 : c 7 ≠ c 36 := perm_ne he81 he30
  have e31 : c 8 ≠ c 33 := perm_ne he81 he31
  have e32 : c 8 ≠ c 36 := perm_ne he81 he32
  have e33 : c 9 ≠ c 26 := perm_ne he81 he33
  have e34 : c 9 ≠ c 37 := perm_ne he81 he34
  have e35 : c 10 ≠ c 15 := perm_ne he81 he35
  have e36 : c 10 ≠ c 29 := perm_ne he81 he36
  have e37 : c 10 ≠ c 34 := perm_ne he81 he37
  have e38 : c 11 ≠ c 12 := perm_ne he81 he38
  have e39 : c 11 ≠ c 14 := perm_ne he81 he39
  have e40 : c 11 ≠ c 21 := perm_ne he81 he40
  have e41 : c 11 ≠ c 30 := perm_ne he81 he41
  have e42 : c 12 ≠ c 23 := perm_ne he81 he42
  have e43 : c 12 ≠ c 36 := perm_ne he81 he43
  have e44 : c 13 ≠ c 16 := perm_ne he81 he44
  have e45 : c 13 ≠ c 24 := perm_ne he81 he45
  have e46 : c 13 ≠ c 36 := perm_ne he81 he46
  have e47 : c 14 ≠ c 33 := perm_ne he81 he47
  have e48 : c 14 ≠ c 36 := perm_ne he81 he48
  have e49 : c 15 ≠ c 31 := perm_ne he81 he49
  have e50 : c 15 ≠ c 33 := perm_ne he81 he50
  have e51 : c 15 ≠ c 38 := perm_ne he81 he51
  have e52 : c 16 ≠ c 28 := perm_ne he81 he52
  have e53 : c 16 ≠ c 31 := perm_ne he81 he53
  have e54 : c 16 ≠ c 39 := perm_ne he81 he54
  have e55 : c 17 ≠ c 29 := perm_ne he81 he55
  have e56 : c 17 ≠ c 34 := perm_ne he81 he56
  have e57 : c 17 ≠ c 36 := perm_ne he81 he57
  have e58 : c 18 ≠ c 22 := perm_ne he81 he58
  have e59 : c 18 ≠ c 26 := perm_ne he81 he59
  have e60 : c 18 ≠ c 37 := perm_ne he81 he60
  have e61 : c 19 ≠ c 20 := perm_ne he81 he61
  have e62 : c 19 ≠ c 21 := perm_ne he81 he62
  have e63 : c 19 ≠ c 24 := perm_ne he81 he63
  have e64 : c 19 ≠ c 25 := perm_ne he81 he64
  have e65 : c 20 ≠ c 35 := perm_ne he81 he65
  have e66 : c 20 ≠ c 37 := perm_ne he81 he66
  have e67 : c 21 ≠ c 23 := perm_ne he81 he67
  have e68 : c 21 ≠ c 28 := perm_ne he81 he68
  have e69 : c 22 ≠ c 27 := perm_ne he81 he69
  have e70 : c 22 ≠ c 35 := perm_ne he81 he70
  have e71 : c 23 ≠ c 35 := perm_ne he81 he71
  have e72 : c 23 ≠ c 39 := perm_ne he81 he72
  have e73 : c 24 ≠ c 26 := perm_ne he81 he73
  have e74 : c 24 ≠ c 28 := perm_ne he81 he74
  have e75 : c 25 ≠ c 32 := perm_ne he81 he75
  have e76 : c 26 ≠ c 35 := perm_ne he81 he76
  have e77 : c 28 ≠ c 30 := perm_ne he81 he77
  have e78 : c 30 ≠ c 31 := perm_ne he81 he78
  have e79 : c 30 ≠ c 33 := perm_ne he81 he79
  have e80 : c 31 ≠ c 34 := perm_ne he81 he80
  have e82 : c 32 ≠ c 38 := perm_ne he81 he82
  have e83 : c 34 ≠ c 38 := perm_ne he81 he83
  have e84 : c 34 ≠ c 39 := perm_ne he81 he84
  have e85 : c 36 ≠ c 39 := perm_ne he81 he85
  have h32 : c 32 = 0 := perm_a _ _
  have h36 : c 36 = 1 := perm_b he81
  exact (
s02 (R e5 h36) (fun h0=>s12 (R e19 h32) (fun h4=>let h5:=f2 (L e2 h0) (L e15 h4);
s02 (L e18 h4) (fun h15=>s12 (R e35 h15) (fun h10=>let h29:=f2 (L e4 h0) (L e36 h10);
let h7:=f0 (R e30 h36) (R e29 h29);
let h17:=f0 (R e57 h36) (R e55 h29);
B (L e56 h17) (L e37 h10) (L e23 h5)) (fun h10=>let h6:=f0 (L e16 h4) (R e24 h10);
let h29:=f1 (L e4 h0) (L e36 h10);
let h3:=f2 (R e10 h6) (R e14 h29);
s12 (L e25 h6) (fun h21=>let h19:=f0 (R e62 h21) (L e11 h3);
let h20:=f1 (L e61 h19) (L e21 h5);
let h23:=f0 (L e67 h21) (L e12 h3);
let h7:=f2 (R e27 h23) (R e29 h29);
let h12:=f2 (R e42 h23) (R e43 h36);
let h11:=f0 (R e40 h21) (R e38 h12);
let h14:=f2 (L e39 h11) (R e48 h36);
let h28:=f0 (L e68 h21) (L e28 h7);
let h33:=f1 (L e50 h15) (L e47 h14);
let h30:=f2 (L e41 h11) (R e79 h33);
let h31:=f1 (L e49 h15) (L e78 h30);
let h16:=f2 (R e52 h28) (R e53 h31);
B (L e72 h23) (L e85 h36) (L e54 h16)) (fun h21=>s02 (L e85 h36) (fun h39=>let h23:=f1 (R e72 h39) (L e12 h3);
let h34:=f1 (R e84 h39) (L e23 h5);
let h31:=f2 (L e49 h15) (R e80 h34);
let h16:=f1 (R e54 h39) (R e53 h31);
let h28:=f0 (L e52 h16) (L e68 h21);
let h7:=f2 (R e28 h28) (R e27 h23);
let h30:=f1 (L e77 h28) (R e78 h31);
let h11:=f0 (R e41 h30) (R e40 h21);
let h12:=f2 (L e38 h11) (R e42 h23);
let h14:=f2 (L e39 h11) (R e48 h36);
B (L e50 h15) (L e79 h30) (L e47 h14)) (fun h39=>s01 (R e54 h39) (fun h16=>let h13:=f2 (R e44 h16) (R e46 h36);
let h28:=f1 (L e52 h16) (L e68 h21);
let h24:=f0 (R e74 h28) (L e45 h13);
let h19:=f1 (R e63 h24) (L e11 h3);
let h20:=f0 (L e61 h19) (L e21 h5);
let h25:=f2 (L e3 h0) (L e64 h19);
s12 (L e0 h0) (fun h1=>let h35:=f2 (L e65 h20) (L e6 h1);
let h26:=f1 (L e73 h24) (R e76 h35);
let h9:=f0 (R e33 h26) (L e20 h5);
let h37:=f2 (L e34 h9) (L e7 h1);
let h2:=f1 (L e1 h0) (R e9 h37);
let h18:=f0 (R e59 h26) (R e60 h37);
B (L e58 h18) (L e8 h2) (L e22 h5)) (fun h1=>let h35:=f1 (L e65 h20) (L e6 h1);
let h22:=f0 (R e70 h35) (L e22 h5);
let h23:=f0 (R e71 h35) (L e12 h3);
let h7:=f2 (R e27 h23) (R e28 h28);
let h12:=f2 (R e42 h23) (R e43 h36);
let h26:=f2 (L e73 h24) (R e76 h35);
let h18:=f1 (R e58 h22) (R e59 h26);
B (L e66 h20) (L e60 h18) (L e7 h1))) (fun h16=>let h28:=f0 (L e52 h16) (L e68 h21);
let h7:=f2 (R e28 h28) (R e29 h29);
let h31:=f2 (L e49 h15) (L e53 h16);
let h30:=f1 (L e77 h28) (R e78 h31);
let h11:=f0 (R e41 h30) (R e40 h21);
let h12:=f2 (L e38 h11) (R e43 h36);
let h14:=f2 (L e39 h11) (R e48 h36);
B (L e50 h15) (L e79 h30) (L e47 h14)))))) (fun h15=>let h38:=f1 (L e82 h32) (L e51 h15);
let h34:=f0 (R e83 h38) (L e23 h5);
let h10:=f1 (R e37 h34) (R e35 h15);
let h17:=f2 (R e56 h34) (R e57 h36);
B (L e4 h0) (L e36 h10) (L e55 h17))) (fun h4=>let h5:=f1 (L e2 h0) (L e15 h4);
let h8:=f0 (R e32 h36) (L e17 h4);
s02 (R e57 h36) (fun h17=>let h34:=f2 (L e56 h17) (L e23 h5);
let h38:=f1 (L e82 h32) (L e83 h34);
let h15:=f0 (R e51 h38) (L e18 h4);
let h10:=f1 (R e35 h15) (R e37 h34);
let h6:=f0 (R e24 h10) (L e16 h4);
let h29:=f2 (L e4 h0) (L e36 h10);
let h3:=f1 (R e10 h6) (R e14 h29);
let h7:=f0 (R e30 h36) (R e29 h29);
let h23:=f2 (L e27 h7) (L e12 h3);
let h12:=f0 (R e43 h36) (R e42 h23);
let h21:=f1 (L e25 h6) (R e67 h23);
let h11:=f2 (R e38 h12) (R e40 h21);
let h14:=f0 (R e48 h36) (L e39 h11);
let h28:=f2 (L e28 h7) (L e68 h21);
let h31:=f1 (L e49 h15) (R e80 h34);
let h16:=f0 (R e53 h31) (R e52 h28);
B (L e54 h16) (L e85 h36) (L e72 h23)) (fun h17=>let h29:=f1 (L e4 h0) (L e55 h17);
let h34:=f0 (L e23 h5) (L e56 h17);
let h10:=f2 (R e37 h34) (R e36 h29);
let h39:=f2 (L e84 h34) (L e85 h36);
s02 (R e14 h29) (fun h3=>let h6:=f1 (L e10 h3) (L e16 h4);
let h23:=f1 (L e12 h3) (R e72 h39);
let h25:=f2 (L e3 h0) (L e26 h6);
let h19:=f1 (L e11 h3) (R e64 h25);
s02 (L e21 h5) (fun h20=>let h35:=f2 (L e65 h20) (L e71 h23);
let h1:=f1 (L e0 h0) (R e6 h35);
let h22:=f0 (L e22 h5) (R e70 h35);
let h37:=f2 (L e66 h20) (L e7 h1);
let h2:=f1 (L e1 h0) (R e9 h37);
let h9:=f0 (L e20 h5) (R e34 h37);
let h18:=f1 (R e58 h22) (R e60 h37);
B (L e33 h9) (L e59 h18) (R e76 h35)) (fun h20=>let h35:=f0 (L e71 h23) (L e65 h20);
let h22:=f2 (R e70 h35) (L e22 h5);
let h2:=f1 (L e1 h0) (R e8 h22);
let h27:=f1 (L e13 h3) (L e69 h22);
let h37:=f0 (L e9 h2) (L e66 h20);
let h9:=f2 (R e34 h37) (L e20 h5);
let h18:=f1 (R e60 h37) (R e58 h22);
B (R e76 h35) (L e59 h18) (L e33 h9))) (fun h3=>s01 (L e18 h4) (fun h15=>s12 (L e3 h0) (fun h25=>let h6:=f0 (R e26 h25) (L e10 h3);
let h19:=f0 (R e64 h25) (L e11 h3);
let h20:=f2 (L e61 h19) (L e21 h5);
s01 (L e12 h3) (fun h23=>let h7:=f2 (R e27 h23) (R e29 h29);
let h12:=f2 (R e42 h23) (R e43 h36);
let h35:=f1 (L e71 h23) (L e65 h20);
let h1:=f2 (L e0 h0) (R e6 h35);
s02 (R e46 h36) (fun h13=>let h16:=f1 (L e44 h13) (R e54 h39);
let h28:=f0 (L e52 h16) (L e28 h7);
let h31:=f2 (L e49 h15) (L e53 h16);
let h30:=f1 (L e77 h28) (R e78 h31);
let h11:=f0 (R e41 h30) (R e38 h12);
let h14:=f2 (L e39 h11) (R e48 h36);
B (L e31 h8) (L e79 h30) (L e47 h14)) (fun h13=>let h24:=f1 (L e63 h19) (L e45 h13);
let h28:=f0 (L e74 h24) (L e28 h7);
let h16:=f1 (R e52 h28) (L e44 h13);
let h31:=f2 (L e49 h15) (L e53 h16);
let h30:=f1 (L e77 h28) (R e78 h31);
let h11:=f0 (R e41 h30) (R e38 h12);
let h14:=f2 (L e39 h11) (R e48 h36);
B (L e31 h8) (L e79 h30) (L e47 h14))) (fun h23=>let h21:=f2 (L e25 h6) (R e67 h23);
let h35:=f0 (L e71 h23) (L e65 h20);
let h22:=f2 (R e70 h35) (L e22 h5);
let h2:=f1 (L e1 h0) (R e8 h22);
let h37:=f0 (L e9 h2) (L e66 h20);
let h9:=f2 (R e34 h37) (L e20 h5);
let h18:=f1 (R e60 h37) (R e58 h22);
B (R e76 h35) (L e59 h18) (L e33 h9))) (fun h25=>s12 (L e1 h0) (fun h2=>s02 (L e20 h5) (fun h9=>let h37:=f2 (L e34 h9) (L e9 h2);
let h1:=f1 (L e0 h0) (R e7 h37);
let h20:=f0 (L e21 h5) (R e66 h37);
let h19:=f1 (R e61 h20) (L e11 h3);
let h35:=f2 (L e65 h20) (L e6 h1);
let h22:=f0 (L e8 h2) (R e70 h35);
let h18:=f1 (R e58 h22) (R e60 h37);
B (L e33 h9) (L e59 h18) (R e76 h35)) (fun h9=>let h37:=f0 (L e9 h2) (L e34 h9);
let h20:=f2 (R e66 h37) (L e21 h5);
s01 (L e12 h3) (fun h23=>let h7:=f2 (R e27 h23) (R e29 h29);
let h12:=f2 (R e42 h23) (R e43 h36);
let h35:=f1 (L e71 h23) (L e65 h20);
let h1:=f2 (L e0 h0) (R e6 h35);
let h26:=f0 (R e76 h35) (L e33 h9);
s02 (R e46 h36) (fun h13=>let h16:=f1 (L e44 h13) (R e54 h39);
let h28:=f0 (L e52 h16) (L e28 h7);
let h31:=f2 (L e49 h15) (L e53 h16);
let h30:=f1 (L e77 h28) (R e78 h31);
let h11:=f0 (R e41 h30) (R e38 h12);
let h14:=f2 (L e39 h11) (R e48 h36);
B (L e31 h8) (L e79 h30) (L e47 h14)) (fun h13=>let h24:=f1 (R e73 h26) (L e45 h13);
let h19:=f0 (R e63 h24) (L e11 h3);
let h28:=f0 (L e74 h24) (L e28 h7);
let h16:=f1 (R e52 h28) (L e44 h13);
let h31:=f2 (L e49 h15) (L e53 h16);
let h30:=f1 (L e77 h28) (R e78 h31);
let h11:=f0 (R e41 h30) (R e38 h12);
let h14:=f2 (L e39 h11) (R e48 h36);
B (L e31 h8) (L e79 h30) (L e47 h14))) (fun h23=>let h35:=f0 (L e71 h23) (L e65 h20);
let h22:=f2 (R e70 h35) (L e8 h2);
let h18:=f1 (R e60 h37) (R e58 h22);
B (R e76 h35) (L e59 h18) (L e33 h9)))) (fun h2=>let h22:=f0 (L e22 h5) (L e8 h2);
let h27:=f1 (L e69 h22) (L e13 h3);
s02 (L e21 h5) (fun h20=>let h19:=f1 (R e61 h20) (L e11 h3);
let h37:=f1 (L e66 h20) (L e9 h2);
let h1:=f2 (L e0 h0) (R e7 h37);
let h18:=f2 (R e58 h22) (R e60 h37);
let h35:=f1 (L e65 h20) (L e6 h1);
let h23:=f0 (R e71 h35) (L e12 h3);
let h7:=f2 (R e27 h23) (R e29 h29);
let h12:=f2 (R e42 h23) (R e43 h36);
let h21:=f2 (R e67 h23) (L e62 h19);
let h26:=f0 (R e76 h35) (L e59 h18);
let h9:=f2 (R e33 h26) (L e20 h5);
let h24:=f2 (R e73 h26) (L e63 h19);
let h13:=f0 (R e46 h36) (R e45 h24);
let h16:=f1 (L e44 h13) (R e54 h39);
let h28:=f0 (L e52 h16) (L e28 h7);
let h31:=f2 (L e49 h15) (L e53 h16);
let h30:=f1 (L e77 h28) (R e78 h31);
let h11:=f0 (R e41 h30) (R e38 h12);
let h14:=f2 (L e39 h11) (R e48 h36);
B (L e31 h8) (L e79 h30) (L e47 h14)) (fun h20=>let h35:=f1 (L e70 h22) (L e65 h20);
let h1:=f2 (L e0 h0) (R e6 h35);
let h23:=f0 (R e71 h35) (L e12 h3);
let h7:=f2 (R e27 h23) (R e29 h29);
let h12:=f2 (R e42 h23) (R e43 h36);
s01 (R e54 h39) (fun h16=>let h13:=f2 (R e44 h16) (R e46 h36);
let h28:=f1 (L e52 h16) (L e28 h7);
let h21:=f2 (R e67 h23) (R e68 h28);
let h24:=f0 (R e74 h28) (L e45 h13);
let h19:=f1 (R e63 h24) (L e11 h3);
let h26:=f2 (L e73 h24) (R e76 h35);
let h9:=f0 (L e20 h5) (R e33 h26);
let h18:=f1 (R e58 h22) (R e59 h26);
B (L e34 h9) (L e60 h18) (L e7 h1)) (fun h16=>let h28:=f0 (L e52 h16) (L e28 h7);
let h31:=f2 (L e49 h15) (L e53 h16);
let h30:=f1 (L e77 h28) (R e78 h31);
let h11:=f0 (R e41 h30) (R e38 h12);
let h14:=f2 (L e39 h11) (R e48 h36);
B (L e31 h8) (L e79 h30) (L e47 h14)))))) (fun h15=>let h31:=f2 (R e80 h34) (L e49 h15);
let h33:=f2 (L e31 h8) (L e50 h15);
let h14:=f0 (R e48 h36) (R e47 h33);
let h38:=f2 (L e82 h32) (L e51 h15);
s01 (L e12 h3) (fun h23=>let h7:=f2 (R e27 h23) (R e29 h29);
let h12:=f2 (R e42 h23) (R e43 h36);
let h11:=f1 (R e39 h14) (R e38 h12);
let h21:=f2 (R e67 h23) (L e40 h11);
let h30:=f0 (L e41 h11) (R e78 h31);
let h28:=f1 (R e77 h30) (L e28 h7);
let h16:=f0 (R e52 h28) (R e53 h31);
let h13:=f2 (R e44 h16) (R e46 h36);
let h24:=f0 (R e74 h28) (L e45 h13);
let h19:=f1 (R e63 h24) (L e11 h3);
let h25:=f2 (L e3 h0) (L e64 h19);
s12 (L e0 h0) (fun h1=>let h35:=f2 (L e71 h23) (L e6 h1);
let h20:=f0 (L e21 h5) (R e65 h35);
let h22:=f0 (L e22 h5) (R e70 h35);
let h26:=f1 (L e73 h24) (R e76 h35);
let h18:=f2 (R e58 h22) (R e59 h26);
B (L e66 h20) (L e7 h1) (L e60 h18)) (fun h1=>let h35:=f1 (L e71 h23) (L e6 h1);
let h26:=f2 (L e73 h24) (R e76 h35);
let h9:=f0 (L e20 h5) (R e33 h26);
let h37:=f1 (L e34 h9) (L e7 h1);
let h2:=f2 (L e1 h0) (R e9 h37);
let h18:=f0 (R e60 h37) (R e59 h26);
B (L e58 h18) (L e22 h5) (L e8 h2))) (fun h23=>s02 (L e21 h5) (fun h20=>let h19:=f1 (R e61 h20) (L e11 h3);
let h25:=f2 (L e3 h0) (L e64 h19);
let h35:=f2 (L e65 h20) (L e71 h23);
let h1:=f1 (L e0 h0) (R e6 h35);
let h22:=f0 (L e22 h5) (R e70 h35);
let h27:=f1 (L e69 h22) (L e13 h3);
let h37:=f2 (L e66 h20) (L e7 h1);
let h2:=f1 (L e1 h0) (R e9 h37);
let h9:=f0 (L e20 h5) (R e34 h37);
let h18:=f1 (R e58 h22) (R e60 h37);
B (L e33 h9) (L e59 h18) (R e76 h35)) (fun h20=>let h35:=f0 (L e71 h23) (L e65 h20);
let h22:=f2 (R e70 h35) (L e22 h5);
let h2:=f1 (L e1 h0) (R e8 h22);
let h37:=f0 (L e9 h2) (L e66 h20);
let h9:=f2 (R e34 h37) (L e20 h5);
let h18:=f1 (R e60 h37) (R e58 h22);
B (R e76 h35) (L e59 h18) (L e33 h9)))))))) (fun h0=>let h25:=f1 (R e75 h32) (L e3 h0);
s12 (R e19 h32) (fun h4=>let h5:=f0 (L e15 h4) (L e2 h0);
s12 (L e23 h5) (fun h34=>let h38:=f2 (L e82 h32) (L e83 h34);
let h15:=f0 (L e18 h4) (R e51 h38);
let h10:=f2 (R e35 h15) (R e37 h34);
let h6:=f0 (L e16 h4) (R e24 h10);
let h31:=f2 (L e49 h15) (R e80 h34);
s02 (R e30 h36) (fun h7=>let h29:=f1 (L e29 h7) (L e4 h0);
let h3:=f2 (R e10 h6) (R e14 h29);
let h19:=f0 (R e64 h25) (L e11 h3);
let h23:=f1 (L e27 h7) (L e12 h3);
let h21:=f2 (L e25 h6) (R e67 h23);
let h28:=f1 (L e28 h7) (L e68 h21);
let h16:=f0 (R e52 h28) (R e53 h31);
let h13:=f2 (R e44 h16) (R e46 h36);
B (L e63 h19) (R e74 h28) (L e45 h13)) (fun h7=>s01 (R e53 h31) (fun h16=>let h13:=f2 (R e44 h16) (R e46 h36);
let h28:=f1 (L e52 h16) (L e28 h7);
let h21:=f2 (L e25 h6) (R e68 h28);
let h19:=f0 (R e64 h25) (R e62 h21);
B (L e63 h19) (R e74 h28) (L e45 h13)) (fun h16=>let h28:=f0 (L e52 h16) (L e28 h7);
let h30:=f1 (L e77 h28) (R e78 h31);
let h33:=f2 (L e50 h15) (L e79 h30);
let h8:=f0 (L e17 h4) (R e31 h33);
let h14:=f0 (R e48 h36) (R e47 h33);
let h11:=f2 (R e39 h14) (R e41 h30);
let h12:=f0 (R e43 h36) (L e38 h11);
let h21:=f1 (L e25 h6) (L e40 h11);
B (L e42 h12) (L e67 h21) (L e27 h7)))) (fun h34=>let h17:=f0 (R e57 h36) (R e56 h34);
let h29:=f1 (L e55 h17) (L e4 h0);
let h10:=f0 (R e36 h29) (R e37 h34);
let h6:=f2 (R e24 h10) (L e16 h4);
let h3:=f0 (R e14 h29) (R e10 h6);
let h15:=f2 (L e35 h10) (L e18 h4);
let h19:=f2 (L e11 h3) (R e64 h25);
let h20:=f1 (L e21 h5) (L e61 h19);
let h38:=f1 (L e82 h32) (L e51 h15);
let h39:=f0 (L e85 h36) (L e84 h34);
s12 (R e54 h39) (fun h16=>let h31:=f0 (L e53 h16) (L e49 h15);
s02 (R e29 h29) (fun h7=>let h28:=f2 (L e28 h7) (L e52 h16);
let h30:=f1 (R e78 h31) (L e77 h28);
let h33:=f0 (L e79 h30) (L e50 h15);
let h8:=f2 (R e31 h33) (L e17 h4);
let h14:=f2 (R e47 h33) (R e48 h36);
let h11:=f0 (R e41 h30) (R e39 h14);
let h12:=f2 (L e38 h11) (R e43 h36);
let h21:=f1 (L e40 h11) (L e25 h6);
B (L e12 h3) (L e67 h21) (L e42 h12)) (fun h7=>let h23:=f1 (L e12 h3) (L e27 h7);
let h21:=f0 (R e67 h23) (L e25 h6);
B (L e68 h21) (L e52 h16) (L e28 h7))) (fun h16=>let h13:=f0 (R e46 h36) (R e44 h16);
let h24:=f1 (L e45 h13) (L e63 h19);
let h28:=f0 (L e74 h24) (L e52 h16);
let h7:=f2 (R e28 h28) (R e29 h29);
let h21:=f1 (R e68 h28) (L e25 h6);
B (L e12 h3) (L e67 h21) (L e27 h7)))) (fun h4=>let h6:=f0 (R e26 h25) (L e16 h4);
let h8:=f0 (R e32 h36) (L e17 h4);
s02 (R e30 h36) (fun h7=>let h29:=f1 (L e29 h7) (L e4 h0);
let h3:=f2 (R e10 h6) (R e14 h29);
let h10:=f2 (L e24 h6) (R e36 h29);
let h19:=f0 (R e64 h25) (L e11 h3);
let h23:=f1 (L e27 h7) (L e12 h3);
let h21:=f2 (L e25 h6) (R e67 h23);
let h28:=f1 (L e28 h7) (L e68 h21);
let h24:=f2 (L e63 h19) (R e74 h28);
let h13:=f0 (R e46 h36) (R e45 h24);
let h16:=f2 (L e44 h13) (R e52 h28);
let h39:=f0 (L e72 h23) (L e54 h16);
let h34:=f1 (R e84 h39) (L e37 h10);
let h5:=f0 (R e23 h34) (L e2 h0);
let h31:=f0 (R e80 h34) (L e53 h16);
let h15:=f1 (R e49 h31) (L e18 h4);
let h30:=f2 (R e78 h31) (L e77 h28);
B (L e31 h8) (L e50 h15) (L e79 h30)) (fun h7=>s12 (L e25 h6) (fun h21=>let h23:=f0 (L e67 h21) (L e27 h7);
let h12:=f2 (R e42 h23) (R e43 h36);
let h11:=f0 (R e40 h21) (R e38 h12);
let h14:=f2 (L e39 h11) (R e48 h36);
let h28:=f0 (L e68 h21) (L e28 h7);
let h33:=f1 (L e31 h8) (L e47 h14);
let h15:=f0 (R e50 h33) (L e18 h4);
let h30:=f2 (L e41 h11) (R e79 h33);
let h31:=f1 (L e49 h15) (L e78 h30);
let h16:=f2 (R e52 h28) (R e53 h31);
B (L e72 h23) (L e85 h36) (L e54 h16)) (fun h21=>let h19:=f0 (R e64 h25) (R e62 h21);
s12 (L e31 h8) (fun h33=>let h15:=f0 (R e50 h33) (L e18 h4);
s01 (L e28 h7) (fun h28=>let h30:=f2 (L e77 h28) (R e79 h33);
let h31:=f1 (L e49 h15) (L e78 h30);
let h16:=f2 (R e52 h28) (R e53 h31);
let h13:=f0 (R e46 h36) (R e44 h16);
let h39:=f0 (L e85 h36) (L e54 h16);
let h23:=f1 (R e72 h39) (L e27 h7);
let h3:=f2 (R e10 h6) (R e12 h23);
let h34:=f2 (R e84 h39) (L e80 h31);
let h10:=f1 (L e24 h6) (R e37 h34);
let h17:=f0 (R e57 h36) (R e56 h34);
B (L e55 h17) (L e36 h10) (L e4 h0)) (fun h28=>let h24:=f2 (L e63 h19) (R e74 h28);
let h13:=f0 (R e46 h36) (R e45 h24);
let h16:=f2 (L e44 h13) (R e52 h28);
let h31:=f1 (L e49 h15) (L e53 h16);
let h39:=f0 (L e85 h36) (L e54 h16);
let h23:=f1 (R e72 h39) (L e27 h7);
let h3:=f2 (R e10 h6) (R e12 h23);
let h34:=f2 (R e84 h39) (L e80 h31);
let h10:=f1 (L e24 h6) (R e37 h34);
let h17:=f0 (R e57 h36) (R e56 h34);
B (L e55 h17) (L e36 h10) (L e4 h0))) (fun h33=>let h14:=f0 (R e48 h36) (R e47 h33);
let h11:=f1 (R e39 h14) (R e40 h21);
let h30:=f0 (L e41 h11) (R e79 h33);
let h28:=f1 (R e77 h30) (L e28 h7);
let h24:=f2 (L e63 h19) (R e74 h28);
let h13:=f0 (R e46 h36) (R e45 h24);
let h16:=f2 (L e44 h13) (R e52 h28);
let h31:=f1 (L e78 h30) (L e53 h16);
let h15:=f0 (R e49 h31) (L e18 h4);
let h39:=f0 (L e85 h36) (L e54 h16);
let h23:=f1 (R e72 h39) (L e27 h7);
let h3:=f2 (R e10 h6) (R e12 h23);
let h34:=f2 (R e84 h39) (L e80 h31);
let h10:=f1 (L e24 h6) (R e37 h34);
let h17:=f0 (R e57 h36) (R e56 h34);
B (L e55 h17) (L e36 h10) (L e4 h0))))))
  )
