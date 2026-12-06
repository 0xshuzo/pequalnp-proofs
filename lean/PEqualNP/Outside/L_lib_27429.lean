import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27429 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 9), (0, 22), (0, 27), (1, 6), (1, 11), (1, 21), (1, 35), (2, 8), (2, 25), (2, 30), (2, 32), (3, 25), (3, 27), (3, 30), (4, 27), (4, 29), (4, 30), (5, 20), (5, 22), (5, 27), (6, 10), (6, 17), (7, 9), (7, 25), (7, 27), (8, 10), (8, 16), (9, 19), (9, 23), (10, 21), (11, 17), (11, 27), (11, 33), (12, 14), (12, 19), (12, 27), (13, 14), (13, 24), (13, 27), (14, 20), (14, 22), (15, 24), (15, 27), (15, 29), (16, 26), (16, 29), (16, 30), (17, 27), (17, 28), (18, 19), (18, 23), (18, 27), (19, 22), (20, 24), (20, 34), (21, 28), (21, 35), (23, 25), (23, 32), (24, 31), (26, 27), (26, 31), (27, 32), (27, 34), (28, 33), (28, 35), (29, 31), (31, 34), (33, 35)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 11) (col 27) (col v)
  have e0 : c 0 ≠ c 9 := perm_ne he31 he0
  have e1 : c 0 ≠ c 22 := perm_ne he31 he1
  have e2 : c 0 ≠ c 27 := perm_ne he31 he2
  have e3 : c 1 ≠ c 6 := perm_ne he31 he3
  have e4 : c 1 ≠ c 11 := perm_ne he31 he4
  have e5 : c 1 ≠ c 21 := perm_ne he31 he5
  have e6 : c 1 ≠ c 35 := perm_ne he31 he6
  have e7 : c 2 ≠ c 8 := perm_ne he31 he7
  have e8 : c 2 ≠ c 25 := perm_ne he31 he8
  have e9 : c 2 ≠ c 30 := perm_ne he31 he9
  have e10 : c 2 ≠ c 32 := perm_ne he31 he10
  have e11 : c 3 ≠ c 25 := perm_ne he31 he11
  have e12 : c 3 ≠ c 27 := perm_ne he31 he12
  have e13 : c 3 ≠ c 30 := perm_ne he31 he13
  have e14 : c 4 ≠ c 27 := perm_ne he31 he14
  have e15 : c 4 ≠ c 29 := perm_ne he31 he15
  have e16 : c 4 ≠ c 30 := perm_ne he31 he16
  have e17 : c 5 ≠ c 20 := perm_ne he31 he17
  have e18 : c 5 ≠ c 22 := perm_ne he31 he18
  have e19 : c 5 ≠ c 27 := perm_ne he31 he19
  have e20 : c 6 ≠ c 10 := perm_ne he31 he20
  have e21 : c 6 ≠ c 17 := perm_ne he31 he21
  have e22 : c 7 ≠ c 9 := perm_ne he31 he22
  have e23 : c 7 ≠ c 25 := perm_ne he31 he23
  have e24 : c 7 ≠ c 27 := perm_ne he31 he24
  have e25 : c 8 ≠ c 10 := perm_ne he31 he25
  have e26 : c 8 ≠ c 16 := perm_ne he31 he26
  have e27 : c 9 ≠ c 19 := perm_ne he31 he27
  have e28 : c 9 ≠ c 23 := perm_ne he31 he28
  have e29 : c 10 ≠ c 21 := perm_ne he31 he29
  have e30 : c 11 ≠ c 17 := perm_ne he31 he30
  have e32 : c 11 ≠ c 33 := perm_ne he31 he32
  have e33 : c 12 ≠ c 14 := perm_ne he31 he33
  have e34 : c 12 ≠ c 19 := perm_ne he31 he34
  have e35 : c 12 ≠ c 27 := perm_ne he31 he35
  have e36 : c 13 ≠ c 14 := perm_ne he31 he36
  have e37 : c 13 ≠ c 24 := perm_ne he31 he37
  have e38 : c 13 ≠ c 27 := perm_ne he31 he38
  have e39 : c 14 ≠ c 20 := perm_ne he31 he39
  have e40 : c 14 ≠ c 22 := perm_ne he31 he40
  have e41 : c 15 ≠ c 24 := perm_ne he31 he41
  have e42 : c 15 ≠ c 27 := perm_ne he31 he42
  have e43 : c 15 ≠ c 29 := perm_ne he31 he43
  have e44 : c 16 ≠ c 26 := perm_ne he31 he44
  have e45 : c 16 ≠ c 29 := perm_ne he31 he45
  have e46 : c 16 ≠ c 30 := perm_ne he31 he46
  have e47 : c 17 ≠ c 27 := perm_ne he31 he47
  have e48 : c 17 ≠ c 28 := perm_ne he31 he48
  have e49 : c 18 ≠ c 19 := perm_ne he31 he49
  have e50 : c 18 ≠ c 23 := perm_ne he31 he50
  have e51 : c 18 ≠ c 27 := perm_ne he31 he51
  have e52 : c 19 ≠ c 22 := perm_ne he31 he52
  have e53 : c 20 ≠ c 24 := perm_ne he31 he53
  have e54 : c 20 ≠ c 34 := perm_ne he31 he54
  have e55 : c 21 ≠ c 28 := perm_ne he31 he55
  have e56 : c 21 ≠ c 35 := perm_ne he31 he56
  have e57 : c 23 ≠ c 25 := perm_ne he31 he57
  have e58 : c 23 ≠ c 32 := perm_ne he31 he58
  have e59 : c 24 ≠ c 31 := perm_ne he31 he59
  have e60 : c 26 ≠ c 27 := perm_ne he31 he60
  have e61 : c 26 ≠ c 31 := perm_ne he31 he61
  have e62 : c 27 ≠ c 32 := perm_ne he31 he62
  have e63 : c 27 ≠ c 34 := perm_ne he31 he63
  have e64 : c 28 ≠ c 33 := perm_ne he31 he64
  have e65 : c 28 ≠ c 35 := perm_ne he31 he65
  have e66 : c 29 ≠ c 31 := perm_ne he31 he66
  have e67 : c 31 ≠ c 34 := perm_ne he31 he67
  have e68 : c 33 ≠ c 35 := perm_ne he31 he68
  have h11 : c 11 = 0 := perm_a _ _
  have h27 : c 27 = 1 := perm_b he31
  exact (
let h17:=f2 (L e30 h11) (R e47 h27);
s12 (L e32 h11) (fun h33=>let h28:=f0 (R e64 h33) (L e48 h17);
let h35:=f2 (L e65 h28) (L e68 h33);
let h1:=f1 (R e4 h11) (R e6 h35);
B (R e55 h28) (L e5 h1) (R e56 h35)) (fun h33=>s01 (L e48 h17) (fun h28=>let h35:=f1 (L e65 h28) (L e68 h33);
let h1:=f2 (R e4 h11) (R e6 h35);
B (R e55 h28) (R e56 h35) (L e5 h1)) (fun h28=>let h35:=f0 (L e65 h28) (L e68 h33);
let h21:=f2 (R e56 h35) (R e55 h28);
let h1:=f1 (R e4 h11) (R e5 h21);
let h6:=f0 (L e3 h1) (R e21 h17);
let h10:=f1 (L e20 h6) (R e29 h21);
s02 (R e2 h27) (fun h0=>s02 (R e19 h27) (fun h5=>s02 (R e24 h27) (fun h7=>s02 (R e12 h27) (fun h3=>s02 (R e14 h27) (fun h4=>s02 (R e42 h27) (fun h15=>s12 (L e17 h5) (fun h20=>let h24:=f2 (L e41 h15) (L e53 h20);
let h13:=f0 (R e38 h27) (R e37 h24);
let h14:=f2 (L e36 h13) (R e39 h20);
let h12:=f0 (R e35 h27) (R e33 h14);
let h22:=f1 (L e1 h0) (L e40 h14);
let h19:=f2 (L e34 h12) (R e52 h22);
let h9:=f1 (L e0 h0) (R e27 h19);
let h18:=f0 (R e51 h27) (R e49 h19);
let h23:=f2 (L e50 h18) (L e28 h9);
let h25:=f1 (L e11 h3) (L e57 h23);
let h32:=f0 (L e62 h27) (L e58 h23);
let h2:=f2 (R e10 h32) (R e8 h25);
let h8:=f0 (R e25 h10) (L e7 h2);
let h30:=f1 (L e13 h3) (L e9 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h26:=f0 (R e60 h27) (L e44 h16);
let h29:=f1 (L e15 h4) (L e45 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)) (fun h20=>let h24:=f1 (L e41 h15) (L e53 h20);
let h34:=f0 (L e63 h27) (L e54 h20);
let h31:=f2 (R e67 h34) (L e59 h24);
let h26:=f0 (R e60 h27) (R e61 h31);
let h29:=f1 (L e15 h4) (R e66 h31);
let h16:=f2 (R e44 h26) (R e45 h29);
let h8:=f0 (R e25 h10) (R e26 h16);
let h30:=f1 (L e13 h3) (L e46 h16);
let h2:=f2 (R e7 h8) (R e9 h30);
let h25:=f1 (L e11 h3) (L e8 h2);
let h32:=f0 (L e62 h27) (L e10 h2);
let h23:=f2 (R e58 h32) (R e57 h25);
let h9:=f1 (L e0 h0) (R e28 h23);
let h18:=f0 (R e51 h27) (R e50 h23);
let h19:=f2 (L e49 h18) (L e27 h9);
let h12:=f0 (R e35 h27) (R e34 h19);
let h14:=f1 (L e33 h12) (R e39 h20);
B (L e1 h0) (L e40 h14) (L e52 h19))) (fun h15=>let h29:=f1 (L e15 h4) (L e43 h15);
s02 (R e25 h10) (fun h8=>let h16:=f2 (L e26 h8) (R e45 h29);
let h26:=f0 (R e60 h27) (L e44 h16);
let h30:=f1 (L e13 h3) (L e46 h16);
let h2:=f2 (R e7 h8) (R e9 h30);
let h25:=f1 (L e11 h3) (L e8 h2);
let h31:=f2 (L e61 h26) (L e66 h29);
let h32:=f0 (L e62 h27) (L e10 h2);
let h23:=f2 (R e58 h32) (R e57 h25);
let h9:=f1 (L e0 h0) (R e28 h23);
let h18:=f0 (R e51 h27) (R e50 h23);
let h19:=f2 (L e49 h18) (L e27 h9);
let h12:=f0 (R e35 h27) (R e34 h19);
let h22:=f1 (L e1 h0) (L e52 h19);
let h14:=f2 (L e33 h12) (R e40 h22);
let h13:=f0 (R e38 h27) (R e36 h14);
let h20:=f1 (L e17 h5) (L e39 h14);
B (L e37 h13) (L e53 h20) (L e41 h15)) (fun h8=>let h16:=f0 (R e45 h29) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h31:=f0 (L e66 h29) (L e61 h26);
let h24:=f1 (R e59 h31) (L e41 h15);
let h20:=f2 (L e17 h5) (R e53 h24);
B (L e67 h31) (L e63 h27) (L e54 h20)))) (fun h4=>let h30:=f1 (L e13 h3) (L e16 h4);
s02 (R e9 h30) (fun h2=>let h8:=f2 (L e7 h2) (R e25 h10);
let h16:=f0 (R e46 h30) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h29:=f1 (L e45 h16) (L e15 h4);
let h31:=f0 (L e66 h29) (L e61 h26);
let h32:=f2 (L e10 h2) (L e62 h27);
let h34:=f2 (L e67 h31) (L e63 h27);
let h20:=f1 (L e17 h5) (R e54 h34);
let h24:=f2 (R e59 h31) (L e53 h20);
let h13:=f0 (R e38 h27) (R e37 h24);
let h14:=f2 (L e36 h13) (R e39 h20);
let h12:=f0 (R e35 h27) (R e33 h14);
let h15:=f0 (R e42 h27) (R e41 h24);
let h22:=f1 (L e1 h0) (L e40 h14);
let h19:=f2 (L e34 h12) (R e52 h22);
let h9:=f1 (L e0 h0) (R e27 h19);
let h18:=f0 (R e51 h27) (R e49 h19);
B (L e50 h18) (L e28 h9) (R e58 h32)) (fun h2=>let h8:=f0 (R e25 h10) (L e7 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h25:=f1 (L e11 h3) (L e8 h2);
let h26:=f0 (R e60 h27) (L e44 h16);
let h32:=f0 (L e62 h27) (L e10 h2);
let h23:=f2 (R e58 h32) (R e57 h25);
let h9:=f1 (L e0 h0) (R e28 h23);
let h18:=f0 (R e51 h27) (R e50 h23);
let h19:=f2 (L e49 h18) (L e27 h9);
let h12:=f0 (R e35 h27) (R e34 h19);
let h22:=f1 (L e1 h0) (L e52 h19);
let h14:=f2 (L e33 h12) (R e40 h22);
let h13:=f0 (R e38 h27) (R e36 h14);
let h20:=f1 (L e17 h5) (L e39 h14);
let h24:=f2 (L e37 h13) (L e53 h20);
let h15:=f0 (R e42 h27) (R e41 h24);
let h29:=f1 (L e43 h15) (L e15 h4);
B (L e61 h26) (L e66 h29) (L e59 h24)))) (fun h3=>let h25:=f1 (L e23 h7) (L e11 h3);
s01 (L e13 h3) (fun h30=>let h2:=f2 (R e9 h30) (R e8 h25);
let h4:=f2 (R e16 h30) (R e14 h27);
let h8:=f0 (R e25 h10) (L e7 h2);
let h32:=f0 (L e62 h27) (L e10 h2);
let h23:=f2 (R e58 h32) (R e57 h25);
let h9:=f1 (L e0 h0) (R e28 h23);
let h18:=f0 (R e51 h27) (R e50 h23);
let h19:=f2 (L e49 h18) (L e27 h9);
let h12:=f0 (R e35 h27) (R e34 h19);
let h22:=f1 (L e1 h0) (L e52 h19);
let h14:=f2 (L e33 h12) (R e40 h22);
let h13:=f0 (R e38 h27) (R e36 h14);
let h20:=f1 (L e17 h5) (L e39 h14);
let h24:=f2 (L e37 h13) (L e53 h20);
let h15:=f0 (R e42 h27) (R e41 h24);
let h29:=f1 (L e43 h15) (L e15 h4);
let h16:=f2 (L e26 h8) (R e45 h29);
let h26:=f0 (R e60 h27) (L e44 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)) (fun h30=>s02 (R e8 h25) (fun h2=>let h8:=f2 (L e7 h2) (R e25 h10);
let h16:=f0 (R e46 h30) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h32:=f2 (L e10 h2) (L e62 h27);
let h23:=f0 (R e57 h25) (R e58 h32);
let h18:=f2 (R e50 h23) (R e51 h27);
s01 (L e61 h26) (fun h31=>let h34:=f2 (L e67 h31) (L e63 h27);
let h20:=f1 (L e17 h5) (R e54 h34);
let h24:=f2 (R e59 h31) (L e53 h20);
let h13:=f0 (R e38 h27) (R e37 h24);
let h14:=f2 (L e36 h13) (R e39 h20);
let h12:=f0 (R e35 h27) (R e33 h14);
let h15:=f0 (R e42 h27) (R e41 h24);
let h19:=f1 (L e34 h12) (L e49 h18);
B (L e1 h0) (L e52 h19) (L e40 h14)) (fun h31=>let h29:=f2 (L e45 h16) (R e66 h31);
let h4:=f0 (R e14 h27) (R e15 h29);
let h15:=f0 (R e42 h27) (R e43 h29);
let h24:=f2 (L e41 h15) (R e59 h31);
let h13:=f0 (R e38 h27) (R e37 h24);
let h20:=f1 (L e17 h5) (R e53 h24);
let h14:=f2 (L e36 h13) (R e39 h20);
let h12:=f0 (R e35 h27) (R e33 h14);
let h19:=f1 (L e34 h12) (L e49 h18);
B (L e1 h0) (L e52 h19) (L e40 h14))) (fun h2=>let h8:=f0 (R e25 h10) (L e7 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h26:=f0 (R e60 h27) (L e44 h16);
let h32:=f0 (L e62 h27) (L e10 h2);
let h23:=f2 (R e58 h32) (R e57 h25);
let h9:=f1 (L e0 h0) (R e28 h23);
let h18:=f0 (R e51 h27) (R e50 h23);
let h19:=f2 (L e49 h18) (L e27 h9);
let h12:=f0 (R e35 h27) (R e34 h19);
let h22:=f1 (L e1 h0) (L e52 h19);
let h14:=f2 (L e33 h12) (R e40 h22);
let h13:=f0 (R e38 h27) (R e36 h14);
let h20:=f1 (L e17 h5) (L e39 h14);
let h24:=f2 (L e37 h13) (L e53 h20);
let h15:=f0 (R e42 h27) (R e41 h24);
let h29:=f1 (L e43 h15) (L e45 h16);
B (L e61 h26) (L e66 h29) (L e59 h24))))) (fun h7=>let h9:=f1 (L e0 h0) (L e22 h7);
s02 (R e35 h27) (fun h12=>let h19:=f2 (L e34 h12) (L e27 h9);
let h18:=f0 (R e51 h27) (R e49 h19);
let h22:=f1 (L e1 h0) (L e52 h19);
let h14:=f2 (L e33 h12) (R e40 h22);
let h13:=f0 (R e38 h27) (R e36 h14);
let h20:=f1 (L e17 h5) (L e39 h14);
let h23:=f2 (L e50 h18) (L e28 h9);
let h24:=f2 (L e37 h13) (L e53 h20);
let h15:=f0 (R e42 h27) (R e41 h24);
let h32:=f0 (L e62 h27) (L e58 h23);
s12 (R e10 h32) (fun h2=>let h25:=f0 (L e8 h2) (L e23 h7);
let h3:=f2 (R e11 h25) (R e12 h27);
let h30:=f0 (L e9 h2) (L e13 h3);
let h4:=f2 (R e16 h30) (R e14 h27);
let h29:=f1 (L e43 h15) (L e15 h4);
let h16:=f2 (R e46 h30) (R e45 h29);
let h8:=f0 (L e7 h2) (R e26 h16);
let h26:=f0 (R e60 h27) (L e44 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)) (fun h2=>let h8:=f0 (R e25 h10) (L e7 h2);
s02 (R e14 h27) (fun h4=>let h30:=f1 (L e16 h4) (L e9 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h26:=f0 (R e60 h27) (L e44 h16);
let h29:=f1 (L e15 h4) (L e45 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)) (fun h4=>let h29:=f1 (L e43 h15) (L e15 h4);
let h16:=f2 (L e26 h8) (R e45 h29);
let h26:=f0 (R e60 h27) (L e44 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)))) (fun h12=>let h19:=f0 (L e27 h9) (L e34 h12);
let h18:=f2 (R e49 h19) (R e51 h27);
let h23:=f0 (L e28 h9) (L e50 h18);
let h25:=f1 (L e57 h23) (L e23 h7);
let h32:=f2 (L e58 h23) (L e62 h27);
let h2:=f0 (R e8 h25) (R e10 h32);
let h8:=f2 (L e7 h2) (R e25 h10);
s02 (R e14 h27) (fun h4=>s12 (L e17 h5) (fun h20=>let h14:=f0 (R e39 h20) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
let h24:=f0 (L e53 h20) (L e37 h13);
let h15:=f2 (R e41 h24) (R e42 h27);
let h29:=f1 (L e15 h4) (L e43 h15);
let h16:=f0 (R e45 h29) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
B (L e59 h24) (L e66 h29) (L e61 h26)) (fun h20=>let h34:=f0 (L e63 h27) (L e54 h20);
s02 (R e42 h27) (fun h15=>let h24:=f1 (L e41 h15) (L e53 h20);
let h31:=f2 (R e67 h34) (L e59 h24);
let h26:=f0 (R e60 h27) (R e61 h31);
let h16:=f1 (R e44 h26) (L e26 h8);
B (L e15 h4) (L e45 h16) (R e66 h31)) (fun h15=>let h29:=f1 (L e15 h4) (L e43 h15);
let h16:=f0 (R e45 h29) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
B (R e67 h34) (L e66 h29) (L e61 h26)))) (fun h4=>let h30:=f1 (L e9 h2) (L e16 h4);
let h16:=f0 (R e46 h30) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h29:=f1 (L e45 h16) (L e15 h4);
let h31:=f0 (L e66 h29) (L e61 h26);
let h34:=f2 (L e67 h31) (L e63 h27);
let h20:=f1 (L e17 h5) (R e54 h34);
let h14:=f0 (R e39 h20) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
B (R e59 h31) (L e53 h20) (L e37 h13))))) (fun h5=>let h22:=f1 (L e1 h0) (L e18 h5);
s02 (R e35 h27) (fun h12=>let h14:=f2 (L e33 h12) (R e40 h22);
let h13:=f0 (R e38 h27) (R e36 h14);
let h19:=f2 (L e34 h12) (R e52 h22);
let h9:=f1 (L e0 h0) (R e27 h19);
let h18:=f0 (R e51 h27) (R e49 h19);
let h23:=f2 (L e50 h18) (L e28 h9);
let h32:=f0 (L e62 h27) (L e58 h23);
s02 (R e25 h10) (fun h8=>s12 (L e37 h13) (fun h24=>let h20:=f0 (R e53 h24) (L e17 h5);
let h34:=f2 (L e54 h20) (L e63 h27);
let h31:=f0 (L e59 h24) (R e67 h34);
let h26:=f2 (R e61 h31) (R e60 h27);
let h16:=f1 (L e26 h8) (R e44 h26);
let h29:=f2 (R e66 h31) (L e45 h16);
let h4:=f0 (R e14 h27) (R e15 h29);
let h15:=f0 (R e41 h24) (R e43 h29);
let h30:=f2 (L e16 h4) (L e46 h16);
let h2:=f1 (R e7 h8) (R e9 h30);
let h3:=f0 (R e12 h27) (R e13 h30);
B (L e11 h3) (L e8 h2) (L e57 h23)) (fun h24=>let h15:=f0 (R e42 h27) (R e41 h24);
s12 (L e26 h8) (fun h16=>let h29:=f2 (L e43 h15) (L e45 h16);
let h4:=f0 (R e14 h27) (R e15 h29);
let h30:=f2 (L e16 h4) (L e46 h16);
let h2:=f1 (R e7 h8) (R e9 h30);
let h3:=f0 (R e12 h27) (R e13 h30);
B (L e11 h3) (L e8 h2) (L e57 h23)) (fun h16=>let h26:=f0 (R e60 h27) (L e44 h16);
let h29:=f1 (L e43 h15) (L e45 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)))) (fun h8=>let h2:=f1 (R e10 h32) (R e7 h8);
let h25:=f0 (L e8 h2) (L e57 h23);
let h3:=f2 (R e11 h25) (R e12 h27);
let h7:=f2 (R e23 h25) (R e22 h9);
let h30:=f0 (L e9 h2) (L e13 h3);
let h4:=f2 (R e16 h30) (R e14 h27);
let h16:=f1 (R e46 h30) (L e26 h8);
let h29:=f0 (L e45 h16) (L e15 h4);
let h15:=f2 (R e43 h29) (R e42 h27);
let h24:=f1 (L e37 h13) (L e41 h15);
let h20:=f0 (R e53 h24) (L e17 h5);
let h31:=f2 (L e66 h29) (L e59 h24);
B (L e54 h20) (L e63 h27) (L e67 h31))) (fun h12=>let h14:=f0 (R e40 h22) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
let h19:=f0 (R e52 h22) (L e34 h12);
let h18:=f2 (R e49 h19) (R e51 h27);
let h20:=f1 (L e39 h14) (L e17 h5);
let h24:=f0 (L e53 h20) (L e37 h13);
let h15:=f2 (R e41 h24) (R e42 h27);
s02 (R e14 h27) (fun h4=>let h29:=f1 (L e15 h4) (L e43 h15);
let h31:=f2 (L e59 h24) (L e66 h29);
let h26:=f0 (R e60 h27) (R e61 h31);
let h16:=f2 (R e44 h26) (R e45 h29);
let h8:=f0 (R e25 h10) (R e26 h16);
let h30:=f1 (L e16 h4) (L e46 h16);
let h2:=f2 (R e7 h8) (R e9 h30);
let h32:=f0 (L e62 h27) (L e10 h2);
let h23:=f1 (R e58 h32) (L e50 h18);
let h9:=f2 (L e0 h0) (R e28 h23);
let h7:=f0 (R e24 h27) (R e22 h9);
B (L e23 h7) (L e57 h23) (L e8 h2)) (fun h4=>s01 (L e50 h18) (fun h23=>let h32:=f2 (L e58 h23) (L e62 h27);
s01 (R e10 h32) (fun h2=>let h8:=f2 (L e7 h2) (R e25 h10);
let h30:=f1 (L e9 h2) (L e16 h4);
let h16:=f0 (R e46 h30) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h29:=f1 (L e45 h16) (L e15 h4);
B (L e59 h24) (L e66 h29) (L e61 h26)) (fun h2=>let h25:=f2 (L e57 h23) (L e8 h2);
let h3:=f0 (R e12 h27) (R e11 h25);
B (L e13 h3) (L e9 h2) (L e16 h4))) (fun h23=>let h9:=f2 (L e0 h0) (R e28 h23);
let h7:=f0 (R e24 h27) (R e22 h9);
let h25:=f2 (L e23 h7) (L e57 h23);
let h3:=f0 (R e12 h27) (R e11 h25);
let h30:=f1 (L e13 h3) (L e16 h4);
let h2:=f0 (R e9 h30) (R e8 h25);
let h8:=f2 (L e7 h2) (R e25 h10);
let h16:=f0 (R e46 h30) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h29:=f1 (L e45 h16) (L e15 h4);
B (L e59 h24) (L e66 h29) (L e61 h26)))))) (fun h0=>s02 (R e19 h27) (fun h5=>let h22:=f1 (L e18 h5) (L e1 h0);
s02 (R e35 h27) (fun h12=>let h14:=f2 (L e33 h12) (R e40 h22);
let h13:=f0 (R e38 h27) (R e36 h14);
let h19:=f2 (L e34 h12) (R e52 h22);
let h18:=f0 (R e51 h27) (R e49 h19);
let h20:=f1 (L e17 h5) (L e39 h14);
let h24:=f2 (L e37 h13) (L e53 h20);
let h15:=f0 (R e42 h27) (R e41 h24);
s02 (R e14 h27) (fun h4=>s12 (L e50 h18) (fun h23=>let h9:=f0 (R e28 h23) (L e0 h0);
let h7:=f2 (R e22 h9) (R e24 h27);
let h25:=f0 (L e57 h23) (L e23 h7);
let h3:=f2 (R e11 h25) (R e12 h27);
let h30:=f1 (L e16 h4) (L e13 h3);
let h2:=f2 (R e8 h25) (R e9 h30);
let h8:=f0 (R e25 h10) (L e7 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h26:=f0 (R e60 h27) (L e44 h16);
let h29:=f1 (L e15 h4) (L e45 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)) (fun h23=>let h32:=f0 (L e62 h27) (L e58 h23);
s12 (R e10 h32) (fun h2=>let h25:=f0 (L e8 h2) (L e57 h23);
let h3:=f2 (R e11 h25) (R e12 h27);
B (L e16 h4) (L e9 h2) (L e13 h3)) (fun h2=>let h8:=f0 (R e25 h10) (L e7 h2);
let h30:=f1 (L e16 h4) (L e9 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h26:=f0 (R e60 h27) (L e44 h16);
let h29:=f1 (L e15 h4) (L e45 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)))) (fun h4=>let h29:=f1 (L e43 h15) (L e15 h4);
let h31:=f0 (L e66 h29) (L e59 h24);
let h26:=f2 (R e61 h31) (R e60 h27);
let h16:=f0 (R e45 h29) (R e44 h26);
let h8:=f2 (R e26 h16) (R e25 h10);
let h30:=f1 (L e46 h16) (L e16 h4);
let h2:=f0 (R e9 h30) (R e7 h8);
let h32:=f2 (L e10 h2) (L e62 h27);
let h23:=f1 (L e50 h18) (R e58 h32);
let h9:=f0 (R e28 h23) (L e0 h0);
let h7:=f2 (R e22 h9) (R e24 h27);
B (L e8 h2) (L e57 h23) (L e23 h7))) (fun h12=>let h14:=f0 (R e40 h22) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
let h19:=f0 (R e52 h22) (L e34 h12);
let h9:=f1 (R e27 h19) (L e0 h0);
let h18:=f2 (R e49 h19) (R e51 h27);
let h23:=f0 (L e28 h9) (L e50 h18);
let h32:=f2 (L e58 h23) (L e62 h27);
s02 (R e25 h10) (fun h8=>let h2:=f1 (R e7 h8) (R e10 h32);
let h25:=f2 (L e57 h23) (L e8 h2);
let h3:=f0 (R e12 h27) (R e11 h25);
let h7:=f0 (R e22 h9) (R e23 h25);
let h30:=f2 (L e13 h3) (L e9 h2);
let h4:=f0 (R e14 h27) (R e16 h30);
let h16:=f1 (L e26 h8) (R e46 h30);
let h29:=f2 (L e15 h4) (L e45 h16);
let h15:=f0 (R e42 h27) (R e43 h29);
let h24:=f1 (L e41 h15) (L e37 h13);
let h20:=f2 (L e17 h5) (R e53 h24);
let h31:=f0 (L e59 h24) (L e66 h29);
B (L e67 h31) (L e63 h27) (L e54 h20)) (fun h8=>s01 (L e37 h13) (fun h24=>let h15:=f2 (R e41 h24) (R e42 h27);
s01 (L e26 h8) (fun h16=>let h26:=f2 (L e44 h16) (R e60 h27);
let h29:=f1 (L e45 h16) (L e43 h15);
B (L e59 h24) (L e66 h29) (L e61 h26)) (fun h16=>let h29:=f0 (L e45 h16) (L e43 h15);
let h4:=f2 (R e15 h29) (R e14 h27);
let h30:=f0 (L e46 h16) (L e16 h4);
let h2:=f1 (R e9 h30) (R e7 h8);
let h3:=f2 (R e13 h30) (R e12 h27);
B (L e57 h23) (L e8 h2) (L e11 h3))) (fun h24=>let h20:=f2 (L e17 h5) (R e53 h24);
let h34:=f0 (L e63 h27) (L e54 h20);
let h31:=f2 (R e67 h34) (L e59 h24);
let h26:=f0 (R e60 h27) (R e61 h31);
let h16:=f1 (R e44 h26) (L e26 h8);
let h29:=f0 (L e45 h16) (R e66 h31);
let h4:=f2 (R e15 h29) (R e14 h27);
let h15:=f2 (R e43 h29) (R e41 h24);
let h30:=f0 (L e46 h16) (L e16 h4);
let h2:=f1 (R e9 h30) (R e7 h8);
let h3:=f2 (R e13 h30) (R e12 h27);
B (L e57 h23) (L e8 h2) (L e11 h3))))) (fun h5=>s02 (R e24 h27) (fun h7=>let h9:=f1 (L e22 h7) (L e0 h0);
s02 (R e35 h27) (fun h12=>let h19:=f2 (L e34 h12) (L e27 h9);
let h18:=f0 (R e51 h27) (R e49 h19);
let h23:=f2 (L e50 h18) (L e28 h9);
let h25:=f1 (L e23 h7) (L e57 h23);
let h32:=f0 (L e62 h27) (L e58 h23);
let h2:=f2 (R e10 h32) (R e8 h25);
let h8:=f0 (R e25 h10) (L e7 h2);
s02 (R e14 h27) (fun h4=>let h30:=f1 (L e16 h4) (L e9 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h26:=f0 (R e60 h27) (L e44 h16);
let h29:=f1 (L e15 h4) (L e45 h16);
let h31:=f2 (L e61 h26) (L e66 h29);
let h34:=f0 (L e63 h27) (L e67 h31);
let h20:=f1 (R e54 h34) (L e17 h5);
let h14:=f2 (L e33 h12) (R e39 h20);
let h13:=f0 (R e38 h27) (R e36 h14);
B (L e37 h13) (L e53 h20) (R e59 h31)) (fun h4=>s01 (L e17 h5) (fun h20=>let h34:=f2 (L e54 h20) (L e63 h27);
s02 (R e42 h27) (fun h15=>let h29:=f1 (L e43 h15) (L e15 h4);
let h16:=f2 (L e26 h8) (R e45 h29);
let h26:=f0 (R e60 h27) (L e44 h16);
B (L e61 h26) (L e66 h29) (R e67 h34)) (fun h15=>let h24:=f1 (L e53 h20) (L e41 h15);
let h31:=f0 (L e59 h24) (R e67 h34);
let h26:=f2 (R e61 h31) (R e60 h27);
let h16:=f1 (L e26 h8) (R e44 h26);
B (R e66 h31) (L e45 h16) (L e15 h4))) (fun h20=>let h14:=f2 (L e33 h12) (R e39 h20);
let h13:=f0 (R e38 h27) (R e36 h14);
let h24:=f2 (L e37 h13) (L e53 h20);
let h15:=f0 (R e42 h27) (R e41 h24);
let h29:=f1 (L e43 h15) (L e15 h4);
let h16:=f2 (L e26 h8) (R e45 h29);
let h26:=f0 (R e60 h27) (L e44 h16);
B (L e61 h26) (L e66 h29) (L e59 h24)))) (fun h12=>let h19:=f0 (L e27 h9) (L e34 h12);
let h18:=f2 (R e49 h19) (R e51 h27);
let h22:=f1 (L e52 h19) (L e1 h0);
let h14:=f0 (R e40 h22) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
let h20:=f1 (L e39 h14) (L e17 h5);
let h23:=f0 (L e28 h9) (L e50 h18);
let h24:=f0 (L e53 h20) (L e37 h13);
let h15:=f2 (R e41 h24) (R e42 h27);
let h32:=f2 (L e58 h23) (L e62 h27);
s01 (R e10 h32) (fun h2=>let h8:=f2 (L e7 h2) (R e25 h10);
s02 (R e14 h27) (fun h4=>let h29:=f1 (L e15 h4) (L e43 h15);
let h16:=f0 (R e45 h29) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
B (L e59 h24) (L e66 h29) (L e61 h26)) (fun h4=>let h30:=f1 (L e9 h2) (L e16 h4);
let h16:=f0 (R e46 h30) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h29:=f1 (L e45 h16) (L e15 h4);
B (L e59 h24) (L e66 h29) (L e61 h26))) (fun h2=>let h25:=f2 (L e23 h7) (L e8 h2);
let h3:=f0 (R e12 h27) (R e11 h25);
let h30:=f2 (L e13 h3) (L e9 h2);
let h4:=f0 (R e14 h27) (R e16 h30);
let h29:=f1 (L e15 h4) (L e43 h15);
let h16:=f0 (R e45 h29) (R e46 h30);
let h8:=f2 (R e26 h16) (L e7 h2);
let h26:=f2 (L e44 h16) (R e60 h27);
B (L e59 h24) (L e66 h29) (L e61 h26)))) (fun h7=>s02 (R e12 h27) (fun h3=>let h25:=f1 (L e11 h3) (L e23 h7);
s12 (L e13 h3) (fun h30=>s02 (R e8 h25) (fun h2=>let h8:=f2 (L e7 h2) (R e25 h10);
let h16:=f0 (R e46 h30) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h32:=f2 (L e10 h2) (L e62 h27);
let h23:=f0 (R e57 h25) (R e58 h32);
let h9:=f1 (R e28 h23) (L e0 h0);
let h18:=f2 (R e50 h23) (R e51 h27);
let h19:=f0 (L e27 h9) (L e49 h18);
let h12:=f2 (R e34 h19) (R e35 h27);
let h22:=f1 (L e52 h19) (L e1 h0);
let h14:=f0 (R e40 h22) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
let h20:=f1 (L e39 h14) (L e17 h5);
let h24:=f0 (L e53 h20) (L e37 h13);
let h15:=f2 (R e41 h24) (R e42 h27);
let h29:=f1 (L e45 h16) (L e43 h15);
B (L e59 h24) (L e66 h29) (L e61 h26)) (fun h2=>let h8:=f0 (R e25 h10) (L e7 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h26:=f0 (R e60 h27) (L e44 h16);
let h32:=f0 (L e62 h27) (L e10 h2);
let h23:=f2 (R e58 h32) (R e57 h25);
let h18:=f0 (R e51 h27) (R e50 h23);
s12 (L e61 h26) (fun h31=>let h29:=f0 (R e66 h31) (L e45 h16);
let h4:=f2 (R e15 h29) (R e14 h27);
let h15:=f2 (R e43 h29) (R e42 h27);
let h24:=f0 (R e59 h31) (L e41 h15);
let h13:=f2 (R e37 h24) (R e38 h27);
let h20:=f1 (R e53 h24) (L e17 h5);
let h14:=f0 (R e39 h20) (L e36 h13);
let h12:=f2 (R e33 h14) (R e35 h27);
let h19:=f1 (L e49 h18) (L e34 h12);
B (L e40 h14) (L e52 h19) (L e1 h0)) (fun h31=>let h34:=f0 (L e63 h27) (L e67 h31);
let h20:=f1 (R e54 h34) (L e17 h5);
let h24:=f0 (L e53 h20) (R e59 h31);
let h13:=f2 (R e37 h24) (R e38 h27);
let h14:=f0 (R e39 h20) (L e36 h13);
let h12:=f2 (R e33 h14) (R e35 h27);
let h15:=f2 (R e41 h24) (R e42 h27);
let h19:=f1 (L e49 h18) (L e34 h12);
B (L e40 h14) (L e52 h19) (L e1 h0)))) (fun h30=>let h2:=f0 (R e8 h25) (R e9 h30);
let h4:=f0 (R e14 h27) (R e16 h30);
let h8:=f2 (L e7 h2) (R e25 h10);
let h32:=f2 (L e10 h2) (L e62 h27);
let h23:=f0 (R e57 h25) (R e58 h32);
let h9:=f1 (R e28 h23) (L e0 h0);
let h18:=f2 (R e50 h23) (R e51 h27);
let h19:=f0 (L e27 h9) (L e49 h18);
let h12:=f2 (R e34 h19) (R e35 h27);
let h22:=f1 (L e52 h19) (L e1 h0);
let h14:=f0 (R e40 h22) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
let h20:=f1 (L e39 h14) (L e17 h5);
let h24:=f0 (L e53 h20) (L e37 h13);
let h15:=f2 (R e41 h24) (R e42 h27);
let h29:=f1 (L e15 h4) (L e43 h15);
let h16:=f0 (R e45 h29) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
B (L e59 h24) (L e66 h29) (L e61 h26))) (fun h3=>s02 (R e14 h27) (fun h4=>let h30:=f1 (L e16 h4) (L e13 h3);
s02 (R e9 h30) (fun h2=>let h8:=f2 (L e7 h2) (R e25 h10);
let h16:=f0 (R e46 h30) (L e26 h8);
let h25:=f1 (L e8 h2) (L e11 h3);
let h26:=f2 (L e44 h16) (R e60 h27);
let h32:=f2 (L e10 h2) (L e62 h27);
let h23:=f0 (R e57 h25) (R e58 h32);
let h9:=f1 (R e28 h23) (L e0 h0);
let h18:=f2 (R e50 h23) (R e51 h27);
let h19:=f0 (L e27 h9) (L e49 h18);
let h12:=f2 (R e34 h19) (R e35 h27);
let h22:=f1 (L e52 h19) (L e1 h0);
let h14:=f0 (R e40 h22) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
let h20:=f1 (L e39 h14) (L e17 h5);
let h24:=f0 (L e53 h20) (L e37 h13);
let h15:=f2 (R e41 h24) (R e42 h27);
let h29:=f1 (L e15 h4) (L e43 h15);
B (L e59 h24) (L e66 h29) (L e61 h26)) (fun h2=>let h8:=f0 (R e25 h10) (L e7 h2);
let h16:=f2 (L e26 h8) (R e46 h30);
let h26:=f0 (R e60 h27) (L e44 h16);
let h29:=f1 (L e15 h4) (L e45 h16);
let h31:=f2 (L e61 h26) (L e66 h29);
let h32:=f0 (L e62 h27) (L e10 h2);
let h34:=f0 (L e63 h27) (L e67 h31);
let h20:=f1 (R e54 h34) (L e17 h5);
let h24:=f0 (L e53 h20) (R e59 h31);
let h13:=f2 (R e37 h24) (R e38 h27);
let h14:=f0 (R e39 h20) (L e36 h13);
let h12:=f2 (R e33 h14) (R e35 h27);
let h15:=f2 (R e41 h24) (R e42 h27);
let h22:=f1 (L e40 h14) (L e1 h0);
let h19:=f0 (R e52 h22) (L e34 h12);
let h9:=f1 (R e27 h19) (L e0 h0);
let h18:=f2 (R e49 h19) (R e51 h27);
B (R e58 h32) (L e28 h9) (L e50 h18))) (fun h4=>s02 (R e42 h27) (fun h15=>let h29:=f1 (L e43 h15) (L e15 h4);
s02 (R e25 h10) (fun h8=>let h16:=f2 (L e26 h8) (R e45 h29);
let h26:=f0 (R e60 h27) (L e44 h16);
let h31:=f2 (L e61 h26) (L e66 h29);
let h24:=f1 (L e41 h15) (R e59 h31);
let h20:=f0 (R e53 h24) (L e17 h5);
B (L e54 h20) (L e63 h27) (L e67 h31)) (fun h8=>let h16:=f0 (R e45 h29) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h30:=f1 (L e46 h16) (L e13 h3);
let h2:=f0 (R e9 h30) (R e7 h8);
let h25:=f1 (L e8 h2) (L e11 h3);
let h31:=f0 (L e66 h29) (L e61 h26);
let h32:=f2 (L e10 h2) (L e62 h27);
let h23:=f0 (R e57 h25) (R e58 h32);
let h9:=f1 (R e28 h23) (L e0 h0);
let h18:=f2 (R e50 h23) (R e51 h27);
let h19:=f0 (L e27 h9) (L e49 h18);
let h12:=f2 (R e34 h19) (R e35 h27);
let h22:=f1 (L e52 h19) (L e1 h0);
let h14:=f0 (R e40 h22) (L e33 h12);
let h13:=f2 (R e36 h14) (R e38 h27);
let h20:=f1 (L e39 h14) (L e17 h5);
B (L e41 h15) (L e53 h20) (L e37 h13))) (fun h15=>s01 (L e17 h5) (fun h20=>let h24:=f1 (L e53 h20) (L e41 h15);
let h34:=f2 (L e54 h20) (L e63 h27);
let h31:=f0 (L e59 h24) (R e67 h34);
let h26:=f2 (R e61 h31) (R e60 h27);
let h29:=f1 (R e66 h31) (L e15 h4);
let h16:=f0 (R e45 h29) (R e44 h26);
let h8:=f2 (R e26 h16) (R e25 h10);
let h30:=f1 (L e46 h16) (L e13 h3);
let h2:=f0 (R e9 h30) (R e7 h8);
let h25:=f1 (L e8 h2) (L e11 h3);
let h32:=f2 (L e10 h2) (L e62 h27);
let h23:=f0 (R e57 h25) (R e58 h32);
let h9:=f1 (R e28 h23) (L e0 h0);
let h18:=f2 (R e50 h23) (R e51 h27);
let h19:=f0 (L e27 h9) (L e49 h18);
let h12:=f2 (R e34 h19) (R e35 h27);
let h14:=f1 (R e39 h20) (L e33 h12);
B (L e52 h19) (L e40 h14) (L e1 h0)) (fun h20=>let h24:=f0 (L e53 h20) (L e41 h15);
let h13:=f2 (R e37 h24) (R e38 h27);
let h14:=f0 (R e39 h20) (L e36 h13);
let h12:=f2 (R e33 h14) (R e35 h27);
let h22:=f1 (L e40 h14) (L e1 h0);
let h19:=f0 (R e52 h22) (L e34 h12);
let h9:=f1 (R e27 h19) (L e0 h0);
let h18:=f2 (R e49 h19) (R e51 h27);
let h23:=f0 (L e28 h9) (L e50 h18);
let h25:=f1 (L e57 h23) (L e11 h3);
let h32:=f2 (L e58 h23) (L e62 h27);
let h2:=f0 (R e8 h25) (R e10 h32);
let h8:=f2 (L e7 h2) (R e25 h10);
let h30:=f1 (L e9 h2) (L e13 h3);
let h16:=f0 (R e46 h30) (L e26 h8);
let h26:=f2 (L e44 h16) (R e60 h27);
let h29:=f1 (L e45 h16) (L e15 h4);
B (L e59 h24) (L e66 h29) (L e61 h26))))))))))
  )
