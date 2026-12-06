theorem PEqualNP.Outside.L_lib_27319 : (∀ (E : List (Nat × Nat)),
  E = [(0, 1), (0, 9), (0, 21), (0, 24), (1, 2), (1, 6), (1, 25), (2, 14), (2, 18), (2, 23), (3, 10), (3, 16), (3, 20), (4, 10), (4, 13), (4, 16), (5, 9), (5, 10), (5, 20), (5, 21), (6, 8), (6, 9), (6, 17), (6, 23), (6, 27), (7, 11), (7, 17), (7, 19), (7, 25), (8, 27), (9, 26), (10, 14), (11, 12), (11, 18), (11, 22), (12, 13), (12, 16), (13, 14), (13, 18), (14, 21), (15, 16), (15, 19), (15, 20), (16, 22), (17, 24), (17, 26), (18, 25), (19, 22), (19, 26), (20, 26), (21, 23), (23, 24), (24, 25)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 6) (col 27) (col v)
  have e0 : c 0 ≠ c 1 := perm_ne he24 he0
  have e1 : c 0 ≠ c 9 := perm_ne he24 he1
  have e2 : c 0 ≠ c 21 := perm_ne he24 he2
  have e3 : c 0 ≠ c 24 := perm_ne he24 he3
  have e4 : c 1 ≠ c 2 := perm_ne he24 he4
  have e5 : c 1 ≠ c 6 := perm_ne he24 he5
  have e6 : c 1 ≠ c 25 := perm_ne he24 he6
  have e7 : c 2 ≠ c 14 := perm_ne he24 he7
  have e8 : c 2 ≠ c 18 := perm_ne he24 he8
  have e9 : c 2 ≠ c 23 := perm_ne he24 he9
  have e10 : c 3 ≠ c 10 := perm_ne he24 he10
  have e11 : c 3 ≠ c 16 := perm_ne he24 he11
  have e12 : c 3 ≠ c 20 := perm_ne he24 he12
  have e13 : c 4 ≠ c 10 := perm_ne he24 he13
  have e14 : c 4 ≠ c 13 := perm_ne he24 he14
  have e15 : c 4 ≠ c 16 := perm_ne he24 he15
  have e16 : c 5 ≠ c 9 := perm_ne he24 he16
  have e17 : c 5 ≠ c 10 := perm_ne he24 he17
  have e18 : c 5 ≠ c 20 := perm_ne he24 he18
  have e19 : c 5 ≠ c 21 := perm_ne he24 he19
  have e20 : c 6 ≠ c 8 := perm_ne he24 he20
  have e21 : c 6 ≠ c 9 := perm_ne he24 he21
  have e22 : c 6 ≠ c 17 := perm_ne he24 he22
  have e23 : c 6 ≠ c 23 := perm_ne he24 he23
  have e25 : c 7 ≠ c 11 := perm_ne he24 he25
  have e26 : c 7 ≠ c 17 := perm_ne he24 he26
  have e27 : c 7 ≠ c 19 := perm_ne he24 he27
  have e28 : c 7 ≠ c 25 := perm_ne he24 he28
  have e29 : c 8 ≠ c 27 := perm_ne he24 he29
  have e30 : c 9 ≠ c 26 := perm_ne he24 he30
  have e31 : c 10 ≠ c 14 := perm_ne he24 he31
  have e32 : c 11 ≠ c 12 := perm_ne he24 he32
  have e33 : c 11 ≠ c 18 := perm_ne he24 he33
  have e34 : c 11 ≠ c 22 := perm_ne he24 he34
  have e35 : c 12 ≠ c 13 := perm_ne he24 he35
  have e36 : c 12 ≠ c 16 := perm_ne he24 he36
  have e37 : c 13 ≠ c 14 := perm_ne he24 he37
  have e38 : c 13 ≠ c 18 := perm_ne he24 he38
  have e39 : c 14 ≠ c 21 := perm_ne he24 he39
  have e40 : c 15 ≠ c 16 := perm_ne he24 he40
  have e41 : c 15 ≠ c 19 := perm_ne he24 he41
  have e42 : c 15 ≠ c 20 := perm_ne he24 he42
  have e43 : c 16 ≠ c 22 := perm_ne he24 he43
  have e44 : c 17 ≠ c 24 := perm_ne he24 he44
  have e45 : c 17 ≠ c 26 := perm_ne he24 he45
  have e46 : c 18 ≠ c 25 := perm_ne he24 he46
  have e47 : c 19 ≠ c 22 := perm_ne he24 he47
  have e48 : c 19 ≠ c 26 := perm_ne he24 he48
  have e49 : c 20 ≠ c 26 := perm_ne he24 he49
  have e50 : c 21 ≠ c 23 := perm_ne he24 he50
  have e51 : c 23 ≠ c 24 := perm_ne he24 he51
  have e52 : c 24 ≠ c 25 := perm_ne he24 he52
  have h6 : c 6 = 0 := perm_a _ _
  have h27 : c 27 = 1 := perm_b he24
  exact (
let h8:=f2 (L e20 h6) (R e29 h27);
s12 (R e5 h6) (fun h1=>s02 (R e0 h1) (fun h0=>s12 (L e22 h6) (fun h17=>let h24:=f2 (L e3 h0) (L e44 h17);
let h25:=f0 (L e6 h1) (L e52 h24);
let h7:=f2 (R e28 h25) (R e26 h17);
let h23:=f1 (L e23 h6) (R e51 h24);
let h21:=f2 (L e2 h0) (R e50 h23);
s01 (R e19 h21) (fun h5=>s12 (L e17 h5) (fun h10=>let h14:=f0 (L e31 h10) (R e39 h21);
let h2:=f2 (R e7 h14) (L e4 h1);
let h18:=f1 (R e46 h25) (L e8 h2);
let h11:=f0 (R e33 h18) (L e25 h7);
let h13:=f2 (R e37 h14) (R e38 h18);
let h4:=f0 (R e13 h10) (R e14 h13);
let h12:=f1 (L e32 h11) (R e35 h13);
let h16:=f2 (L e15 h4) (L e36 h12);
let h22:=f1 (L e34 h11) (L e43 h16);
let h3:=f0 (R e10 h10) (R e11 h16);
let h19:=f0 (R e47 h22) (L e27 h7);
let h26:=f2 (L e48 h19) (L e45 h17);
let h9:=f1 (L e1 h0) (R e30 h26);
let h15:=f1 (R e41 h19) (R e40 h16);
B (L e12 h3) (L e42 h15) (R e49 h26)) (fun h10=>s01 (L e25 h7) (fun h11=>s01 (L e27 h7) (fun h19=>let h26:=f2 (L e48 h19) (L e45 h17);
let h9:=f1 (L e1 h0) (R e30 h26);
let h20:=f1 (L e18 h5) (R e49 h26);
let h3:=f0 (R e12 h20) (R e10 h10);
let h15:=f2 (R e41 h19) (R e42 h20);
let h16:=f1 (L e11 h3) (L e40 h15);
let h22:=f2 (L e34 h11) (L e43 h16);
let h4:=f0 (R e15 h16) (R e13 h10);
let h12:=f2 (L e32 h11) (R e36 h16);
let h13:=f1 (L e14 h4) (L e35 h12);
let h14:=f0 (L e37 h13) (L e31 h10);
let h18:=f2 (L e33 h11) (L e38 h13);
B (R e7 h14) (L e4 h1) (R e8 h18)) (fun h19=>let h22:=f2 (L e34 h11) (L e47 h19);
s01 (R e43 h22) (fun h16=>let h3:=f1 (R e11 h16) (R e10 h10);
let h4:=f1 (R e15 h16) (R e13 h10);
let h15:=f2 (R e40 h16) (R e41 h19);
B (L e18 h5) (L e12 h3) (L e42 h15)) (fun h16=>let h3:=f0 (R e11 h16) (R e10 h10);
let h4:=f0 (R e15 h16) (R e13 h10);
let h12:=f2 (L e32 h11) (R e36 h16);
let h13:=f1 (L e14 h4) (L e35 h12);
let h14:=f0 (L e37 h13) (L e31 h10);
let h18:=f2 (L e33 h11) (L e38 h13);
B (R e7 h14) (L e4 h1) (R e8 h18)))) (fun h11=>let h18:=f2 (R e46 h25) (L e33 h11);
let h2:=f0 (L e4 h1) (R e8 h18);
let h14:=f1 (L e7 h2) (L e31 h10);
let h13:=f0 (R e37 h14) (R e38 h18);
let h4:=f1 (R e14 h13) (R e13 h10);
let h12:=f2 (R e35 h13) (L e32 h11);
let h16:=f0 (L e15 h4) (L e36 h12);
let h22:=f2 (L e43 h16) (L e34 h11);
let h3:=f1 (R e11 h16) (R e10 h10);
let h20:=f2 (L e18 h5) (L e12 h3);
let h26:=f0 (L e45 h17) (L e49 h20);
let h15:=f1 (R e40 h16) (R e42 h20);
B (R e48 h26) (L e41 h15) (L e27 h7)))) (fun h5=>let h9:=f2 (L e1 h0) (L e16 h5);
let h26:=f0 (L e45 h17) (L e30 h9);
let h19:=f1 (R e48 h26) (L e27 h7);
let h20:=f2 (R e49 h26) (L e18 h5);
let h15:=f0 (R e41 h19) (R e42 h20);
s01 (L e25 h7) (fun h11=>let h22:=f2 (L e34 h11) (L e47 h19);
let h16:=f1 (L e40 h15) (R e43 h22);
let h3:=f0 (R e11 h16) (R e12 h20);
let h10:=f2 (L e10 h3) (L e17 h5);
let h12:=f2 (L e32 h11) (R e36 h16);
let h4:=f0 (R e15 h16) (R e13 h10);
let h13:=f1 (L e14 h4) (L e35 h12);
let h14:=f0 (L e37 h13) (L e31 h10);
let h18:=f2 (L e33 h11) (L e38 h13);
B (R e7 h14) (L e4 h1) (R e8 h18)) (fun h11=>let h18:=f2 (R e46 h25) (L e33 h11);
let h2:=f0 (L e4 h1) (R e8 h18);
let h14:=f1 (L e7 h2) (R e39 h21);
let h13:=f0 (R e37 h14) (R e38 h18);
let h12:=f2 (R e35 h13) (L e32 h11);
let h16:=f1 (L e40 h15) (L e36 h12);
let h3:=f0 (R e11 h16) (R e12 h20);
let h4:=f2 (R e14 h13) (R e15 h16);
B (L e10 h3) (L e17 h5) (L e13 h4)))) (fun h17=>let h24:=f1 (L e3 h0) (L e44 h17);
let h23:=f2 (L e23 h6) (R e51 h24);
let h2:=f0 (L e4 h1) (R e9 h23);
let h21:=f1 (L e2 h0) (R e50 h23);
let h14:=f2 (L e7 h2) (R e39 h21);
s01 (R e26 h17) (fun h7=>let h25:=f2 (L e28 h7) (L e6 h1);
let h18:=f1 (L e8 h2) (R e46 h25);
let h11:=f2 (L e25 h7) (R e33 h18);
let h13:=f0 (R e38 h18) (R e37 h14);
let h12:=f1 (R e35 h13) (L e32 h11);
s01 (R e31 h14) (fun h10=>let h5:=f2 (R e17 h10) (R e19 h21);
let h9:=f1 (L e1 h0) (L e16 h5);
let h26:=f0 (L e30 h9) (L e45 h17);
let h20:=f1 (R e49 h26) (L e18 h5);
let h3:=f2 (R e10 h10) (R e12 h20);
let h16:=f0 (L e36 h12) (L e11 h3);
let h22:=f1 (L e43 h16) (L e34 h11);
let h15:=f2 (R e40 h16) (R e42 h20);
B (L e27 h7) (R e47 h22) (L e41 h15)) (fun h10=>let h4:=f2 (R e14 h13) (R e13 h10);
let h16:=f0 (L e36 h12) (L e15 h4);
let h22:=f1 (L e43 h16) (L e34 h11);
let h3:=f2 (R e11 h16) (R e10 h10);
let h19:=f2 (L e27 h7) (R e47 h22);
let h15:=f1 (R e40 h16) (R e41 h19);
let h20:=f0 (L e42 h15) (L e12 h3);
let h26:=f1 (L e49 h20) (L e45 h17);
let h5:=f2 (R e18 h20) (R e17 h10);
B (L e1 h0) (R e30 h26) (L e16 h5))) (fun h7=>s01 (R e31 h14) (fun h10=>let h5:=f2 (R e17 h10) (R e19 h21);
let h9:=f1 (L e1 h0) (L e16 h5);
let h26:=f0 (L e30 h9) (L e45 h17);
let h19:=f2 (R e48 h26) (L e27 h7);
let h20:=f1 (R e49 h26) (L e18 h5);
let h3:=f2 (R e10 h10) (R e12 h20);
let h15:=f0 (R e42 h20) (R e41 h19);
let h16:=f1 (L e40 h15) (L e11 h3);
let h22:=f0 (L e43 h16) (L e47 h19);
let h4:=f2 (R e13 h10) (R e15 h16);
let h11:=f2 (R e34 h22) (L e25 h7);
let h12:=f0 (R e36 h16) (L e32 h11);
let h13:=f1 (L e35 h12) (L e14 h4);
B (L e8 h2) (L e38 h13) (L e33 h11)) (fun h10=>s02 (L e27 h7) (fun h19=>let h26:=f1 (L e48 h19) (L e45 h17);
let h9:=f2 (L e1 h0) (R e30 h26);
let h5:=f0 (R e17 h10) (R e16 h9);
let h20:=f2 (L e18 h5) (R e49 h26);
let h3:=f0 (R e10 h10) (R e12 h20);
let h15:=f1 (R e41 h19) (R e42 h20);
let h16:=f2 (L e11 h3) (L e40 h15);
let h22:=f1 (L e47 h19) (L e43 h16);
let h4:=f0 (R e13 h10) (R e15 h16);
let h13:=f1 (L e14 h4) (R e37 h14);
let h18:=f2 (L e8 h2) (L e38 h13);
let h25:=f0 (L e6 h1) (L e46 h18);
let h11:=f0 (L e25 h7) (R e33 h18);
B (L e32 h11) (R e35 h13) (R e36 h16)) (fun h19=>s02 (L e25 h7) (fun h11=>let h22:=f1 (L e34 h11) (L e47 h19);
s02 (R e43 h22) (fun h16=>let h3:=f2 (R e11 h16) (R e10 h10);
let h4:=f2 (R e15 h16) (R e13 h10);
let h15:=f1 (R e40 h16) (R e41 h19);
let h20:=f0 (L e42 h15) (L e12 h3);
let h26:=f1 (L e49 h20) (L e45 h17);
let h5:=f2 (R e18 h20) (R e17 h10);
B (L e1 h0) (R e30 h26) (L e16 h5)) (fun h16=>let h3:=f0 (R e10 h10) (R e11 h16);
let h4:=f0 (R e13 h10) (R e15 h16);
let h12:=f1 (L e32 h11) (R e36 h16);
B (L e14 h4) (L e35 h12) (R e37 h14))) (fun h11=>let h18:=f1 (L e8 h2) (L e33 h11);
let h13:=f0 (R e38 h18) (R e37 h14);
let h4:=f2 (R e14 h13) (R e13 h10);
let h12:=f1 (R e35 h13) (L e32 h11);
let h16:=f0 (L e36 h12) (L e15 h4);
let h22:=f1 (L e43 h16) (L e34 h11);
let h3:=f2 (R e11 h16) (R e10 h10);
let h15:=f1 (R e40 h16) (R e41 h19);
let h20:=f0 (L e42 h15) (L e12 h3);
let h26:=f1 (L e49 h20) (L e45 h17);
let h5:=f2 (R e18 h20) (R e17 h10);
B (L e1 h0) (R e30 h26) (L e16 h5))))))) (fun h0=>let h9:=f1 (L e21 h6) (L e1 h0);
s02 (L e4 h1) (fun h2=>s12 (L e8 h2) (fun h18=>s02 (R e16 h9) (fun h5=>let h21:=f1 (L e19 h5) (L e2 h0);
let h23:=f2 (L e9 h2) (L e50 h21);
let h14:=f2 (L e7 h2) (R e39 h21);
let h10:=f1 (L e17 h5) (R e31 h14);
let h13:=f0 (R e38 h18) (R e37 h14);
let h4:=f2 (R e14 h13) (R e13 h10);
s12 (L e22 h6) (fun h17=>let h24:=f0 (L e44 h17) (L e3 h0);
let h25:=f2 (L e52 h24) (L e6 h1);
let h7:=f0 (R e26 h17) (R e28 h25);
let h11:=f2 (L e25 h7) (R e33 h18);
let h12:=f1 (R e35 h13) (L e32 h11);
let h16:=f0 (L e36 h12) (L e15 h4);
let h22:=f1 (L e43 h16) (L e34 h11);
let h3:=f2 (R e11 h16) (R e10 h10);
let h19:=f2 (L e27 h7) (R e47 h22);
let h20:=f1 (L e18 h5) (L e12 h3);
let h26:=f0 (L e30 h9) (L e48 h19);
B (R e40 h16) (R e42 h20) (R e41 h19)) (fun h17=>let h26:=f0 (L e30 h9) (L e45 h17);
s01 (L e15 h4) (fun h16=>let h3:=f2 (R e11 h16) (R e10 h10);
let h20:=f1 (L e18 h5) (L e12 h3);
let h15:=f2 (R e40 h16) (R e42 h20);
let h19:=f1 (R e48 h26) (L e41 h15);
let h22:=f2 (L e43 h16) (L e47 h19);
let h7:=f0 (R e27 h19) (R e26 h17);
B (L e25 h7) (R e33 h18) (R e34 h22)) (fun h16=>let h12:=f2 (R e35 h13) (R e36 h16);
let h11:=f0 (R e33 h18) (R e32 h12);
let h22:=f2 (L e34 h11) (L e43 h16);
let h7:=f1 (R e25 h11) (R e26 h17);
B (R e48 h26) (L e27 h7) (R e47 h22)))) (fun h5=>s01 (L e18 h5) (fun h20=>let h26:=f2 (L e49 h20) (L e30 h9);
let h17:=f1 (L e22 h6) (R e45 h26);
let h24:=f0 (L e44 h17) (L e3 h0);
let h25:=f2 (L e52 h24) (L e6 h1);
let h7:=f0 (R e26 h17) (R e28 h25);
let h11:=f2 (L e25 h7) (R e33 h18);
let h19:=f1 (L e27 h7) (R e48 h26);
let h22:=f0 (L e47 h19) (L e34 h11);
let h15:=f2 (R e42 h20) (R e41 h19);
let h16:=f1 (R e43 h22) (L e40 h15);
let h3:=f2 (R e12 h20) (R e11 h16);
let h12:=f0 (R e36 h16) (L e32 h11);
let h13:=f2 (L e35 h12) (R e38 h18);
let h14:=f1 (L e7 h2) (L e37 h13);
let h21:=f0 (L e39 h14) (L e2 h0);
let h4:=f0 (R e15 h16) (R e14 h13);
B (L e13 h4) (R e31 h14) (L e10 h3)) (fun h20=>s02 (R e38 h18) (fun h13=>s02 (L e6 h1) (fun h25=>let h24:=f1 (R e52 h25) (L e3 h0);
let h17:=f2 (L e22 h6) (R e44 h24);
let h23:=f2 (L e9 h2) (R e51 h24);
let h26:=f0 (L e30 h9) (L e45 h17);
let h7:=f1 (R e28 h25) (R e26 h17);
let h19:=f2 (R e48 h26) (L e27 h7);
let h15:=f0 (R e42 h20) (R e41 h19);
s12 (L e40 h15) (fun h16=>let h4:=f2 (R e14 h13) (R e15 h16);
let h12:=f2 (R e35 h13) (R e36 h16);
let h22:=f0 (L e43 h16) (L e47 h19);
B (R e34 h22) (L e25 h7) (R e32 h12)) (fun h16=>let h3:=f0 (R e12 h20) (R e11 h16);
let h4:=f1 (R e14 h13) (R e15 h16);
B (L e10 h3) (L e13 h4) (L e17 h5))) (fun h25=>s02 (R e33 h18) (fun h11=>let h7:=f1 (R e25 h11) (R e28 h25);
let h17:=f2 (L e22 h6) (L e26 h7);
let h26:=f0 (L e30 h9) (L e45 h17);
let h19:=f2 (R e48 h26) (L e27 h7);
let h22:=f1 (L e34 h11) (L e47 h19);
let h15:=f0 (R e42 h20) (R e41 h19);
let h16:=f2 (L e40 h15) (R e43 h22);
let h3:=f0 (R e12 h20) (R e11 h16);
let h4:=f1 (R e14 h13) (R e15 h16);
B (L e10 h3) (L e13 h4) (L e17 h5)) (fun h11=>let h12:=f1 (R e35 h13) (L e32 h11);
s02 (L e36 h12) (fun h16=>let h3:=f2 (R e11 h16) (R e12 h20);
let h15:=f2 (R e40 h16) (R e42 h20);
let h22:=f1 (L e43 h16) (L e34 h11);
let h19:=f0 (R e47 h22) (L e41 h15);
let h26:=f2 (L e48 h19) (L e30 h9);
let h7:=f1 (R e27 h19) (R e25 h11);
B (L e22 h6) (L e26 h7) (R e45 h26)) (fun h16=>let h3:=f0 (R e12 h20) (R e11 h16);
let h4:=f1 (R e14 h13) (R e15 h16);
B (L e10 h3) (L e13 h4) (L e17 h5))))) (fun h13=>let h14:=f1 (L e7 h2) (L e37 h13);
let h21:=f0 (L e39 h14) (L e2 h0);
let h10:=f0 (R e31 h14) (L e17 h5);
let h3:=f2 (R e10 h10) (R e12 h20);
let h4:=f1 (R e13 h10) (R e14 h13);
let h16:=f0 (L e15 h4) (L e11 h3);
let h12:=f1 (R e36 h16) (R e35 h13);
let h15:=f2 (R e40 h16) (R e42 h20);
s12 (L e22 h6) (fun h17=>let h24:=f0 (L e44 h17) (L e3 h0);
let h25:=f2 (L e52 h24) (L e6 h1);
let h7:=f0 (R e26 h17) (R e28 h25);
let h11:=f2 (L e25 h7) (R e32 h12);
let h19:=f1 (L e27 h7) (L e41 h15);
B (L e43 h16) (L e47 h19) (L e34 h11)) (fun h17=>let h26:=f0 (L e30 h9) (L e45 h17);
let h19:=f1 (R e48 h26) (L e41 h15);
let h22:=f2 (L e43 h16) (L e47 h19);
let h7:=f0 (R e27 h19) (R e26 h17);
B (L e25 h7) (R e32 h12) (R e34 h22)))))) (fun h18=>let h25:=f0 (L e6 h1) (L e46 h18);
let h24:=f1 (R e52 h25) (L e3 h0);
let h17:=f2 (L e22 h6) (R e44 h24);
let h23:=f2 (L e9 h2) (R e51 h24);
let h26:=f0 (L e30 h9) (L e45 h17);
let h7:=f1 (R e28 h25) (R e26 h17);
let h11:=f0 (L e25 h7) (R e33 h18);
let h19:=f2 (R e48 h26) (L e27 h7);
let h22:=f1 (L e34 h11) (L e47 h19);
s12 (R e49 h26) (fun h20=>let h15:=f0 (R e42 h20) (R e41 h19);
let h16:=f2 (L e40 h15) (R e43 h22);
let h3:=f0 (R e12 h20) (R e11 h16);
let h12:=f1 (L e32 h11) (R e36 h16);
let h13:=f0 (L e35 h12) (R e38 h18);
let h4:=f1 (R e14 h13) (R e15 h16);
let h10:=f2 (L e10 h3) (L e13 h4);
let h14:=f1 (L e7 h2) (L e31 h10);
let h21:=f0 (L e39 h14) (L e2 h0);
B (R e19 h21) (R e16 h9) (R e17 h10)) (fun h20=>let h5:=f0 (R e16 h9) (R e18 h20);
let h21:=f1 (L e19 h5) (L e2 h0);
let h14:=f2 (L e7 h2) (R e39 h21);
let h10:=f1 (L e17 h5) (R e31 h14);
let h3:=f0 (R e10 h10) (R e12 h20);
let h16:=f2 (L e11 h3) (R e43 h22);
let h4:=f0 (R e13 h10) (R e15 h16);
let h12:=f1 (L e32 h11) (R e36 h16);
B (L e14 h4) (L e35 h12) (R e37 h14)))) (fun h2=>let h23:=f1 (L e23 h6) (L e9 h2);
let h24:=f0 (L e51 h23) (L e3 h0);
let h25:=f2 (L e52 h24) (L e6 h1);
let h21:=f0 (R e50 h23) (L e2 h0);
let h5:=f2 (R e19 h21) (R e16 h9);
let h14:=f1 (R e39 h21) (L e7 h2);
let h10:=f0 (R e31 h14) (L e17 h5);
s01 (R e28 h25) (fun h7=>s12 (L e25 h7) (fun h11=>let h18:=f0 (L e33 h11) (L e8 h2);
let h13:=f2 (R e38 h18) (R e37 h14);
let h4:=f1 (R e13 h10) (R e14 h13);
let h12:=f0 (L e32 h11) (R e35 h13);
let h16:=f2 (L e36 h12) (L e15 h4);
let h22:=f0 (L e34 h11) (L e43 h16);
let h3:=f1 (R e10 h10) (R e11 h16);
let h20:=f0 (L e12 h3) (L e18 h5);
let h26:=f2 (L e49 h20) (L e30 h9);
let h15:=f1 (R e42 h20) (R e40 h16);
let h17:=f1 (L e22 h6) (R e45 h26);
B (L e27 h7) (L e41 h15) (R e48 h26)) (fun h11=>s12 (L e27 h7) (fun h19=>let h22:=f0 (L e47 h19) (L e34 h11);
s12 (R e43 h22) (fun h16=>let h3:=f2 (R e10 h10) (R e11 h16);
let h4:=f2 (R e13 h10) (R e15 h16);
let h12:=f0 (R e36 h16) (L e32 h11);
B (L e35 h12) (R e37 h14) (L e14 h4)) (fun h16=>let h3:=f1 (R e10 h10) (R e11 h16);
let h4:=f1 (R e13 h10) (R e15 h16);
let h15:=f0 (R e41 h19) (R e40 h16);
B (L e42 h15) (L e12 h3) (L e18 h5))) (fun h19=>let h26:=f0 (L e30 h9) (L e48 h19);
let h20:=f1 (R e49 h26) (L e18 h5);
let h3:=f2 (R e10 h10) (R e12 h20);
let h15:=f0 (R e42 h20) (R e41 h19);
let h16:=f1 (L e40 h15) (L e11 h3);
let h22:=f0 (L e43 h16) (L e34 h11);
let h4:=f2 (R e13 h10) (R e15 h16);
let h12:=f0 (R e36 h16) (L e32 h11);
B (L e35 h12) (R e37 h14) (L e14 h4)))) (fun h7=>let h17:=f2 (L e22 h6) (L e26 h7);
let h26:=f0 (L e30 h9) (L e45 h17);
let h19:=f2 (R e48 h26) (L e27 h7);
let h20:=f1 (R e49 h26) (L e18 h5);
let h3:=f2 (R e10 h10) (R e12 h20);
let h15:=f0 (R e42 h20) (R e41 h19);
let h16:=f1 (L e40 h15) (L e11 h3);
let h22:=f0 (L e43 h16) (L e47 h19);
let h4:=f2 (R e13 h10) (R e15 h16);
let h11:=f2 (R e34 h22) (L e25 h7);
let h12:=f0 (R e36 h16) (L e32 h11);
B (L e35 h12) (R e37 h14) (L e14 h4))))) (fun h1=>s01 (R e0 h1) (fun h0=>s12 (L e22 h6) (fun h17=>let h24:=f2 (L e3 h0) (L e44 h17);
let h23:=f1 (L e23 h6) (R e51 h24);
let h2:=f0 (R e9 h23) (L e4 h1);
let h21:=f2 (L e2 h0) (R e50 h23);
let h14:=f1 (L e7 h2) (R e39 h21);
s02 (R e26 h17) (fun h7=>let h25:=f1 (L e28 h7) (L e6 h1);
let h18:=f2 (L e8 h2) (R e46 h25);
let h11:=f1 (L e25 h7) (R e33 h18);
let h13:=f0 (R e37 h14) (R e38 h18);
let h12:=f2 (R e35 h13) (L e32 h11);
s02 (R e31 h14) (fun h10=>let h5:=f1 (R e17 h10) (R e19 h21);
let h9:=f2 (L e1 h0) (L e16 h5);
let h26:=f0 (L e45 h17) (L e30 h9);
let h20:=f2 (R e49 h26) (L e18 h5);
let h3:=f1 (R e10 h10) (R e12 h20);
let h16:=f0 (L e11 h3) (L e36 h12);
let h22:=f2 (L e43 h16) (L e34 h11);
let h15:=f1 (R e40 h16) (R e42 h20);
B (L e27 h7) (L e41 h15) (R e47 h22)) (fun h10=>let h4:=f1 (R e14 h13) (R e13 h10);
let h16:=f0 (L e15 h4) (L e36 h12);
let h22:=f2 (L e43 h16) (L e34 h11);
let h3:=f1 (R e11 h16) (R e10 h10);
let h19:=f1 (L e27 h7) (R e47 h22);
let h15:=f2 (R e40 h16) (R e41 h19);
let h20:=f0 (L e12 h3) (L e42 h15);
let h26:=f2 (L e49 h20) (L e45 h17);
let h5:=f1 (R e18 h20) (R e17 h10);
B (L e1 h0) (L e16 h5) (R e30 h26))) (fun h7=>s02 (R e31 h14) (fun h10=>let h5:=f1 (R e17 h10) (R e19 h21);
let h9:=f2 (L e1 h0) (L e16 h5);
let h26:=f0 (L e45 h17) (L e30 h9);
let h19:=f1 (R e48 h26) (L e27 h7);
let h20:=f2 (R e49 h26) (L e18 h5);
let h3:=f1 (R e10 h10) (R e12 h20);
let h15:=f0 (R e41 h19) (R e42 h20);
let h16:=f2 (L e40 h15) (L e11 h3);
let h22:=f0 (L e47 h19) (L e43 h16);
let h4:=f1 (R e13 h10) (R e15 h16);
let h11:=f1 (R e34 h22) (L e25 h7);
let h12:=f0 (L e32 h11) (R e36 h16);
let h13:=f2 (L e35 h12) (L e14 h4);
B (L e8 h2) (L e33 h11) (L e38 h13)) (fun h10=>s01 (L e27 h7) (fun h19=>let h26:=f2 (L e48 h19) (L e45 h17);
let h9:=f1 (L e1 h0) (R e30 h26);
let h5:=f0 (R e16 h9) (R e17 h10);
let h20:=f1 (L e18 h5) (R e49 h26);
let h3:=f0 (R e12 h20) (R e10 h10);
let h15:=f2 (R e41 h19) (R e42 h20);
let h16:=f1 (L e11 h3) (L e40 h15);
let h22:=f2 (L e47 h19) (L e43 h16);
let h4:=f0 (R e15 h16) (R e13 h10);
let h13:=f2 (L e14 h4) (R e37 h14);
let h18:=f1 (L e8 h2) (L e38 h13);
let h25:=f0 (L e46 h18) (L e6 h1);
let h11:=f0 (R e33 h18) (L e25 h7);
B (L e32 h11) (R e36 h16) (R e35 h13)) (fun h19=>s01 (L e25 h7) (fun h11=>let h22:=f2 (L e34 h11) (L e47 h19);
s01 (R e43 h22) (fun h16=>let h3:=f1 (R e11 h16) (R e10 h10);
let h4:=f1 (R e15 h16) (R e13 h10);
let h15:=f2 (R e40 h16) (R e41 h19);
let h20:=f0 (L e12 h3) (L e42 h15);
let h26:=f2 (L e49 h20) (L e45 h17);
let h5:=f1 (R e18 h20) (R e17 h10);
B (L e1 h0) (L e16 h5) (R e30 h26)) (fun h16=>let h3:=f0 (R e11 h16) (R e10 h10);
let h4:=f0 (R e15 h16) (R e13 h10);
let h12:=f2 (L e32 h11) (R e36 h16);
B (L e14 h4) (R e37 h14) (L e35 h12))) (fun h11=>let h18:=f2 (L e8 h2) (L e33 h11);
let h13:=f0 (R e37 h14) (R e38 h18);
let h4:=f1 (R e14 h13) (R e13 h10);
let h12:=f2 (R e35 h13) (L e32 h11);
let h16:=f0 (L e15 h4) (L e36 h12);
let h22:=f2 (L e43 h16) (L e34 h11);
let h3:=f1 (R e11 h16) (R e10 h10);
let h15:=f2 (R e40 h16) (R e41 h19);
let h20:=f0 (L e12 h3) (L e42 h15);
let h26:=f2 (L e49 h20) (L e45 h17);
let h5:=f1 (R e18 h20) (R e17 h10);
B (L e1 h0) (L e16 h5) (R e30 h26)))))) (fun h17=>let h24:=f1 (L e3 h0) (L e44 h17);
let h25:=f0 (L e52 h24) (L e6 h1);
let h7:=f1 (R e28 h25) (R e26 h17);
let h23:=f2 (L e23 h6) (R e51 h24);
let h21:=f1 (L e2 h0) (R e50 h23);
s02 (R e19 h21) (fun h5=>s12 (L e17 h5) (fun h10=>s02 (L e25 h7) (fun h11=>s02 (L e27 h7) (fun h19=>let h26:=f1 (L e48 h19) (L e45 h17);
let h9:=f2 (L e1 h0) (R e30 h26);
let h20:=f2 (L e18 h5) (R e49 h26);
let h3:=f0 (R e10 h10) (R e12 h20);
let h15:=f1 (R e41 h19) (R e42 h20);
let h16:=f2 (L e11 h3) (L e40 h15);
let h22:=f1 (L e34 h11) (L e43 h16);
let h4:=f0 (R e13 h10) (R e15 h16);
let h12:=f1 (L e32 h11) (R e36 h16);
let h13:=f2 (L e14 h4) (L e35 h12);
let h14:=f0 (L e31 h10) (L e37 h13);
let h18:=f1 (L e33 h11) (L e38 h13);
B (R e7 h14) (R e8 h18) (L e4 h1)) (fun h19=>let h22:=f1 (L e34 h11) (L e47 h19);
s02 (R e43 h22) (fun h16=>let h3:=f2 (R e11 h16) (R e10 h10);
let h4:=f2 (R e15 h16) (R e13 h10);
let h15:=f1 (R e40 h16) (R e41 h19);
B (L e18 h5) (L e42 h15) (L e12 h3)) (fun h16=>let h3:=f0 (R e10 h10) (R e11 h16);
let h4:=f0 (R e13 h10) (R e15 h16);
let h12:=f1 (L e32 h11) (R e36 h16);
let h13:=f2 (L e14 h4) (L e35 h12);
let h14:=f0 (L e31 h10) (L e37 h13);
let h18:=f1 (L e33 h11) (L e38 h13);
B (R e7 h14) (R e8 h18) (L e4 h1)))) (fun h11=>let h18:=f1 (R e46 h25) (L e33 h11);
let h2:=f0 (R e8 h18) (L e4 h1);
let h14:=f2 (L e7 h2) (L e31 h10);
let h13:=f0 (R e38 h18) (R e37 h14);
let h4:=f2 (R e14 h13) (R e13 h10);
let h12:=f1 (R e35 h13) (L e32 h11);
let h16:=f0 (L e36 h12) (L e15 h4);
let h22:=f1 (L e43 h16) (L e34 h11);
let h3:=f2 (R e11 h16) (R e10 h10);
let h20:=f1 (L e18 h5) (L e12 h3);
let h26:=f0 (L e49 h20) (L e45 h17);
let h15:=f2 (R e40 h16) (R e42 h20);
B (R e48 h26) (L e27 h7) (L e41 h15))) (fun h10=>let h14:=f0 (R e39 h21) (L e31 h10);
let h2:=f1 (R e7 h14) (L e4 h1);
let h18:=f2 (R e46 h25) (L e8 h2);
let h11:=f0 (L e25 h7) (R e33 h18);
let h13:=f1 (R e37 h14) (R e38 h18);
let h4:=f0 (R e14 h13) (R e13 h10);
let h12:=f2 (L e32 h11) (R e35 h13);
let h16:=f1 (L e15 h4) (L e36 h12);
let h22:=f2 (L e34 h11) (L e43 h16);
let h3:=f0 (R e11 h16) (R e10 h10);
let h19:=f0 (L e27 h7) (R e47 h22);
let h26:=f1 (L e48 h19) (L e45 h17);
let h9:=f2 (L e1 h0) (R e30 h26);
let h15:=f2 (R e41 h19) (R e40 h16);
B (L e12 h3) (R e49 h26) (L e42 h15))) (fun h5=>let h9:=f1 (L e1 h0) (L e16 h5);
let h26:=f0 (L e30 h9) (L e45 h17);
let h19:=f2 (R e48 h26) (L e27 h7);
let h20:=f1 (R e49 h26) (L e18 h5);
let h15:=f0 (R e42 h20) (R e41 h19);
s02 (L e25 h7) (fun h11=>let h22:=f1 (L e34 h11) (L e47 h19);
let h16:=f2 (L e40 h15) (R e43 h22);
let h3:=f0 (R e12 h20) (R e11 h16);
let h10:=f1 (L e10 h3) (L e17 h5);
let h12:=f1 (L e32 h11) (R e36 h16);
let h4:=f0 (R e13 h10) (R e15 h16);
let h13:=f2 (L e14 h4) (L e35 h12);
let h14:=f0 (L e31 h10) (L e37 h13);
let h18:=f1 (L e33 h11) (L e38 h13);
B (R e7 h14) (R e8 h18) (L e4 h1)) (fun h11=>let h18:=f1 (R e46 h25) (L e33 h11);
let h2:=f0 (R e8 h18) (L e4 h1);
let h14:=f2 (L e7 h2) (R e39 h21);
let h13:=f0 (R e38 h18) (R e37 h14);
let h12:=f1 (R e35 h13) (L e32 h11);
let h16:=f2 (L e40 h15) (L e36 h12);
let h3:=f0 (R e12 h20) (R e11 h16);
let h4:=f1 (R e14 h13) (R e15 h16);
B (L e10 h3) (L e13 h4) (L e17 h5))))) (fun h0=>let h9:=f2 (L e21 h6) (L e1 h0);
s01 (L e4 h1) (fun h2=>s12 (L e8 h2) (fun h18=>let h25:=f0 (L e46 h18) (L e6 h1);
let h24:=f2 (R e52 h25) (L e3 h0);
let h17:=f1 (L e22 h6) (R e44 h24);
let h23:=f1 (L e9 h2) (R e51 h24);
let h26:=f0 (L e45 h17) (L e30 h9);
let h7:=f2 (R e28 h25) (R e26 h17);
let h11:=f0 (R e33 h18) (L e25 h7);
let h19:=f1 (R e48 h26) (L e27 h7);
let h22:=f2 (L e34 h11) (L e47 h19);
s12 (R e49 h26) (fun h20=>let h5:=f0 (R e18 h20) (R e16 h9);
let h21:=f2 (L e19 h5) (L e2 h0);
let h14:=f1 (L e7 h2) (R e39 h21);
let h10:=f2 (L e17 h5) (R e31 h14);
let h3:=f0 (R e12 h20) (R e10 h10);
let h16:=f1 (L e11 h3) (R e43 h22);
let h4:=f0 (R e15 h16) (R e13 h10);
let h12:=f2 (L e32 h11) (R e36 h16);
B (L e14 h4) (R e37 h14) (L e35 h12)) (fun h20=>let h15:=f0 (R e41 h19) (R e42 h20);
let h16:=f1 (L e40 h15) (R e43 h22);
let h3:=f0 (R e11 h16) (R e12 h20);
let h12:=f2 (L e32 h11) (R e36 h16);
let h13:=f0 (R e38 h18) (L e35 h12);
let h4:=f2 (R e14 h13) (R e15 h16);
let h10:=f1 (L e10 h3) (L e13 h4);
let h14:=f2 (L e7 h2) (L e31 h10);
let h21:=f0 (L e2 h0) (L e39 h14);
B (R e19 h21) (R e17 h10) (R e16 h9))) (fun h18=>s01 (R e16 h9) (fun h5=>let h21:=f2 (L e19 h5) (L e2 h0);
let h23:=f1 (L e9 h2) (L e50 h21);
let h14:=f1 (L e7 h2) (R e39 h21);
let h10:=f2 (L e17 h5) (R e31 h14);
let h13:=f0 (R e37 h14) (R e38 h18);
let h4:=f1 (R e14 h13) (R e13 h10);
s12 (L e22 h6) (fun h17=>let h26:=f0 (L e45 h17) (L e30 h9);
s02 (L e15 h4) (fun h16=>let h3:=f1 (R e11 h16) (R e10 h10);
let h20:=f2 (L e18 h5) (L e12 h3);
let h15:=f1 (R e40 h16) (R e42 h20);
let h19:=f2 (R e48 h26) (L e41 h15);
let h22:=f1 (L e43 h16) (L e47 h19);
let h7:=f0 (R e26 h17) (R e27 h19);
B (L e25 h7) (R e34 h22) (R e33 h18)) (fun h16=>let h12:=f1 (R e35 h13) (R e36 h16);
let h11:=f0 (R e32 h12) (R e33 h18);
let h22:=f1 (L e34 h11) (L e43 h16);
let h7:=f2 (R e25 h11) (R e26 h17);
B (R e48 h26) (R e47 h22) (L e27 h7))) (fun h17=>let h24:=f0 (L e3 h0) (L e44 h17);
let h25:=f1 (L e52 h24) (L e6 h1);
let h7:=f0 (R e28 h25) (R e26 h17);
let h11:=f1 (L e25 h7) (R e33 h18);
let h12:=f2 (R e35 h13) (L e32 h11);
let h16:=f0 (L e15 h4) (L e36 h12);
let h22:=f2 (L e43 h16) (L e34 h11);
let h3:=f1 (R e11 h16) (R e10 h10);
let h19:=f1 (L e27 h7) (R e47 h22);
let h20:=f2 (L e18 h5) (L e12 h3);
let h26:=f0 (L e48 h19) (L e30 h9);
B (R e40 h16) (R e41 h19) (R e42 h20))) (fun h5=>s02 (L e18 h5) (fun h20=>let h26:=f1 (L e49 h20) (L e30 h9);
let h17:=f2 (L e22 h6) (R e45 h26);
let h24:=f0 (L e3 h0) (L e44 h17);
let h25:=f1 (L e52 h24) (L e6 h1);
let h7:=f0 (R e28 h25) (R e26 h17);
let h11:=f1 (L e25 h7) (R e33 h18);
let h19:=f2 (L e27 h7) (R e48 h26);
let h22:=f0 (L e34 h11) (L e47 h19);
let h15:=f1 (R e42 h20) (R e41 h19);
let h16:=f2 (R e43 h22) (L e40 h15);
let h3:=f1 (R e12 h20) (R e11 h16);
let h12:=f0 (L e32 h11) (R e36 h16);
let h13:=f1 (L e35 h12) (R e38 h18);
let h14:=f2 (L e7 h2) (L e37 h13);
let h21:=f0 (L e2 h0) (L e39 h14);
let h4:=f0 (R e14 h13) (R e15 h16);
B (L e13 h4) (L e10 h3) (R e31 h14)) (fun h20=>s01 (R e38 h18) (fun h13=>s01 (L e6 h1) (fun h25=>let h24:=f2 (R e52 h25) (L e3 h0);
let h17:=f1 (L e22 h6) (R e44 h24);
let h23:=f1 (L e9 h2) (R e51 h24);
let h26:=f0 (L e45 h17) (L e30 h9);
let h7:=f2 (R e28 h25) (R e26 h17);
let h19:=f1 (R e48 h26) (L e27 h7);
let h15:=f0 (R e41 h19) (R e42 h20);
s12 (L e40 h15) (fun h16=>let h3:=f0 (R e11 h16) (R e12 h20);
let h4:=f2 (R e14 h13) (R e15 h16);
B (L e10 h3) (L e17 h5) (L e13 h4)) (fun h16=>let h4:=f1 (R e14 h13) (R e15 h16);
let h12:=f1 (R e35 h13) (R e36 h16);
let h22:=f0 (L e47 h19) (L e43 h16);
B (R e34 h22) (R e32 h12) (L e25 h7))) (fun h25=>s01 (R e33 h18) (fun h11=>let h7:=f2 (R e25 h11) (R e28 h25);
let h17:=f1 (L e22 h6) (L e26 h7);
let h26:=f0 (L e45 h17) (L e30 h9);
let h19:=f1 (R e48 h26) (L e27 h7);
let h22:=f2 (L e34 h11) (L e47 h19);
let h15:=f0 (R e41 h19) (R e42 h20);
let h16:=f1 (L e40 h15) (R e43 h22);
let h3:=f0 (R e11 h16) (R e12 h20);
let h4:=f2 (R e14 h13) (R e15 h16);
B (L e10 h3) (L e17 h5) (L e13 h4)) (fun h11=>let h12:=f2 (R e35 h13) (L e32 h11);
s01 (L e36 h12) (fun h16=>let h3:=f1 (R e11 h16) (R e12 h20);
let h15:=f1 (R e40 h16) (R e42 h20);
let h22:=f2 (L e43 h16) (L e34 h11);
let h19:=f0 (L e41 h15) (R e47 h22);
let h26:=f1 (L e48 h19) (L e30 h9);
let h7:=f2 (R e27 h19) (R e25 h11);
B (L e22 h6) (R e45 h26) (L e26 h7)) (fun h16=>let h3:=f0 (R e11 h16) (R e12 h20);
let h4:=f2 (R e14 h13) (R e15 h16);
B (L e10 h3) (L e17 h5) (L e13 h4))))) (fun h13=>let h14:=f2 (L e7 h2) (L e37 h13);
let h21:=f0 (L e2 h0) (L e39 h14);
let h10:=f0 (L e17 h5) (R e31 h14);
let h3:=f1 (R e10 h10) (R e12 h20);
let h4:=f2 (R e13 h10) (R e14 h13);
let h16:=f0 (L e11 h3) (L e15 h4);
let h12:=f2 (R e36 h16) (R e35 h13);
let h15:=f1 (R e40 h16) (R e42 h20);
s12 (L e22 h6) (fun h17=>let h26:=f0 (L e45 h17) (L e30 h9);
let h19:=f2 (R e48 h26) (L e41 h15);
let h22:=f1 (L e43 h16) (L e47 h19);
let h7:=f0 (R e26 h17) (R e27 h19);
B (L e25 h7) (R e34 h22) (R e32 h12)) (fun h17=>let h24:=f0 (L e3 h0) (L e44 h17);
let h25:=f1 (L e52 h24) (L e6 h1);
let h7:=f0 (R e28 h25) (R e26 h17);
let h11:=f1 (L e25 h7) (R e32 h12);
let h19:=f2 (L e27 h7) (L e41 h15);
B (L e43 h16) (L e34 h11) (L e47 h19))))))) (fun h2=>let h23:=f2 (L e23 h6) (L e9 h2);
let h24:=f0 (L e3 h0) (L e51 h23);
let h25:=f1 (L e52 h24) (L e6 h1);
let h21:=f0 (L e2 h0) (R e50 h23);
let h5:=f1 (R e19 h21) (R e16 h9);
let h14:=f2 (R e39 h21) (L e7 h2);
let h10:=f0 (L e17 h5) (R e31 h14);
s02 (R e28 h25) (fun h7=>s12 (L e25 h7) (fun h11=>s12 (L e27 h7) (fun h19=>let h26:=f0 (L e48 h19) (L e30 h9);
let h20:=f2 (R e49 h26) (L e18 h5);
let h3:=f1 (R e10 h10) (R e12 h20);
let h15:=f0 (R e41 h19) (R e42 h20);
let h16:=f2 (L e40 h15) (L e11 h3);
let h22:=f0 (L e34 h11) (L e43 h16);
let h4:=f1 (R e13 h10) (R e15 h16);
let h12:=f0 (L e32 h11) (R e36 h16);
B (L e35 h12) (L e14 h4) (R e37 h14)) (fun h19=>let h22:=f0 (L e34 h11) (L e47 h19);
s12 (R e43 h22) (fun h16=>let h3:=f2 (R e10 h10) (R e11 h16);
let h4:=f2 (R e13 h10) (R e15 h16);
let h15:=f0 (R e40 h16) (R e41 h19);
B (L e42 h15) (L e18 h5) (L e12 h3)) (fun h16=>let h3:=f1 (R e10 h10) (R e11 h16);
let h4:=f1 (R e13 h10) (R e15 h16);
let h12:=f0 (L e32 h11) (R e36 h16);
B (L e35 h12) (L e14 h4) (R e37 h14)))) (fun h11=>let h18:=f0 (L e8 h2) (L e33 h11);
let h13:=f1 (R e38 h18) (R e37 h14);
let h4:=f2 (R e13 h10) (R e14 h13);
let h12:=f0 (R e35 h13) (L e32 h11);
let h16:=f1 (L e36 h12) (L e15 h4);
let h22:=f0 (L e43 h16) (L e34 h11);
let h3:=f2 (R e10 h10) (R e11 h16);
let h20:=f0 (L e18 h5) (L e12 h3);
let h26:=f1 (L e49 h20) (L e30 h9);
let h15:=f2 (R e42 h20) (R e40 h16);
let h17:=f2 (L e22 h6) (R e45 h26);
B (L e27 h7) (R e48 h26) (L e41 h15))) (fun h7=>let h17:=f1 (L e22 h6) (L e26 h7);
let h26:=f0 (L e45 h17) (L e30 h9);
let h19:=f1 (R e48 h26) (L e27 h7);
let h20:=f2 (R e49 h26) (L e18 h5);
let h3:=f1 (R e10 h10) (R e12 h20);
let h15:=f0 (R e41 h19) (R e42 h20);
let h16:=f2 (L e40 h15) (L e11 h3);
let h22:=f0 (L e47 h19) (L e43 h16);
let h4:=f1 (R e13 h10) (R e15 h16);
let h11:=f1 (R e34 h22) (L e25 h7);
let h12:=f0 (L e32 h11) (R e36 h16);
B (L e35 h12) (L e14 h4) (R e37 h14)))))
  )
