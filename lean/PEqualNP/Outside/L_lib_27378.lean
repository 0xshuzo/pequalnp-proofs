theorem PEqualNP.Outside.L_lib_27378 : (∀ (E : List (Nat × Nat)),
  E = [(0, 1), (0, 2), (0, 17), (0, 28), (1, 2), (1, 8), (1, 14), (1, 17), (1, 26), (2, 18), (2, 21), (3, 10), (3, 25), (3, 30), (4, 10), (4, 29), (4, 30), (5, 6), (5, 13), (5, 22), (5, 25), (6, 10), (6, 16), (7, 12), (7, 18), (7, 19), (7, 27), (8, 10), (8, 13), (9, 18), (9, 20), (9, 28), (10, 12), (10, 14), (10, 22), (10, 23), (10, 24), (10, 27), (10, 31), (11, 17), (11, 20), (11, 21), (12, 29), (13, 24), (13, 26), (14, 19), (15, 23), (15, 29), (15, 30), (15, 31), (16, 25), (16, 30), (16, 31), (19, 23), (19, 29), (20, 21), (20, 28), (22, 26), (24, 25), (26, 27)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 0) (col 1) (col v)
  have e1 : c 0 ≠ c 2 := perm_ne he0 he1
  have e2 : c 0 ≠ c 17 := perm_ne he0 he2
  have e3 : c 0 ≠ c 28 := perm_ne he0 he3
  have e4 : c 1 ≠ c 2 := perm_ne he0 he4
  have e5 : c 1 ≠ c 8 := perm_ne he0 he5
  have e6 : c 1 ≠ c 14 := perm_ne he0 he6
  have e7 : c 1 ≠ c 17 := perm_ne he0 he7
  have e8 : c 1 ≠ c 26 := perm_ne he0 he8
  have e9 : c 2 ≠ c 18 := perm_ne he0 he9
  have e10 : c 2 ≠ c 21 := perm_ne he0 he10
  have e11 : c 3 ≠ c 10 := perm_ne he0 he11
  have e12 : c 3 ≠ c 25 := perm_ne he0 he12
  have e13 : c 3 ≠ c 30 := perm_ne he0 he13
  have e14 : c 4 ≠ c 10 := perm_ne he0 he14
  have e15 : c 4 ≠ c 29 := perm_ne he0 he15
  have e16 : c 4 ≠ c 30 := perm_ne he0 he16
  have e17 : c 5 ≠ c 6 := perm_ne he0 he17
  have e18 : c 5 ≠ c 13 := perm_ne he0 he18
  have e19 : c 5 ≠ c 22 := perm_ne he0 he19
  have e20 : c 5 ≠ c 25 := perm_ne he0 he20
  have e21 : c 6 ≠ c 10 := perm_ne he0 he21
  have e22 : c 6 ≠ c 16 := perm_ne he0 he22
  have e23 : c 7 ≠ c 12 := perm_ne he0 he23
  have e24 : c 7 ≠ c 18 := perm_ne he0 he24
  have e25 : c 7 ≠ c 19 := perm_ne he0 he25
  have e26 : c 7 ≠ c 27 := perm_ne he0 he26
  have e27 : c 8 ≠ c 10 := perm_ne he0 he27
  have e28 : c 8 ≠ c 13 := perm_ne he0 he28
  have e29 : c 9 ≠ c 18 := perm_ne he0 he29
  have e30 : c 9 ≠ c 20 := perm_ne he0 he30
  have e31 : c 9 ≠ c 28 := perm_ne he0 he31
  have e32 : c 10 ≠ c 12 := perm_ne he0 he32
  have e33 : c 10 ≠ c 14 := perm_ne he0 he33
  have e34 : c 10 ≠ c 22 := perm_ne he0 he34
  have e35 : c 10 ≠ c 23 := perm_ne he0 he35
  have e36 : c 10 ≠ c 24 := perm_ne he0 he36
  have e37 : c 10 ≠ c 27 := perm_ne he0 he37
  have e38 : c 10 ≠ c 31 := perm_ne he0 he38
  have e39 : c 11 ≠ c 17 := perm_ne he0 he39
  have e40 : c 11 ≠ c 20 := perm_ne he0 he40
  have e41 : c 11 ≠ c 21 := perm_ne he0 he41
  have e42 : c 12 ≠ c 29 := perm_ne he0 he42
  have e43 : c 13 ≠ c 24 := perm_ne he0 he43
  have e44 : c 13 ≠ c 26 := perm_ne he0 he44
  have e45 : c 14 ≠ c 19 := perm_ne he0 he45
  have e46 : c 15 ≠ c 23 := perm_ne he0 he46
  have e47 : c 15 ≠ c 29 := perm_ne he0 he47
  have e48 : c 15 ≠ c 30 := perm_ne he0 he48
  have e49 : c 15 ≠ c 31 := perm_ne he0 he49
  have e50 : c 16 ≠ c 25 := perm_ne he0 he50
  have e51 : c 16 ≠ c 30 := perm_ne he0 he51
  have e52 : c 16 ≠ c 31 := perm_ne he0 he52
  have e53 : c 19 ≠ c 23 := perm_ne he0 he53
  have e54 : c 19 ≠ c 29 := perm_ne he0 he54
  have e55 : c 20 ≠ c 21 := perm_ne he0 he55
  have e56 : c 20 ≠ c 28 := perm_ne he0 he56
  have e57 : c 22 ≠ c 26 := perm_ne he0 he57
  have e58 : c 24 ≠ c 25 := perm_ne he0 he58
  have e59 : c 26 ≠ c 27 := perm_ne he0 he59
  have h0 : c 0 = 0 := perm_a _ _
  have h1 : c 1 = 1 := perm_b he0
  exact (
let h2:=f2 (L e1 h0) (L e4 h1);
let h17:=f2 (L e2 h0) (L e7 h1);
s01 (R e39 h17) (fun h11=>let h21:=f1 (L e41 h11) (L e10 h2);
let h20:=f2 (L e40 h11) (R e55 h21);
let h28:=f1 (L e3 h0) (L e56 h20);
let h9:=f0 (R e31 h28) (R e30 h20);
let h18:=f1 (L e29 h9) (L e9 h2);
s02 (R e24 h18) (fun h7=>s12 (L e25 h7) (fun h19=>s02 (L e8 h1) (fun h26=>s12 (R e44 h26) (fun h13=>s02 (R e18 h13) (fun h5=>s12 (L e20 h5) (fun h25=>s02 (R e50 h25) (fun h16=>s02 (L e54 h19) (fun h29=>s12 (R e47 h29) (fun h15=>let h30:=f2 (L e51 h16) (L e48 h15);
let h31:=f2 (L e52 h16) (L e49 h15);
let h3:=f0 (R e12 h25) (R e13 h30);
let h4:=f1 (R e15 h29) (R e16 h30);
B (L e11 h3) (L e14 h4) (R e38 h31)) (fun h15=>let h23:=f0 (L e53 h19) (L e46 h15);
let h30:=f1 (L e51 h16) (L e48 h15);
let h31:=f1 (L e52 h16) (L e49 h15);
let h4:=f2 (R e15 h29) (R e16 h30);
B (R e35 h23) (R e38 h31) (L e14 h4))) (fun h29=>let h12:=f1 (L e23 h7) (R e42 h29);
s02 (R e32 h12) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h4:=f1 (R e14 h10) (R e15 h29);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
B (L e51 h16) (L e16 h4) (L e13 h3)) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h6:=f1 (L e17 h5) (R e21 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h31:=f1 (L e52 h16) (L e38 h10);
B (R e46 h23) (R e49 h31) (R e47 h29)))) (fun h16=>let h6:=f1 (L e17 h5) (R e22 h16);
s02 (L e21 h6) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h31:=f1 (L e38 h10) (L e52 h16);
let h15:=f0 (R e49 h31) (R e46 h23);
let h29:=f2 (L e47 h15) (L e54 h19);
let h30:=f1 (L e48 h15) (L e13 h3);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h30:=f1 (L e13 h3) (L e51 h16);
let h4:=f0 (R e16 h30) (R e14 h10);
let h15:=f2 (R e46 h23) (R e48 h30);
B (L e15 h4) (L e42 h12) (L e47 h15)))) (fun h25=>let h24:=f0 (L e43 h13) (R e58 h25);
s12 (R e36 h24) (fun h10=>let h3:=f0 (R e11 h10) (R e12 h25);
let h6:=f2 (L e17 h5) (R e21 h10);
let h12:=f2 (L e23 h7) (L e32 h10);
let h22:=f2 (L e19 h5) (L e34 h10);
let h27:=f2 (L e26 h7) (L e37 h10);
let h29:=f0 (L e54 h19) (L e42 h12);
let h4:=f2 (R e15 h29) (R e14 h10);
let h30:=f1 (L e13 h3) (L e16 h4);
let h15:=f2 (R e47 h29) (R e48 h30);
let h16:=f0 (R e51 h30) (L e22 h6);
let h23:=f0 (L e35 h10) (L e46 h15);
B (L e52 h16) (L e38 h10) (L e49 h15)) (fun h10=>let h6:=f1 (L e17 h5) (R e21 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h16:=f0 (L e22 h6) (R e50 h25);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h31:=f1 (L e52 h16) (L e38 h10);
let h15:=f2 (R e46 h23) (R e49 h31);
let h29:=f0 (L e42 h12) (L e47 h15);
let h30:=f1 (L e51 h16) (L e48 h15);
let h3:=f0 (R e13 h30) (R e11 h10);
B (R e15 h29) (R e16 h30) (R e14 h10)))) (fun h5=>let h22:=f1 (R e57 h26) (L e19 h5);
s01 (L e20 h5) (fun h25=>let h24:=f2 (R e58 h25) (L e43 h13);
let h10:=f0 (R e34 h22) (R e36 h24);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h6:=f1 (R e21 h10) (L e17 h5);
let h8:=f2 (R e27 h10) (L e5 h1);
let h16:=f2 (R e50 h25) (L e22 h6);
let h31:=f1 (L e38 h10) (L e52 h16);
let h15:=f0 (R e49 h31) (R e46 h23);
let h29:=f2 (L e47 h15) (L e54 h19);
let h30:=f1 (L e48 h15) (L e51 h16);
let h3:=f2 (R e11 h10) (R e13 h30);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h25=>s01 (L e17 h5) (fun h6=>let h10:=f2 (L e21 h6) (R e34 h22);
let h12:=f1 (L e23 h7) (L e32 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h16:=f2 (L e22 h6) (R e50 h25);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h30:=f1 (L e13 h3) (L e51 h16);
let h4:=f0 (R e16 h30) (R e14 h10);
let h15:=f2 (R e46 h23) (R e48 h30);
B (L e15 h4) (L e42 h12) (L e47 h15)) (fun h6=>s12 (L e23 h7) (fun h12=>s02 (L e21 h6) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
s01 (R e46 h23) (fun h15=>let h29:=f2 (L e47 h15) (L e42 h12);
let h30:=f1 (L e48 h15) (L e13 h3);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h15=>let h30:=f0 (L e48 h15) (L e13 h3);
let h31:=f2 (L e38 h10) (L e49 h15);
B (R e51 h30) (L e22 h6) (R e52 h31))) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
s12 (R e46 h23) (fun h15=>let h30:=f2 (L e13 h3) (L e48 h15);
let h31:=f0 (L e49 h15) (L e38 h10);
B (R e52 h31) (L e22 h6) (R e51 h30)) (fun h15=>let h29:=f0 (L e42 h12) (L e47 h15);
let h30:=f1 (L e13 h3) (L e48 h15);
B (R e15 h29) (R e16 h30) (R e14 h10)))) (fun h12=>let h10:=f0 (L e21 h6) (R e32 h12);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h29:=f0 (L e54 h19) (L e42 h12);
let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h15:=f1 (R e47 h29) (R e46 h23);
let h30:=f0 (L e48 h15) (L e13 h3);
let h31:=f2 (L e38 h10) (L e49 h15);
B (R e51 h30) (L e22 h6) (R e52 h31)))))) (fun h13=>let h8:=f0 (L e5 h1) (R e28 h13);
s01 (R e18 h13) (fun h5=>s02 (L e54 h19) (fun h29=>s12 (L e27 h8) (fun h10=>let h4:=f2 (R e15 h29) (R e14 h10);
let h6:=f2 (L e17 h5) (R e21 h10);
let h12:=f2 (L e23 h7) (L e32 h10);
let h22:=f2 (L e19 h5) (L e34 h10);
let h24:=f0 (L e36 h10) (L e43 h13);
let h27:=f2 (L e26 h7) (L e37 h10);
s12 (R e47 h29) (fun h15=>let h30:=f0 (L e48 h15) (L e16 h4);
let h3:=f2 (R e13 h30) (R e11 h10);
let h16:=f1 (R e51 h30) (L e22 h6);
B (L e20 h5) (L e50 h16) (L e12 h3)) (fun h15=>let h23:=f0 (L e35 h10) (L e46 h15);
let h31:=f0 (L e38 h10) (L e49 h15);
let h16:=f1 (R e52 h31) (L e22 h6);
let h25:=f2 (L e20 h5) (L e50 h16);
let h30:=f0 (L e51 h16) (L e16 h4);
B (R e13 h30) (R e11 h10) (R e12 h25))) (fun h10=>let h4:=f1 (R e15 h29) (R e14 h10);
let h6:=f1 (L e17 h5) (R e21 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
s12 (R e46 h23) (fun h15=>let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f2 (R e52 h31) (L e22 h6);
let h25:=f1 (L e20 h5) (L e50 h16);
let h30:=f0 (L e16 h4) (L e51 h16);
B (R e13 h30) (R e12 h25) (R e11 h10)) (fun h15=>let h30:=f0 (L e16 h4) (L e48 h15);
let h3:=f1 (R e13 h30) (R e11 h10);
let h16:=f2 (R e51 h30) (L e22 h6);
B (L e20 h5) (L e12 h3) (L e50 h16)))) (fun h29=>let h12:=f1 (L e23 h7) (R e42 h29);
let h10:=f2 (L e27 h8) (R e32 h12);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h6:=f1 (L e17 h5) (R e21 h10);
let h15:=f1 (R e46 h23) (R e47 h29);
let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f2 (R e52 h31) (L e22 h6);
let h25:=f1 (L e20 h5) (L e50 h16);
let h30:=f0 (L e48 h15) (L e51 h16);
B (R e13 h30) (R e12 h25) (R e11 h10))) (fun h5=>let h22:=f2 (R e57 h26) (L e19 h5);
let h10:=f1 (L e27 h8) (R e34 h22);
let h12:=f2 (L e23 h7) (L e32 h10);
let h24:=f0 (L e36 h10) (L e43 h13);
let h25:=f2 (L e58 h24) (L e20 h5);
let h27:=f2 (L e26 h7) (L e37 h10);
let h29:=f0 (L e54 h19) (L e42 h12);
let h3:=f0 (R e11 h10) (R e12 h25);
let h4:=f2 (R e15 h29) (R e14 h10);
let h30:=f1 (L e13 h3) (L e16 h4);
let h15:=f2 (R e47 h29) (R e48 h30);
let h16:=f0 (R e51 h30) (R e50 h25);
let h23:=f0 (L e35 h10) (L e46 h15);
B (L e52 h16) (L e38 h10) (L e49 h15)))) (fun h26=>let h27:=f1 (L e26 h7) (L e59 h26);
s02 (R e37 h27) (fun h10=>let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (R e57 h26);
let h23:=f2 (L e35 h10) (L e53 h19);
s12 (R e14 h10) (fun h4=>s02 (R e19 h22) (fun h5=>let h13:=f1 (L e18 h5) (L e28 h8);
let h24:=f2 (L e36 h10) (L e43 h13);
let h25:=f1 (L e20 h5) (L e58 h24);
let h3:=f2 (R e11 h10) (R e12 h25);
let h30:=f0 (L e16 h4) (L e13 h3);
let h15:=f1 (R e48 h30) (R e46 h23);
let h16:=f2 (R e51 h30) (R e50 h25);
B (L e38 h10) (L e49 h15) (L e52 h16)) (fun h5=>let h6:=f1 (R e21 h10) (L e17 h5);
s01 (R e46 h23) (fun h15=>let h29:=f2 (L e47 h15) (L e15 h4);
let h30:=f2 (L e48 h15) (L e16 h4);
let h3:=f1 (R e11 h10) (R e13 h30);
let h12:=f1 (L e23 h7) (R e42 h29);
let h16:=f0 (L e22 h6) (R e51 h30);
B (L e50 h16) (L e12 h3) (L e20 h5)) (fun h15=>let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f0 (L e22 h6) (R e52 h31);
let h25:=f1 (L e50 h16) (L e20 h5);
let h30:=f2 (L e51 h16) (L e16 h4);
B (R e11 h10) (R e12 h25) (R e13 h30)))) (fun h4=>let h29:=f0 (L e54 h19) (L e15 h4);
let h15:=f1 (R e47 h29) (R e46 h23);
let h30:=f0 (L e48 h15) (L e16 h4);
let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f1 (R e51 h30) (R e52 h31);
let h6:=f2 (R e21 h10) (R e22 h16);
let h5:=f0 (R e19 h22) (R e17 h6);
let h13:=f1 (L e18 h5) (L e28 h8);
let h24:=f2 (L e36 h10) (L e43 h13);
B (L e20 h5) (L e50 h16) (L e58 h24))) (fun h10=>let h8:=f0 (L e5 h1) (R e27 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h13:=f1 (L e28 h8) (R e44 h26);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
s12 (R e46 h23) (fun h15=>let h31:=f0 (L e49 h15) (L e38 h10);
s02 (R e18 h13) (fun h5=>let h6:=f1 (L e17 h5) (R e21 h10);
let h16:=f2 (R e52 h31) (L e22 h6);
let h22:=f1 (L e19 h5) (L e34 h10);
let h25:=f1 (L e20 h5) (L e50 h16);
let h30:=f0 (L e48 h15) (L e51 h16);
B (R e13 h30) (R e12 h25) (R e11 h10)) (fun h5=>let h25:=f1 (L e58 h24) (L e20 h5);
let h3:=f0 (R e12 h25) (R e11 h10);
let h16:=f2 (R e52 h31) (R e50 h25);
B (L e13 h3) (L e48 h15) (L e51 h16))) (fun h15=>let h29:=f0 (L e42 h12) (L e47 h15);
let h4:=f1 (R e15 h29) (R e14 h10);
let h30:=f0 (L e16 h4) (L e48 h15);
let h3:=f1 (R e13 h30) (R e11 h10);
let h25:=f2 (L e58 h24) (L e12 h3);
let h5:=f0 (R e18 h13) (R e20 h25);
let h6:=f1 (L e17 h5) (R e21 h10);
B (R e51 h30) (L e22 h6) (R e50 h25))))) (fun h19=>let h14:=f0 (L e6 h1) (R e45 h19);
s12 (R e33 h14) (fun h10=>let h12:=f2 (L e23 h7) (L e32 h10);
let h23:=f0 (L e35 h10) (L e53 h19);
let h27:=f2 (L e26 h7) (L e37 h10);
let h26:=f0 (L e8 h1) (R e59 h27);
let h22:=f2 (R e57 h26) (L e34 h10);
s02 (R e14 h10) (fun h4=>let h29:=f1 (L e15 h4) (L e42 h12);
let h15:=f2 (R e46 h23) (R e47 h29);
let h30:=f1 (L e16 h4) (L e48 h15);
let h31:=f0 (L e38 h10) (L e49 h15);
let h16:=f2 (R e52 h31) (R e51 h30);
let h6:=f0 (R e21 h10) (R e22 h16);
let h5:=f1 (R e17 h6) (R e19 h22);
let h13:=f2 (R e44 h26) (L e18 h5);
let h24:=f0 (L e36 h10) (L e43 h13);
B (L e58 h24) (L e20 h5) (L e50 h16)) (fun h4=>s01 (R e19 h22) (fun h5=>let h6:=f2 (L e17 h5) (R e21 h10);
s12 (R e46 h23) (fun h15=>let h29:=f0 (L e47 h15) (L e15 h4);
let h30:=f0 (L e48 h15) (L e16 h4);
let h3:=f2 (R e13 h30) (R e11 h10);
let h16:=f1 (R e51 h30) (L e22 h6);
B (L e20 h5) (L e50 h16) (L e12 h3)) (fun h15=>let h31:=f0 (L e38 h10) (L e49 h15);
let h16:=f1 (R e52 h31) (L e22 h6);
let h25:=f2 (L e20 h5) (L e50 h16);
let h30:=f0 (L e51 h16) (L e16 h4);
B (R e13 h30) (R e11 h10) (R e12 h25))) (fun h5=>let h13:=f2 (R e44 h26) (L e18 h5);
let h24:=f0 (L e36 h10) (L e43 h13);
let h25:=f2 (L e58 h24) (L e20 h5);
let h3:=f0 (R e11 h10) (R e12 h25);
let h8:=f0 (L e5 h1) (R e28 h13);
let h30:=f1 (L e13 h3) (L e16 h4);
let h15:=f2 (R e46 h23) (R e48 h30);
let h16:=f0 (R e51 h30) (R e50 h25);
B (L e52 h16) (L e38 h10) (L e49 h15)))) (fun h10=>let h8:=f0 (L e5 h1) (R e27 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h29:=f0 (L e42 h12) (L e54 h19);
let h4:=f1 (R e15 h29) (R e14 h10);
s01 (R e11 h10) (fun h3=>let h30:=f2 (L e13 h3) (L e16 h4);
let h15:=f1 (R e47 h29) (R e48 h30);
let h23:=f0 (L e46 h15) (L e35 h10);
let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f1 (R e52 h31) (R e51 h30);
let h25:=f2 (L e12 h3) (L e50 h16);
let h6:=f0 (R e22 h16) (R e21 h10);
let h5:=f1 (R e17 h6) (R e20 h25);
let h13:=f2 (L e28 h8) (L e18 h5);
let h22:=f0 (L e19 h5) (L e34 h10);
B (L e57 h22) (L e8 h1) (L e44 h13)) (fun h3=>s12 (L e28 h8) (fun h13=>let h24:=f0 (L e43 h13) (L e36 h10);
let h25:=f2 (L e58 h24) (L e12 h3);
let h5:=f0 (R e18 h13) (R e20 h25);
let h6:=f1 (L e17 h5) (R e21 h10);
let h16:=f0 (L e22 h6) (R e50 h25);
let h22:=f1 (L e19 h5) (L e34 h10);
let h30:=f2 (L e51 h16) (L e13 h3);
let h31:=f1 (L e52 h16) (L e38 h10);
B (R e47 h29) (R e49 h31) (R e48 h30)) (fun h13=>let h26:=f0 (L e8 h1) (L e44 h13);
let h22:=f1 (R e57 h26) (L e34 h10);
let h5:=f0 (R e19 h22) (R e18 h13);
let h6:=f1 (L e17 h5) (R e21 h10);
let h25:=f2 (L e20 h5) (L e12 h3);
let h16:=f0 (L e22 h6) (R e50 h25);
let h30:=f2 (L e51 h16) (L e13 h3);
let h31:=f1 (L e52 h16) (L e38 h10);
B (R e47 h29) (R e49 h31) (R e48 h30)))))) (fun h7=>s01 (L e25 h7) (fun h19=>let h14:=f2 (R e45 h19) (L e6 h1);
s01 (R e33 h14) (fun h10=>let h8:=f2 (R e27 h10) (L e5 h1);
let h12:=f1 (L e32 h10) (L e23 h7);
let h27:=f1 (L e37 h10) (L e26 h7);
let h29:=f2 (L e54 h19) (L e42 h12);
let h4:=f1 (R e14 h10) (R e15 h29);
s12 (R e11 h10) (fun h3=>s01 (L e28 h8) (fun h13=>let h26:=f2 (L e44 h13) (L e8 h1);
let h22:=f1 (L e34 h10) (R e57 h26);
let h5:=f2 (R e18 h13) (R e19 h22);
let h6:=f1 (R e21 h10) (L e17 h5);
let h25:=f0 (L e12 h3) (L e20 h5);
let h16:=f2 (R e50 h25) (L e22 h6);
let h30:=f0 (L e13 h3) (L e51 h16);
let h31:=f1 (L e38 h10) (L e52 h16);
B (R e48 h30) (R e49 h31) (R e47 h29)) (fun h13=>let h24:=f2 (L e36 h10) (L e43 h13);
let h25:=f0 (L e12 h3) (L e58 h24);
let h5:=f2 (R e20 h25) (R e18 h13);
let h6:=f1 (R e21 h10) (L e17 h5);
let h16:=f2 (R e50 h25) (L e22 h6);
let h22:=f1 (L e34 h10) (L e19 h5);
let h30:=f0 (L e13 h3) (L e51 h16);
let h31:=f1 (L e38 h10) (L e52 h16);
B (R e48 h30) (R e49 h31) (R e47 h29))) (fun h3=>let h30:=f0 (L e16 h4) (L e13 h3);
let h15:=f1 (R e48 h30) (R e47 h29);
let h23:=f2 (L e35 h10) (L e46 h15);
let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f1 (R e51 h30) (R e52 h31);
let h25:=f0 (L e50 h16) (L e12 h3);
let h6:=f2 (R e21 h10) (R e22 h16);
let h5:=f1 (R e20 h25) (R e17 h6);
let h13:=f0 (L e18 h5) (L e28 h8);
let h22:=f2 (L e34 h10) (L e19 h5);
B (L e44 h13) (L e8 h1) (L e57 h22))) (fun h10=>let h12:=f0 (L e32 h10) (L e23 h7);
let h23:=f2 (L e53 h19) (L e35 h10);
let h27:=f0 (L e37 h10) (L e26 h7);
let h26:=f2 (R e59 h27) (L e8 h1);
let h22:=f0 (L e34 h10) (R e57 h26);
s02 (R e14 h10) (fun h4=>s12 (R e19 h22) (fun h5=>let h13:=f0 (L e18 h5) (R e44 h26);
let h24:=f2 (L e43 h13) (L e36 h10);
let h25:=f0 (L e20 h5) (L e58 h24);
let h3:=f2 (R e12 h25) (R e11 h10);
let h8:=f2 (R e28 h13) (L e5 h1);
let h30:=f1 (L e16 h4) (L e13 h3);
let h15:=f0 (R e48 h30) (R e46 h23);
let h16:=f2 (R e50 h25) (R e51 h30);
B (L e49 h15) (L e38 h10) (L e52 h16)) (fun h5=>let h6:=f0 (R e21 h10) (L e17 h5);
s01 (R e46 h23) (fun h15=>let h31:=f2 (L e49 h15) (L e38 h10);
let h16:=f1 (L e22 h6) (R e52 h31);
let h25:=f0 (L e50 h16) (L e20 h5);
let h30:=f2 (L e16 h4) (L e51 h16);
B (R e12 h25) (R e11 h10) (R e13 h30)) (fun h15=>let h29:=f2 (L e15 h4) (L e47 h15);
let h30:=f2 (L e16 h4) (L e48 h15);
let h3:=f0 (R e11 h10) (R e13 h30);
let h16:=f1 (L e22 h6) (R e51 h30);
B (L e12 h3) (L e50 h16) (L e20 h5)))) (fun h4=>let h29:=f1 (L e42 h12) (L e15 h4);
let h15:=f0 (R e47 h29) (R e46 h23);
let h30:=f1 (L e48 h15) (L e16 h4);
let h31:=f2 (L e49 h15) (L e38 h10);
let h16:=f0 (R e51 h30) (R e52 h31);
let h6:=f2 (R e22 h16) (R e21 h10);
let h5:=f1 (R e19 h22) (R e17 h6);
let h13:=f0 (L e18 h5) (R e44 h26);
let h24:=f2 (L e43 h13) (L e36 h10);
B (L e50 h16) (L e20 h5) (L e58 h24)))) (fun h19=>s02 (L e8 h1) (fun h26=>let h27:=f1 (L e59 h26) (L e26 h7);
s02 (R e37 h27) (fun h10=>let h8:=f2 (R e27 h10) (L e5 h1);
let h12:=f1 (L e32 h10) (L e23 h7);
let h13:=f1 (R e44 h26) (L e28 h8);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
s01 (R e46 h23) (fun h15=>let h29:=f2 (L e47 h15) (L e42 h12);
let h4:=f1 (R e14 h10) (R e15 h29);
let h30:=f2 (L e48 h15) (L e16 h4);
let h3:=f1 (R e11 h10) (R e13 h30);
let h25:=f0 (L e12 h3) (L e58 h24);
let h5:=f2 (R e20 h25) (R e18 h13);
let h6:=f1 (R e21 h10) (L e17 h5);
B (R e50 h25) (L e22 h6) (R e51 h30)) (fun h15=>let h31:=f2 (L e38 h10) (L e49 h15);
s02 (R e18 h13) (fun h5=>let h25:=f1 (L e20 h5) (L e58 h24);
let h3:=f2 (R e11 h10) (R e12 h25);
let h16:=f0 (R e50 h25) (R e52 h31);
B (L e51 h16) (L e48 h15) (L e13 h3)) (fun h5=>let h6:=f1 (R e21 h10) (L e17 h5);
let h16:=f0 (L e22 h6) (R e52 h31);
let h22:=f1 (L e34 h10) (L e19 h5);
let h25:=f1 (L e50 h16) (L e20 h5);
let h30:=f2 (L e51 h16) (L e48 h15);
B (R e11 h10) (R e12 h25) (R e13 h30)))) (fun h10=>let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (R e57 h26) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
s01 (R e14 h10) (fun h4=>let h29:=f2 (L e15 h4) (L e54 h19);
let h15:=f1 (R e46 h23) (R e47 h29);
let h30:=f2 (L e16 h4) (L e48 h15);
let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f1 (R e52 h31) (R e51 h30);
let h6:=f0 (R e22 h16) (R e21 h10);
let h5:=f2 (R e17 h6) (R e19 h22);
let h13:=f1 (L e28 h8) (L e18 h5);
let h24:=f0 (L e43 h13) (L e36 h10);
B (L e58 h24) (L e50 h16) (L e20 h5)) (fun h4=>s02 (R e19 h22) (fun h5=>let h6:=f1 (L e17 h5) (R e21 h10);
s12 (R e46 h23) (fun h15=>let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f2 (R e52 h31) (L e22 h6);
let h25:=f1 (L e20 h5) (L e50 h16);
let h30:=f0 (L e16 h4) (L e51 h16);
B (R e13 h30) (R e12 h25) (R e11 h10)) (fun h15=>let h29:=f0 (L e15 h4) (L e47 h15);
let h30:=f0 (L e16 h4) (L e48 h15);
let h3:=f1 (R e13 h30) (R e11 h10);
let h12:=f1 (R e42 h29) (L e23 h7);
let h16:=f2 (R e51 h30) (L e22 h6);
B (L e20 h5) (L e12 h3) (L e50 h16))) (fun h5=>let h13:=f1 (L e28 h8) (L e18 h5);
let h24:=f0 (L e43 h13) (L e36 h10);
let h25:=f1 (L e58 h24) (L e20 h5);
let h3:=f0 (R e12 h25) (R e11 h10);
let h30:=f2 (L e13 h3) (L e16 h4);
let h15:=f1 (R e46 h23) (R e48 h30);
let h16:=f0 (R e50 h25) (R e51 h30);
B (L e52 h16) (L e49 h15) (L e38 h10))))) (fun h26=>s01 (R e44 h26) (fun h13=>let h8:=f2 (R e28 h13) (L e5 h1);
s12 (R e18 h13) (fun h5=>let h22:=f0 (L e19 h5) (R e57 h26);
let h10:=f1 (R e34 h22) (L e27 h8);
let h12:=f0 (L e32 h10) (L e23 h7);
let h24:=f2 (L e43 h13) (L e36 h10);
let h25:=f0 (L e20 h5) (L e58 h24);
let h27:=f0 (L e37 h10) (L e26 h7);
let h29:=f2 (L e42 h12) (L e54 h19);
let h3:=f2 (R e12 h25) (R e11 h10);
let h4:=f0 (R e14 h10) (R e15 h29);
let h30:=f1 (L e16 h4) (L e13 h3);
let h15:=f0 (R e48 h30) (R e47 h29);
let h16:=f2 (R e50 h25) (R e51 h30);
let h23:=f2 (L e46 h15) (L e35 h10);
B (L e49 h15) (L e38 h10) (L e52 h16)) (fun h5=>s02 (L e54 h19) (fun h29=>let h12:=f1 (R e42 h29) (L e23 h7);
let h10:=f0 (R e32 h12) (L e27 h8);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h27:=f1 (L e37 h10) (L e26 h7);
let h6:=f1 (R e21 h10) (L e17 h5);
let h15:=f1 (R e47 h29) (R e46 h23);
let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f0 (L e22 h6) (R e52 h31);
let h25:=f1 (L e50 h16) (L e20 h5);
let h30:=f2 (L e51 h16) (L e48 h15);
B (R e11 h10) (R e12 h25) (R e13 h30)) (fun h29=>s01 (L e27 h8) (fun h10=>let h4:=f1 (R e14 h10) (R e15 h29);
let h6:=f1 (R e21 h10) (L e17 h5);
let h12:=f1 (L e32 h10) (L e23 h7);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h27:=f1 (L e37 h10) (L e26 h7);
s01 (R e46 h23) (fun h15=>let h30:=f2 (L e48 h15) (L e16 h4);
let h3:=f1 (R e11 h10) (R e13 h30);
let h16:=f0 (L e22 h6) (R e51 h30);
B (L e50 h16) (L e12 h3) (L e20 h5)) (fun h15=>let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f0 (L e22 h6) (R e52 h31);
let h25:=f1 (L e50 h16) (L e20 h5);
let h30:=f2 (L e51 h16) (L e16 h4);
B (R e11 h10) (R e12 h25) (R e13 h30))) (fun h10=>let h4:=f0 (R e14 h10) (R e15 h29);
let h6:=f0 (R e21 h10) (L e17 h5);
let h12:=f0 (L e32 h10) (L e23 h7);
let h22:=f0 (L e34 h10) (L e19 h5);
let h24:=f2 (L e43 h13) (L e36 h10);
let h27:=f0 (L e37 h10) (L e26 h7);
s01 (R e47 h29) (fun h15=>let h23:=f2 (L e46 h15) (L e35 h10);
let h31:=f2 (L e49 h15) (L e38 h10);
let h16:=f1 (L e22 h6) (R e52 h31);
let h25:=f0 (L e50 h16) (L e20 h5);
let h30:=f2 (L e16 h4) (L e51 h16);
B (R e12 h25) (R e11 h10) (R e13 h30)) (fun h15=>let h30:=f2 (L e16 h4) (L e48 h15);
let h3:=f0 (R e11 h10) (R e13 h30);
let h16:=f1 (L e22 h6) (R e51 h30);
B (L e12 h3) (L e50 h16) (L e20 h5)))))) (fun h13=>s02 (R e18 h13) (fun h5=>let h22:=f1 (L e19 h5) (R e57 h26);
s12 (L e20 h5) (fun h25=>s12 (L e17 h5) (fun h6=>s01 (L e23 h7) (fun h12=>let h10:=f2 (R e32 h12) (L e21 h6);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h29:=f2 (L e42 h12) (L e54 h19);
let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h15:=f1 (R e46 h23) (R e47 h29);
let h30:=f2 (L e13 h3) (L e48 h15);
let h31:=f0 (L e49 h15) (L e38 h10);
B (R e52 h31) (L e22 h6) (R e51 h30)) (fun h12=>s02 (L e21 h6) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h27:=f1 (L e37 h10) (L e26 h7);
s01 (R e46 h23) (fun h15=>let h29:=f2 (L e47 h15) (L e42 h12);
let h30:=f1 (L e48 h15) (L e13 h3);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h15=>let h30:=f0 (L e48 h15) (L e13 h3);
let h31:=f2 (L e38 h10) (L e49 h15);
B (R e51 h30) (L e22 h6) (R e52 h31))) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
s12 (R e46 h23) (fun h15=>let h30:=f2 (L e13 h3) (L e48 h15);
let h31:=f0 (L e49 h15) (L e38 h10);
B (R e52 h31) (L e22 h6) (R e51 h30)) (fun h15=>let h29:=f0 (L e42 h12) (L e47 h15);
let h30:=f1 (L e13 h3) (L e48 h15);
B (R e15 h29) (R e16 h30) (R e14 h10))))) (fun h6=>let h10:=f0 (R e34 h22) (L e21 h6);
let h12:=f1 (L e32 h10) (L e23 h7);
let h14:=f2 (L e33 h10) (L e6 h1);
let h16:=f0 (R e50 h25) (L e22 h6);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h27:=f1 (L e37 h10) (L e26 h7);
let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h30:=f1 (L e51 h16) (L e13 h3);
let h4:=f2 (R e14 h10) (R e16 h30);
let h15:=f0 (R e48 h30) (R e46 h23);
B (L e47 h15) (L e42 h12) (L e15 h4))) (fun h25=>let h24:=f0 (L e43 h13) (R e58 h25);
let h10:=f2 (R e36 h24) (R e34 h22);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h6:=f1 (L e17 h5) (R e21 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h16:=f0 (L e22 h6) (R e50 h25);
let h31:=f1 (L e52 h16) (L e38 h10);
let h15:=f2 (R e46 h23) (R e49 h31);
let h29:=f0 (L e54 h19) (L e47 h15);
let h30:=f1 (L e51 h16) (L e48 h15);
let h3:=f0 (R e13 h30) (R e11 h10);
B (R e15 h29) (R e16 h30) (R e14 h10))) (fun h5=>s01 (L e20 h5) (fun h25=>let h24:=f2 (R e58 h25) (L e43 h13);
s01 (R e36 h24) (fun h10=>let h6:=f1 (R e21 h10) (L e17 h5);
let h8:=f2 (R e27 h10) (L e5 h1);
let h12:=f1 (L e32 h10) (L e23 h7);
let h14:=f2 (L e33 h10) (L e6 h1);
let h16:=f2 (R e50 h25) (L e22 h6);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h27:=f1 (L e37 h10) (L e26 h7);
let h31:=f1 (L e38 h10) (L e52 h16);
let h15:=f0 (R e49 h31) (R e46 h23);
let h29:=f2 (L e47 h15) (L e42 h12);
let h30:=f1 (L e48 h15) (L e51 h16);
let h3:=f2 (R e11 h10) (R e13 h30);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h10=>let h3:=f2 (R e12 h25) (R e11 h10);
let h6:=f0 (R e21 h10) (L e17 h5);
let h12:=f0 (L e32 h10) (L e23 h7);
let h22:=f0 (L e34 h10) (L e19 h5);
let h27:=f0 (L e37 h10) (L e26 h7);
let h29:=f2 (L e42 h12) (L e54 h19);
let h4:=f0 (R e14 h10) (R e15 h29);
let h30:=f1 (L e16 h4) (L e13 h3);
let h15:=f0 (R e48 h30) (R e47 h29);
let h16:=f2 (L e22 h6) (R e51 h30);
let h23:=f2 (L e46 h15) (L e35 h10);
B (L e49 h15) (L e38 h10) (L e52 h16))) (fun h25=>s02 (R e50 h25) (fun h16=>let h6:=f1 (R e22 h16) (L e17 h5);
s02 (L e21 h6) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h12:=f1 (L e32 h10) (L e23 h7);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h27:=f1 (L e37 h10) (L e26 h7);
let h30:=f1 (L e51 h16) (L e13 h3);
let h4:=f2 (R e14 h10) (R e16 h30);
let h15:=f0 (R e48 h30) (R e46 h23);
B (L e47 h15) (L e42 h12) (L e15 h4)) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h31:=f1 (L e52 h16) (L e38 h10);
let h15:=f2 (R e46 h23) (R e49 h31);
let h29:=f0 (L e54 h19) (L e47 h15);
let h30:=f1 (L e13 h3) (L e48 h15);
B (R e15 h29) (R e16 h30) (R e14 h10))) (fun h16=>s02 (L e54 h19) (fun h29=>let h12:=f1 (R e42 h29) (L e23 h7);
s02 (R e32 h12) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h6:=f1 (R e21 h10) (L e17 h5);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h27:=f1 (L e37 h10) (L e26 h7);
let h31:=f1 (L e38 h10) (L e52 h16);
B (R e47 h29) (R e49 h31) (R e46 h23)) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h4:=f1 (R e15 h29) (R e14 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
B (L e13 h3) (L e16 h4) (L e51 h16))) (fun h29=>s01 (R e47 h29) (fun h15=>let h23:=f2 (L e46 h15) (L e53 h19);
let h30:=f1 (L e48 h15) (L e51 h16);
let h31:=f1 (L e49 h15) (L e52 h16);
let h4:=f0 (R e16 h30) (R e15 h29);
B (L e14 h4) (R e38 h31) (R e35 h23)) (fun h15=>let h30:=f0 (L e48 h15) (L e51 h16);
let h31:=f0 (L e49 h15) (L e52 h16);
let h3:=f2 (R e13 h30) (R e12 h25);
let h4:=f1 (R e16 h30) (R e15 h29);
B (R e38 h31) (L e14 h4) (L e11 h3))))))))))) (fun h11=>let h21:=f0 (L e41 h11) (L e10 h2);
let h20:=f2 (R e55 h21) (L e40 h11);
let h28:=f1 (L e3 h0) (L e56 h20);
let h9:=f0 (R e31 h28) (R e30 h20);
let h18:=f1 (L e29 h9) (L e9 h2);
s02 (R e24 h18) (fun h7=>s12 (L e25 h7) (fun h19=>s02 (L e8 h1) (fun h26=>s12 (R e44 h26) (fun h13=>s02 (R e18 h13) (fun h5=>s12 (L e20 h5) (fun h25=>s02 (R e50 h25) (fun h16=>s02 (L e54 h19) (fun h29=>s12 (R e47 h29) (fun h15=>let h30:=f2 (L e51 h16) (L e48 h15);
let h31:=f2 (L e52 h16) (L e49 h15);
let h3:=f0 (R e12 h25) (R e13 h30);
let h4:=f1 (R e15 h29) (R e16 h30);
B (L e11 h3) (L e14 h4) (R e38 h31)) (fun h15=>let h23:=f0 (L e53 h19) (L e46 h15);
let h30:=f1 (L e51 h16) (L e48 h15);
let h31:=f1 (L e52 h16) (L e49 h15);
let h4:=f2 (R e15 h29) (R e16 h30);
B (R e35 h23) (R e38 h31) (L e14 h4))) (fun h29=>let h12:=f1 (L e23 h7) (R e42 h29);
s02 (R e32 h12) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h4:=f1 (R e14 h10) (R e15 h29);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
B (L e51 h16) (L e16 h4) (L e13 h3)) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h6:=f1 (L e17 h5) (R e21 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h31:=f1 (L e52 h16) (L e38 h10);
B (R e46 h23) (R e49 h31) (R e47 h29)))) (fun h16=>let h6:=f1 (L e17 h5) (R e22 h16);
s02 (L e21 h6) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h31:=f1 (L e38 h10) (L e52 h16);
let h15:=f0 (R e49 h31) (R e46 h23);
let h29:=f2 (L e47 h15) (L e54 h19);
let h30:=f1 (L e48 h15) (L e13 h3);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h30:=f1 (L e13 h3) (L e51 h16);
let h4:=f0 (R e16 h30) (R e14 h10);
let h15:=f2 (R e46 h23) (R e48 h30);
B (L e15 h4) (L e42 h12) (L e47 h15)))) (fun h25=>let h24:=f0 (L e43 h13) (R e58 h25);
s12 (R e36 h24) (fun h10=>let h3:=f0 (R e11 h10) (R e12 h25);
let h6:=f2 (L e17 h5) (R e21 h10);
let h12:=f2 (L e23 h7) (L e32 h10);
let h22:=f2 (L e19 h5) (L e34 h10);
let h27:=f2 (L e26 h7) (L e37 h10);
let h29:=f0 (L e54 h19) (L e42 h12);
let h4:=f2 (R e15 h29) (R e14 h10);
let h30:=f1 (L e13 h3) (L e16 h4);
let h15:=f2 (R e47 h29) (R e48 h30);
let h16:=f0 (R e51 h30) (L e22 h6);
let h23:=f0 (L e35 h10) (L e46 h15);
B (L e52 h16) (L e38 h10) (L e49 h15)) (fun h10=>let h6:=f1 (L e17 h5) (R e21 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h16:=f0 (L e22 h6) (R e50 h25);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h31:=f1 (L e52 h16) (L e38 h10);
let h15:=f2 (R e46 h23) (R e49 h31);
let h29:=f0 (L e42 h12) (L e47 h15);
let h30:=f1 (L e51 h16) (L e48 h15);
let h3:=f0 (R e13 h30) (R e11 h10);
B (R e15 h29) (R e16 h30) (R e14 h10)))) (fun h5=>let h22:=f1 (R e57 h26) (L e19 h5);
s01 (L e20 h5) (fun h25=>let h24:=f2 (R e58 h25) (L e43 h13);
let h10:=f0 (R e34 h22) (R e36 h24);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h6:=f1 (R e21 h10) (L e17 h5);
let h8:=f2 (R e27 h10) (L e5 h1);
let h16:=f2 (R e50 h25) (L e22 h6);
let h31:=f1 (L e38 h10) (L e52 h16);
let h15:=f0 (R e49 h31) (R e46 h23);
let h29:=f2 (L e47 h15) (L e54 h19);
let h30:=f1 (L e48 h15) (L e51 h16);
let h3:=f2 (R e11 h10) (R e13 h30);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h25=>s01 (L e17 h5) (fun h6=>let h10:=f2 (L e21 h6) (R e34 h22);
let h12:=f1 (L e23 h7) (L e32 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h16:=f2 (L e22 h6) (R e50 h25);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h30:=f1 (L e13 h3) (L e51 h16);
let h4:=f0 (R e16 h30) (R e14 h10);
let h15:=f2 (R e46 h23) (R e48 h30);
B (L e15 h4) (L e42 h12) (L e47 h15)) (fun h6=>s12 (L e23 h7) (fun h12=>s02 (L e21 h6) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
s01 (R e46 h23) (fun h15=>let h29:=f2 (L e47 h15) (L e42 h12);
let h30:=f1 (L e48 h15) (L e13 h3);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h15=>let h30:=f0 (L e48 h15) (L e13 h3);
let h31:=f2 (L e38 h10) (L e49 h15);
B (R e51 h30) (L e22 h6) (R e52 h31))) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
s12 (R e46 h23) (fun h15=>let h30:=f2 (L e13 h3) (L e48 h15);
let h31:=f0 (L e49 h15) (L e38 h10);
B (R e52 h31) (L e22 h6) (R e51 h30)) (fun h15=>let h29:=f0 (L e42 h12) (L e47 h15);
let h30:=f1 (L e13 h3) (L e48 h15);
B (R e15 h29) (R e16 h30) (R e14 h10)))) (fun h12=>let h10:=f0 (L e21 h6) (R e32 h12);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h29:=f0 (L e54 h19) (L e42 h12);
let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h15:=f1 (R e47 h29) (R e46 h23);
let h30:=f0 (L e48 h15) (L e13 h3);
let h31:=f2 (L e38 h10) (L e49 h15);
B (R e51 h30) (L e22 h6) (R e52 h31)))))) (fun h13=>let h8:=f0 (L e5 h1) (R e28 h13);
s01 (R e18 h13) (fun h5=>s02 (L e54 h19) (fun h29=>s12 (L e27 h8) (fun h10=>let h4:=f2 (R e15 h29) (R e14 h10);
let h6:=f2 (L e17 h5) (R e21 h10);
let h12:=f2 (L e23 h7) (L e32 h10);
let h22:=f2 (L e19 h5) (L e34 h10);
let h24:=f0 (L e36 h10) (L e43 h13);
let h27:=f2 (L e26 h7) (L e37 h10);
s12 (R e47 h29) (fun h15=>let h30:=f0 (L e48 h15) (L e16 h4);
let h3:=f2 (R e13 h30) (R e11 h10);
let h16:=f1 (R e51 h30) (L e22 h6);
B (L e20 h5) (L e50 h16) (L e12 h3)) (fun h15=>let h23:=f0 (L e35 h10) (L e46 h15);
let h31:=f0 (L e38 h10) (L e49 h15);
let h16:=f1 (R e52 h31) (L e22 h6);
let h25:=f2 (L e20 h5) (L e50 h16);
let h30:=f0 (L e51 h16) (L e16 h4);
B (R e13 h30) (R e11 h10) (R e12 h25))) (fun h10=>let h4:=f1 (R e15 h29) (R e14 h10);
let h6:=f1 (L e17 h5) (R e21 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
s12 (R e46 h23) (fun h15=>let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f2 (R e52 h31) (L e22 h6);
let h25:=f1 (L e20 h5) (L e50 h16);
let h30:=f0 (L e16 h4) (L e51 h16);
B (R e13 h30) (R e12 h25) (R e11 h10)) (fun h15=>let h30:=f0 (L e16 h4) (L e48 h15);
let h3:=f1 (R e13 h30) (R e11 h10);
let h16:=f2 (R e51 h30) (L e22 h6);
B (L e20 h5) (L e12 h3) (L e50 h16)))) (fun h29=>let h12:=f1 (L e23 h7) (R e42 h29);
let h10:=f2 (L e27 h8) (R e32 h12);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (L e19 h5) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h6:=f1 (L e17 h5) (R e21 h10);
let h15:=f1 (R e46 h23) (R e47 h29);
let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f2 (R e52 h31) (L e22 h6);
let h25:=f1 (L e20 h5) (L e50 h16);
let h30:=f0 (L e48 h15) (L e51 h16);
B (R e13 h30) (R e12 h25) (R e11 h10))) (fun h5=>let h22:=f2 (R e57 h26) (L e19 h5);
let h10:=f1 (L e27 h8) (R e34 h22);
let h12:=f2 (L e23 h7) (L e32 h10);
let h24:=f0 (L e36 h10) (L e43 h13);
let h25:=f2 (L e58 h24) (L e20 h5);
let h27:=f2 (L e26 h7) (L e37 h10);
let h29:=f0 (L e54 h19) (L e42 h12);
let h3:=f0 (R e11 h10) (R e12 h25);
let h4:=f2 (R e15 h29) (R e14 h10);
let h30:=f1 (L e13 h3) (L e16 h4);
let h15:=f2 (R e47 h29) (R e48 h30);
let h16:=f0 (R e51 h30) (R e50 h25);
let h23:=f0 (L e35 h10) (L e46 h15);
B (L e52 h16) (L e38 h10) (L e49 h15)))) (fun h26=>let h27:=f1 (L e26 h7) (L e59 h26);
s02 (R e37 h27) (fun h10=>let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (R e57 h26);
let h23:=f2 (L e35 h10) (L e53 h19);
s12 (R e14 h10) (fun h4=>s02 (R e19 h22) (fun h5=>let h13:=f1 (L e18 h5) (L e28 h8);
let h24:=f2 (L e36 h10) (L e43 h13);
let h25:=f1 (L e20 h5) (L e58 h24);
let h3:=f2 (R e11 h10) (R e12 h25);
let h30:=f0 (L e16 h4) (L e13 h3);
let h15:=f1 (R e48 h30) (R e46 h23);
let h16:=f2 (R e51 h30) (R e50 h25);
B (L e38 h10) (L e49 h15) (L e52 h16)) (fun h5=>let h6:=f1 (R e21 h10) (L e17 h5);
s01 (R e46 h23) (fun h15=>let h29:=f2 (L e47 h15) (L e15 h4);
let h30:=f2 (L e48 h15) (L e16 h4);
let h3:=f1 (R e11 h10) (R e13 h30);
let h12:=f1 (L e23 h7) (R e42 h29);
let h16:=f0 (L e22 h6) (R e51 h30);
B (L e50 h16) (L e12 h3) (L e20 h5)) (fun h15=>let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f0 (L e22 h6) (R e52 h31);
let h25:=f1 (L e50 h16) (L e20 h5);
let h30:=f2 (L e51 h16) (L e16 h4);
B (R e11 h10) (R e12 h25) (R e13 h30)))) (fun h4=>let h29:=f0 (L e54 h19) (L e15 h4);
let h15:=f1 (R e47 h29) (R e46 h23);
let h30:=f0 (L e48 h15) (L e16 h4);
let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f1 (R e51 h30) (R e52 h31);
let h6:=f2 (R e21 h10) (R e22 h16);
let h5:=f0 (R e19 h22) (R e17 h6);
let h13:=f1 (L e18 h5) (L e28 h8);
let h24:=f2 (L e36 h10) (L e43 h13);
B (L e20 h5) (L e50 h16) (L e58 h24))) (fun h10=>let h8:=f0 (L e5 h1) (R e27 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h13:=f1 (L e28 h8) (R e44 h26);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
s12 (R e46 h23) (fun h15=>let h31:=f0 (L e49 h15) (L e38 h10);
s02 (R e18 h13) (fun h5=>let h6:=f1 (L e17 h5) (R e21 h10);
let h16:=f2 (R e52 h31) (L e22 h6);
let h22:=f1 (L e19 h5) (L e34 h10);
let h25:=f1 (L e20 h5) (L e50 h16);
let h30:=f0 (L e48 h15) (L e51 h16);
B (R e13 h30) (R e12 h25) (R e11 h10)) (fun h5=>let h25:=f1 (L e58 h24) (L e20 h5);
let h3:=f0 (R e12 h25) (R e11 h10);
let h16:=f2 (R e52 h31) (R e50 h25);
B (L e13 h3) (L e48 h15) (L e51 h16))) (fun h15=>let h29:=f0 (L e42 h12) (L e47 h15);
let h4:=f1 (R e15 h29) (R e14 h10);
let h30:=f0 (L e16 h4) (L e48 h15);
let h3:=f1 (R e13 h30) (R e11 h10);
let h25:=f2 (L e58 h24) (L e12 h3);
let h5:=f0 (R e18 h13) (R e20 h25);
let h6:=f1 (L e17 h5) (R e21 h10);
B (R e51 h30) (L e22 h6) (R e50 h25))))) (fun h19=>let h14:=f0 (L e6 h1) (R e45 h19);
s12 (R e33 h14) (fun h10=>let h12:=f2 (L e23 h7) (L e32 h10);
let h23:=f0 (L e35 h10) (L e53 h19);
let h27:=f2 (L e26 h7) (L e37 h10);
let h26:=f0 (L e8 h1) (R e59 h27);
let h22:=f2 (R e57 h26) (L e34 h10);
s02 (R e14 h10) (fun h4=>let h29:=f1 (L e15 h4) (L e42 h12);
let h15:=f2 (R e46 h23) (R e47 h29);
let h30:=f1 (L e16 h4) (L e48 h15);
let h31:=f0 (L e38 h10) (L e49 h15);
let h16:=f2 (R e52 h31) (R e51 h30);
let h6:=f0 (R e21 h10) (R e22 h16);
let h5:=f1 (R e17 h6) (R e19 h22);
let h13:=f2 (R e44 h26) (L e18 h5);
let h24:=f0 (L e36 h10) (L e43 h13);
B (L e58 h24) (L e20 h5) (L e50 h16)) (fun h4=>s01 (R e19 h22) (fun h5=>let h6:=f2 (L e17 h5) (R e21 h10);
s12 (R e46 h23) (fun h15=>let h29:=f0 (L e47 h15) (L e15 h4);
let h30:=f0 (L e48 h15) (L e16 h4);
let h3:=f2 (R e13 h30) (R e11 h10);
let h16:=f1 (R e51 h30) (L e22 h6);
B (L e20 h5) (L e50 h16) (L e12 h3)) (fun h15=>let h31:=f0 (L e38 h10) (L e49 h15);
let h16:=f1 (R e52 h31) (L e22 h6);
let h25:=f2 (L e20 h5) (L e50 h16);
let h30:=f0 (L e51 h16) (L e16 h4);
B (R e13 h30) (R e11 h10) (R e12 h25))) (fun h5=>let h13:=f2 (R e44 h26) (L e18 h5);
let h24:=f0 (L e36 h10) (L e43 h13);
let h25:=f2 (L e58 h24) (L e20 h5);
let h3:=f0 (R e11 h10) (R e12 h25);
let h8:=f0 (L e5 h1) (R e28 h13);
let h30:=f1 (L e13 h3) (L e16 h4);
let h15:=f2 (R e46 h23) (R e48 h30);
let h16:=f0 (R e51 h30) (R e50 h25);
B (L e52 h16) (L e38 h10) (L e49 h15)))) (fun h10=>let h8:=f0 (L e5 h1) (R e27 h10);
let h12:=f1 (L e23 h7) (L e32 h10);
let h27:=f1 (L e26 h7) (L e37 h10);
let h29:=f0 (L e42 h12) (L e54 h19);
let h4:=f1 (R e15 h29) (R e14 h10);
s01 (R e11 h10) (fun h3=>let h30:=f2 (L e13 h3) (L e16 h4);
let h15:=f1 (R e47 h29) (R e48 h30);
let h23:=f0 (L e46 h15) (L e35 h10);
let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f1 (R e52 h31) (R e51 h30);
let h25:=f2 (L e12 h3) (L e50 h16);
let h6:=f0 (R e22 h16) (R e21 h10);
let h5:=f1 (R e17 h6) (R e20 h25);
let h13:=f2 (L e28 h8) (L e18 h5);
let h22:=f0 (L e19 h5) (L e34 h10);
B (L e57 h22) (L e8 h1) (L e44 h13)) (fun h3=>s12 (L e28 h8) (fun h13=>let h24:=f0 (L e43 h13) (L e36 h10);
let h25:=f2 (L e58 h24) (L e12 h3);
let h5:=f0 (R e18 h13) (R e20 h25);
let h6:=f1 (L e17 h5) (R e21 h10);
let h16:=f0 (L e22 h6) (R e50 h25);
let h22:=f1 (L e19 h5) (L e34 h10);
let h30:=f2 (L e51 h16) (L e13 h3);
let h31:=f1 (L e52 h16) (L e38 h10);
B (R e47 h29) (R e49 h31) (R e48 h30)) (fun h13=>let h26:=f0 (L e8 h1) (L e44 h13);
let h22:=f1 (R e57 h26) (L e34 h10);
let h5:=f0 (R e19 h22) (R e18 h13);
let h6:=f1 (L e17 h5) (R e21 h10);
let h25:=f2 (L e20 h5) (L e12 h3);
let h16:=f0 (L e22 h6) (R e50 h25);
let h30:=f2 (L e51 h16) (L e13 h3);
let h31:=f1 (L e52 h16) (L e38 h10);
B (R e47 h29) (R e49 h31) (R e48 h30)))))) (fun h7=>s01 (L e25 h7) (fun h19=>let h14:=f2 (R e45 h19) (L e6 h1);
s01 (R e33 h14) (fun h10=>let h8:=f2 (R e27 h10) (L e5 h1);
let h12:=f1 (L e32 h10) (L e23 h7);
let h27:=f1 (L e37 h10) (L e26 h7);
let h29:=f2 (L e54 h19) (L e42 h12);
let h4:=f1 (R e14 h10) (R e15 h29);
s12 (R e11 h10) (fun h3=>s01 (L e28 h8) (fun h13=>let h26:=f2 (L e44 h13) (L e8 h1);
let h22:=f1 (L e34 h10) (R e57 h26);
let h5:=f2 (R e18 h13) (R e19 h22);
let h6:=f1 (R e21 h10) (L e17 h5);
let h25:=f0 (L e12 h3) (L e20 h5);
let h16:=f2 (R e50 h25) (L e22 h6);
let h30:=f0 (L e13 h3) (L e51 h16);
let h31:=f1 (L e38 h10) (L e52 h16);
B (R e48 h30) (R e49 h31) (R e47 h29)) (fun h13=>let h24:=f2 (L e36 h10) (L e43 h13);
let h25:=f0 (L e12 h3) (L e58 h24);
let h5:=f2 (R e20 h25) (R e18 h13);
let h6:=f1 (R e21 h10) (L e17 h5);
let h16:=f2 (R e50 h25) (L e22 h6);
let h22:=f1 (L e34 h10) (L e19 h5);
let h30:=f0 (L e13 h3) (L e51 h16);
let h31:=f1 (L e38 h10) (L e52 h16);
B (R e48 h30) (R e49 h31) (R e47 h29))) (fun h3=>let h30:=f0 (L e16 h4) (L e13 h3);
let h15:=f1 (R e48 h30) (R e47 h29);
let h23:=f2 (L e35 h10) (L e46 h15);
let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f1 (R e51 h30) (R e52 h31);
let h25:=f0 (L e50 h16) (L e12 h3);
let h6:=f2 (R e21 h10) (R e22 h16);
let h5:=f1 (R e20 h25) (R e17 h6);
let h13:=f0 (L e18 h5) (L e28 h8);
let h22:=f2 (L e34 h10) (L e19 h5);
B (L e44 h13) (L e8 h1) (L e57 h22))) (fun h10=>let h12:=f0 (L e32 h10) (L e23 h7);
let h23:=f2 (L e53 h19) (L e35 h10);
let h27:=f0 (L e37 h10) (L e26 h7);
let h26:=f2 (R e59 h27) (L e8 h1);
let h22:=f0 (L e34 h10) (R e57 h26);
s02 (R e14 h10) (fun h4=>s12 (R e19 h22) (fun h5=>let h13:=f0 (L e18 h5) (R e44 h26);
let h24:=f2 (L e43 h13) (L e36 h10);
let h25:=f0 (L e20 h5) (L e58 h24);
let h3:=f2 (R e12 h25) (R e11 h10);
let h8:=f2 (R e28 h13) (L e5 h1);
let h30:=f1 (L e16 h4) (L e13 h3);
let h15:=f0 (R e48 h30) (R e46 h23);
let h16:=f2 (R e50 h25) (R e51 h30);
B (L e49 h15) (L e38 h10) (L e52 h16)) (fun h5=>let h6:=f0 (R e21 h10) (L e17 h5);
s01 (R e46 h23) (fun h15=>let h31:=f2 (L e49 h15) (L e38 h10);
let h16:=f1 (L e22 h6) (R e52 h31);
let h25:=f0 (L e50 h16) (L e20 h5);
let h30:=f2 (L e16 h4) (L e51 h16);
B (R e12 h25) (R e11 h10) (R e13 h30)) (fun h15=>let h29:=f2 (L e15 h4) (L e47 h15);
let h30:=f2 (L e16 h4) (L e48 h15);
let h3:=f0 (R e11 h10) (R e13 h30);
let h16:=f1 (L e22 h6) (R e51 h30);
B (L e12 h3) (L e50 h16) (L e20 h5)))) (fun h4=>let h29:=f1 (L e42 h12) (L e15 h4);
let h15:=f0 (R e47 h29) (R e46 h23);
let h30:=f1 (L e48 h15) (L e16 h4);
let h31:=f2 (L e49 h15) (L e38 h10);
let h16:=f0 (R e51 h30) (R e52 h31);
let h6:=f2 (R e22 h16) (R e21 h10);
let h5:=f1 (R e19 h22) (R e17 h6);
let h13:=f0 (L e18 h5) (R e44 h26);
let h24:=f2 (L e43 h13) (L e36 h10);
B (L e50 h16) (L e20 h5) (L e58 h24)))) (fun h19=>s02 (L e8 h1) (fun h26=>let h27:=f1 (L e59 h26) (L e26 h7);
s02 (R e37 h27) (fun h10=>let h8:=f2 (R e27 h10) (L e5 h1);
let h12:=f1 (L e32 h10) (L e23 h7);
let h13:=f1 (R e44 h26) (L e28 h8);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
s01 (R e46 h23) (fun h15=>let h29:=f2 (L e47 h15) (L e42 h12);
let h4:=f1 (R e14 h10) (R e15 h29);
let h30:=f2 (L e48 h15) (L e16 h4);
let h3:=f1 (R e11 h10) (R e13 h30);
let h25:=f0 (L e12 h3) (L e58 h24);
let h5:=f2 (R e20 h25) (R e18 h13);
let h6:=f1 (R e21 h10) (L e17 h5);
B (R e50 h25) (L e22 h6) (R e51 h30)) (fun h15=>let h31:=f2 (L e38 h10) (L e49 h15);
s02 (R e18 h13) (fun h5=>let h25:=f1 (L e20 h5) (L e58 h24);
let h3:=f2 (R e11 h10) (R e12 h25);
let h16:=f0 (R e50 h25) (R e52 h31);
B (L e51 h16) (L e48 h15) (L e13 h3)) (fun h5=>let h6:=f1 (R e21 h10) (L e17 h5);
let h16:=f0 (L e22 h6) (R e52 h31);
let h22:=f1 (L e34 h10) (L e19 h5);
let h25:=f1 (L e50 h16) (L e20 h5);
let h30:=f2 (L e51 h16) (L e48 h15);
B (R e11 h10) (R e12 h25) (R e13 h30)))) (fun h10=>let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h22:=f1 (R e57 h26) (L e34 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
s01 (R e14 h10) (fun h4=>let h29:=f2 (L e15 h4) (L e54 h19);
let h15:=f1 (R e46 h23) (R e47 h29);
let h30:=f2 (L e16 h4) (L e48 h15);
let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f1 (R e52 h31) (R e51 h30);
let h6:=f0 (R e22 h16) (R e21 h10);
let h5:=f2 (R e17 h6) (R e19 h22);
let h13:=f1 (L e28 h8) (L e18 h5);
let h24:=f0 (L e43 h13) (L e36 h10);
B (L e58 h24) (L e50 h16) (L e20 h5)) (fun h4=>s02 (R e19 h22) (fun h5=>let h6:=f1 (L e17 h5) (R e21 h10);
s12 (R e46 h23) (fun h15=>let h31:=f0 (L e49 h15) (L e38 h10);
let h16:=f2 (R e52 h31) (L e22 h6);
let h25:=f1 (L e20 h5) (L e50 h16);
let h30:=f0 (L e16 h4) (L e51 h16);
B (R e13 h30) (R e12 h25) (R e11 h10)) (fun h15=>let h29:=f0 (L e15 h4) (L e47 h15);
let h30:=f0 (L e16 h4) (L e48 h15);
let h3:=f1 (R e13 h30) (R e11 h10);
let h12:=f1 (R e42 h29) (L e23 h7);
let h16:=f2 (R e51 h30) (L e22 h6);
B (L e20 h5) (L e12 h3) (L e50 h16))) (fun h5=>let h13:=f1 (L e28 h8) (L e18 h5);
let h24:=f0 (L e43 h13) (L e36 h10);
let h25:=f1 (L e58 h24) (L e20 h5);
let h3:=f0 (R e12 h25) (R e11 h10);
let h30:=f2 (L e13 h3) (L e16 h4);
let h15:=f1 (R e46 h23) (R e48 h30);
let h16:=f0 (R e50 h25) (R e51 h30);
B (L e52 h16) (L e49 h15) (L e38 h10))))) (fun h26=>s01 (R e44 h26) (fun h13=>let h8:=f2 (R e28 h13) (L e5 h1);
s12 (R e18 h13) (fun h5=>let h22:=f0 (L e19 h5) (R e57 h26);
let h10:=f1 (R e34 h22) (L e27 h8);
let h12:=f0 (L e32 h10) (L e23 h7);
let h24:=f2 (L e43 h13) (L e36 h10);
let h25:=f0 (L e20 h5) (L e58 h24);
let h27:=f0 (L e37 h10) (L e26 h7);
let h29:=f2 (L e42 h12) (L e54 h19);
let h3:=f2 (R e12 h25) (R e11 h10);
let h4:=f0 (R e14 h10) (R e15 h29);
let h30:=f1 (L e16 h4) (L e13 h3);
let h15:=f0 (R e48 h30) (R e47 h29);
let h16:=f2 (R e50 h25) (R e51 h30);
let h23:=f2 (L e46 h15) (L e35 h10);
B (L e49 h15) (L e38 h10) (L e52 h16)) (fun h5=>s02 (L e54 h19) (fun h29=>let h12:=f1 (R e42 h29) (L e23 h7);
let h10:=f0 (R e32 h12) (L e27 h8);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h27:=f1 (L e37 h10) (L e26 h7);
let h6:=f1 (R e21 h10) (L e17 h5);
let h15:=f1 (R e47 h29) (R e46 h23);
let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f0 (L e22 h6) (R e52 h31);
let h25:=f1 (L e50 h16) (L e20 h5);
let h30:=f2 (L e51 h16) (L e48 h15);
B (R e11 h10) (R e12 h25) (R e13 h30)) (fun h29=>s01 (L e27 h8) (fun h10=>let h4:=f1 (R e14 h10) (R e15 h29);
let h6:=f1 (R e21 h10) (L e17 h5);
let h12:=f1 (L e32 h10) (L e23 h7);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h27:=f1 (L e37 h10) (L e26 h7);
s01 (R e46 h23) (fun h15=>let h30:=f2 (L e48 h15) (L e16 h4);
let h3:=f1 (R e11 h10) (R e13 h30);
let h16:=f0 (L e22 h6) (R e51 h30);
B (L e50 h16) (L e12 h3) (L e20 h5)) (fun h15=>let h31:=f2 (L e38 h10) (L e49 h15);
let h16:=f0 (L e22 h6) (R e52 h31);
let h25:=f1 (L e50 h16) (L e20 h5);
let h30:=f2 (L e51 h16) (L e16 h4);
B (R e11 h10) (R e12 h25) (R e13 h30))) (fun h10=>let h4:=f0 (R e14 h10) (R e15 h29);
let h6:=f0 (R e21 h10) (L e17 h5);
let h12:=f0 (L e32 h10) (L e23 h7);
let h22:=f0 (L e34 h10) (L e19 h5);
let h24:=f2 (L e43 h13) (L e36 h10);
let h27:=f0 (L e37 h10) (L e26 h7);
s01 (R e47 h29) (fun h15=>let h23:=f2 (L e46 h15) (L e35 h10);
let h31:=f2 (L e49 h15) (L e38 h10);
let h16:=f1 (L e22 h6) (R e52 h31);
let h25:=f0 (L e50 h16) (L e20 h5);
let h30:=f2 (L e16 h4) (L e51 h16);
B (R e12 h25) (R e11 h10) (R e13 h30)) (fun h15=>let h30:=f2 (L e16 h4) (L e48 h15);
let h3:=f0 (R e11 h10) (R e13 h30);
let h16:=f1 (L e22 h6) (R e51 h30);
B (L e12 h3) (L e50 h16) (L e20 h5)))))) (fun h13=>s02 (R e18 h13) (fun h5=>let h22:=f1 (L e19 h5) (R e57 h26);
s12 (L e20 h5) (fun h25=>s12 (L e17 h5) (fun h6=>s01 (L e23 h7) (fun h12=>let h10:=f2 (R e32 h12) (L e21 h6);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h29:=f2 (L e42 h12) (L e54 h19);
let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h15:=f1 (R e46 h23) (R e47 h29);
let h30:=f2 (L e13 h3) (L e48 h15);
let h31:=f0 (L e49 h15) (L e38 h10);
B (R e52 h31) (L e22 h6) (R e51 h30)) (fun h12=>s02 (L e21 h6) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h27:=f1 (L e37 h10) (L e26 h7);
s01 (R e46 h23) (fun h15=>let h29:=f2 (L e47 h15) (L e42 h12);
let h30:=f1 (L e48 h15) (L e13 h3);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h15=>let h30:=f0 (L e48 h15) (L e13 h3);
let h31:=f2 (L e38 h10) (L e49 h15);
B (R e51 h30) (L e22 h6) (R e52 h31))) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
s12 (R e46 h23) (fun h15=>let h30:=f2 (L e13 h3) (L e48 h15);
let h31:=f0 (L e49 h15) (L e38 h10);
B (R e52 h31) (L e22 h6) (R e51 h30)) (fun h15=>let h29:=f0 (L e42 h12) (L e47 h15);
let h30:=f1 (L e13 h3) (L e48 h15);
B (R e15 h29) (R e16 h30) (R e14 h10))))) (fun h6=>let h10:=f0 (R e34 h22) (L e21 h6);
let h12:=f1 (L e32 h10) (L e23 h7);
let h14:=f2 (L e33 h10) (L e6 h1);
let h16:=f0 (R e50 h25) (L e22 h6);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h27:=f1 (L e37 h10) (L e26 h7);
let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h30:=f1 (L e51 h16) (L e13 h3);
let h4:=f2 (R e14 h10) (R e16 h30);
let h15:=f0 (R e48 h30) (R e46 h23);
B (L e47 h15) (L e42 h12) (L e15 h4))) (fun h25=>let h24:=f0 (L e43 h13) (R e58 h25);
let h10:=f2 (R e36 h24) (R e34 h22);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h6:=f1 (L e17 h5) (R e21 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h16:=f0 (L e22 h6) (R e50 h25);
let h31:=f1 (L e52 h16) (L e38 h10);
let h15:=f2 (R e46 h23) (R e49 h31);
let h29:=f0 (L e54 h19) (L e47 h15);
let h30:=f1 (L e51 h16) (L e48 h15);
let h3:=f0 (R e13 h30) (R e11 h10);
B (R e15 h29) (R e16 h30) (R e14 h10))) (fun h5=>s01 (L e20 h5) (fun h25=>let h24:=f2 (R e58 h25) (L e43 h13);
s01 (R e36 h24) (fun h10=>let h6:=f1 (R e21 h10) (L e17 h5);
let h8:=f2 (R e27 h10) (L e5 h1);
let h12:=f1 (L e32 h10) (L e23 h7);
let h14:=f2 (L e33 h10) (L e6 h1);
let h16:=f2 (R e50 h25) (L e22 h6);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h27:=f1 (L e37 h10) (L e26 h7);
let h31:=f1 (L e38 h10) (L e52 h16);
let h15:=f0 (R e49 h31) (R e46 h23);
let h29:=f2 (L e47 h15) (L e42 h12);
let h30:=f1 (L e48 h15) (L e51 h16);
let h3:=f2 (R e11 h10) (R e13 h30);
B (R e14 h10) (R e16 h30) (R e15 h29)) (fun h10=>let h3:=f2 (R e12 h25) (R e11 h10);
let h6:=f0 (R e21 h10) (L e17 h5);
let h12:=f0 (L e32 h10) (L e23 h7);
let h22:=f0 (L e34 h10) (L e19 h5);
let h27:=f0 (L e37 h10) (L e26 h7);
let h29:=f2 (L e42 h12) (L e54 h19);
let h4:=f0 (R e14 h10) (R e15 h29);
let h30:=f1 (L e16 h4) (L e13 h3);
let h15:=f0 (R e48 h30) (R e47 h29);
let h16:=f2 (L e22 h6) (R e51 h30);
let h23:=f2 (L e46 h15) (L e35 h10);
B (L e49 h15) (L e38 h10) (L e52 h16))) (fun h25=>s02 (R e50 h25) (fun h16=>let h6:=f1 (R e22 h16) (L e17 h5);
s02 (L e21 h6) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h8:=f2 (R e27 h10) (L e5 h1);
let h12:=f1 (L e32 h10) (L e23 h7);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h27:=f1 (L e37 h10) (L e26 h7);
let h30:=f1 (L e51 h16) (L e13 h3);
let h4:=f2 (R e14 h10) (R e16 h30);
let h15:=f0 (R e48 h30) (R e46 h23);
B (L e47 h15) (L e42 h12) (L e15 h4)) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
let h31:=f1 (L e52 h16) (L e38 h10);
let h15:=f2 (R e46 h23) (R e49 h31);
let h29:=f0 (L e54 h19) (L e47 h15);
let h30:=f1 (L e13 h3) (L e48 h15);
B (R e15 h29) (R e16 h30) (R e14 h10))) (fun h16=>s02 (L e54 h19) (fun h29=>let h12:=f1 (R e42 h29) (L e23 h7);
s02 (R e32 h12) (fun h10=>let h3:=f2 (R e11 h10) (R e12 h25);
let h6:=f1 (R e21 h10) (L e17 h5);
let h8:=f2 (R e27 h10) (L e5 h1);
let h14:=f2 (L e33 h10) (L e6 h1);
let h22:=f1 (L e34 h10) (L e19 h5);
let h23:=f2 (L e35 h10) (L e53 h19);
let h24:=f2 (L e36 h10) (L e43 h13);
let h27:=f1 (L e37 h10) (L e26 h7);
let h31:=f1 (L e38 h10) (L e52 h16);
B (R e47 h29) (R e49 h31) (R e46 h23)) (fun h10=>let h3:=f0 (R e12 h25) (R e11 h10);
let h4:=f1 (R e15 h29) (R e14 h10);
let h8:=f0 (L e5 h1) (R e27 h10);
let h14:=f0 (L e6 h1) (L e33 h10);
let h23:=f0 (L e53 h19) (L e35 h10);
let h24:=f0 (L e43 h13) (L e36 h10);
B (L e13 h3) (L e16 h4) (L e51 h16))) (fun h29=>s01 (R e47 h29) (fun h15=>let h23:=f2 (L e46 h15) (L e53 h19);
let h30:=f1 (L e48 h15) (L e51 h16);
let h31:=f1 (L e49 h15) (L e52 h16);
let h4:=f0 (R e16 h30) (R e15 h29);
B (L e14 h4) (R e38 h31) (R e35 h23)) (fun h15=>let h30:=f0 (L e48 h15) (L e51 h16);
let h31:=f0 (L e49 h15) (L e52 h16);
let h3:=f2 (R e13 h30) (R e12 h25);
let h4:=f1 (R e16 h30) (R e15 h29);
B (R e38 h31) (L e14 h4) (L e11 h3)))))))))))
  )
