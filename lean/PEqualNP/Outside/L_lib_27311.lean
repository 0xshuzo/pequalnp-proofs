theorem PEqualNP.Outside.L_lib_27311 : (∀ (E : List (Nat × Nat)),
  E = [(0, 2), (0, 3), (0, 24), (1, 2), (1, 3), (1, 12), (2, 7), (2, 8), (2, 13), (2, 14), (3, 8), (3, 17), (3, 21), (4, 5), (4, 16), (4, 18), (4, 19), (5, 15), (5, 24), (5, 26), (6, 10), (6, 11), (6, 20), (6, 23), (7, 10), (7, 11), (8, 10), (9, 18), (9, 19), (9, 22), (9, 26), (10, 21), (11, 13), (11, 15), (12, 14), (12, 17), (12, 24), (13, 25), (14, 25), (15, 20), (15, 25), (16, 22), (16, 23), (16, 26), (17, 18), (17, 22), (18, 24), (19, 20), (19, 23), (20, 26), (21, 22), (21, 23), (24, 25)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 18) (col 24) (col v)
  have e0 : c 0 ≠ c 2 := perm_ne he46 he0
  have e1 : c 0 ≠ c 3 := perm_ne he46 he1
  have e2 : c 0 ≠ c 24 := perm_ne he46 he2
  have e3 : c 1 ≠ c 2 := perm_ne he46 he3
  have e4 : c 1 ≠ c 3 := perm_ne he46 he4
  have e5 : c 1 ≠ c 12 := perm_ne he46 he5
  have e6 : c 2 ≠ c 7 := perm_ne he46 he6
  have e7 : c 2 ≠ c 8 := perm_ne he46 he7
  have e8 : c 2 ≠ c 13 := perm_ne he46 he8
  have e9 : c 2 ≠ c 14 := perm_ne he46 he9
  have e10 : c 3 ≠ c 8 := perm_ne he46 he10
  have e11 : c 3 ≠ c 17 := perm_ne he46 he11
  have e12 : c 3 ≠ c 21 := perm_ne he46 he12
  have e13 : c 4 ≠ c 5 := perm_ne he46 he13
  have e14 : c 4 ≠ c 16 := perm_ne he46 he14
  have e15 : c 4 ≠ c 18 := perm_ne he46 he15
  have e16 : c 4 ≠ c 19 := perm_ne he46 he16
  have e17 : c 5 ≠ c 15 := perm_ne he46 he17
  have e18 : c 5 ≠ c 24 := perm_ne he46 he18
  have e19 : c 5 ≠ c 26 := perm_ne he46 he19
  have e20 : c 6 ≠ c 10 := perm_ne he46 he20
  have e21 : c 6 ≠ c 11 := perm_ne he46 he21
  have e22 : c 6 ≠ c 20 := perm_ne he46 he22
  have e23 : c 6 ≠ c 23 := perm_ne he46 he23
  have e24 : c 7 ≠ c 10 := perm_ne he46 he24
  have e25 : c 7 ≠ c 11 := perm_ne he46 he25
  have e26 : c 8 ≠ c 10 := perm_ne he46 he26
  have e27 : c 9 ≠ c 18 := perm_ne he46 he27
  have e28 : c 9 ≠ c 19 := perm_ne he46 he28
  have e29 : c 9 ≠ c 22 := perm_ne he46 he29
  have e30 : c 9 ≠ c 26 := perm_ne he46 he30
  have e31 : c 10 ≠ c 21 := perm_ne he46 he31
  have e32 : c 11 ≠ c 13 := perm_ne he46 he32
  have e33 : c 11 ≠ c 15 := perm_ne he46 he33
  have e34 : c 12 ≠ c 14 := perm_ne he46 he34
  have e35 : c 12 ≠ c 17 := perm_ne he46 he35
  have e36 : c 12 ≠ c 24 := perm_ne he46 he36
  have e37 : c 13 ≠ c 25 := perm_ne he46 he37
  have e38 : c 14 ≠ c 25 := perm_ne he46 he38
  have e39 : c 15 ≠ c 20 := perm_ne he46 he39
  have e40 : c 15 ≠ c 25 := perm_ne he46 he40
  have e41 : c 16 ≠ c 22 := perm_ne he46 he41
  have e42 : c 16 ≠ c 23 := perm_ne he46 he42
  have e43 : c 16 ≠ c 26 := perm_ne he46 he43
  have e44 : c 17 ≠ c 18 := perm_ne he46 he44
  have e45 : c 17 ≠ c 22 := perm_ne he46 he45
  have e47 : c 19 ≠ c 20 := perm_ne he46 he47
  have e48 : c 19 ≠ c 23 := perm_ne he46 he48
  have e49 : c 20 ≠ c 26 := perm_ne he46 he49
  have e50 : c 21 ≠ c 22 := perm_ne he46 he50
  have e51 : c 21 ≠ c 23 := perm_ne he46 he51
  have e52 : c 24 ≠ c 25 := perm_ne he46 he52
  have h18 : c 18 = 0 := perm_a _ _
  have h24 : c 24 = 1 := perm_b he46
  exact (
s12 (R e15 h18) (fun h4=>s12 (R e27 h18) (fun h9=>s02 (L e13 h4) (fun h5=>let h26:=f2 (L e19 h5) (L e30 h9);
let h16:=f0 (L e14 h4) (R e43 h26);
let h22:=f2 (L e41 h16) (L e29 h9);
let h17:=f1 (R e44 h18) (R e45 h22);
s01 (R e50 h22) (fun h21=>let h3:=f2 (R e12 h21) (R e11 h17);
let h0:=f0 (R e2 h24) (R e1 h3);
s12 (L e17 h5) (fun h15=>let h20:=f0 (L e39 h15) (R e49 h26);
let h19:=f2 (R e47 h20) (L e16 h4);
let h23:=f1 (L e42 h16) (L e48 h19);
let h6:=f2 (R e22 h20) (R e23 h23);
let h10:=f1 (R e31 h21) (L e20 h6);
let h11:=f0 (R e33 h15) (L e21 h6);
let h7:=f2 (R e25 h11) (R e24 h10);
let h8:=f0 (R e26 h10) (L e10 h3);
let h2:=f1 (L e0 h0) (R e6 h7);
let h13:=f2 (L e32 h11) (L e8 h2);
let h25:=f0 (L e40 h15) (L e37 h13);
let h1:=f0 (R e3 h2) (R e4 h3);
let h12:=f2 (L e5 h1) (R e35 h17);
B (R e38 h25) (L e9 h2) (L e34 h12)) (fun h15=>let h25:=f0 (L e52 h24) (L e40 h15);
s12 (L e0 h0) (fun h2=>let h1:=f0 (R e3 h2) (R e4 h3);
let h8:=f0 (L e7 h2) (L e10 h3);
let h12:=f2 (L e5 h1) (R e35 h17);
let h13:=f2 (R e37 h25) (L e8 h2);
B (R e38 h25) (L e9 h2) (L e34 h12)) (fun h2=>let h13:=f1 (R e37 h25) (L e8 h2);
let h14:=f1 (R e38 h25) (L e9 h2);
let h11:=f0 (R e32 h13) (R e33 h15);
let h7:=f1 (R e25 h11) (L e6 h2);
let h10:=f2 (R e31 h21) (L e24 h7);
let h6:=f1 (R e21 h11) (R e20 h10);
let h20:=f0 (L e22 h6) (L e39 h15);
let h23:=f2 (L e42 h16) (L e23 h6);
B (R e47 h20) (L e16 h4) (R e48 h23)))) (fun h21=>let h23:=f2 (L e42 h16) (L e51 h21);
let h19:=f0 (L e16 h4) (R e48 h23);
let h20:=f1 (L e47 h19) (R e49 h26);
let h6:=f0 (R e22 h20) (R e23 h23);
let h10:=f2 (L e20 h6) (R e31 h21);
let h15:=f2 (L e17 h5) (R e39 h20);
let h25:=f0 (L e52 h24) (L e40 h15);
let h11:=f1 (L e21 h6) (R e33 h15);
let h13:=f2 (R e37 h25) (L e32 h11);
let h7:=f0 (R e25 h11) (R e24 h10);
let h2:=f1 (R e6 h7) (R e8 h13);
let h8:=f0 (L e7 h2) (R e26 h10);
let h14:=f2 (R e38 h25) (L e9 h2);
let h3:=f2 (R e10 h8) (R e11 h17);
let h12:=f0 (R e35 h17) (R e34 h14);
let h0:=f0 (R e0 h2) (R e1 h3);
B (R e5 h12) (R e3 h2) (R e4 h3))) (fun h5=>let h26:=f0 (L e30 h9) (L e19 h5);
let h16:=f2 (R e43 h26) (L e14 h4);
let h22:=f0 (L e29 h9) (L e41 h16);
s12 (R e50 h22) (fun h21=>let h23:=f0 (L e51 h21) (L e42 h16);
let h19:=f2 (R e48 h23) (L e16 h4);
let h20:=f1 (R e49 h26) (L e47 h19);
let h6:=f2 (R e23 h23) (R e22 h20);
let h10:=f0 (R e31 h21) (L e20 h6);
let h15:=f0 (R e39 h20) (L e17 h5);
let h25:=f2 (L e40 h15) (L e52 h24);
let h11:=f1 (R e33 h15) (L e21 h6);
let h13:=f0 (L e32 h11) (R e37 h25);
let h7:=f2 (R e24 h10) (R e25 h11);
let h2:=f1 (R e8 h13) (R e6 h7);
let h8:=f2 (R e26 h10) (L e7 h2);
let h14:=f0 (L e9 h2) (R e38 h25);
let h3:=f0 (R e12 h21) (R e10 h8);
let h12:=f2 (R e34 h14) (R e36 h24);
let h17:=f1 (L e11 h3) (L e35 h12);
let h0:=f2 (R e1 h3) (R e0 h2);
B (R e4 h3) (R e3 h2) (R e5 h12)) (fun h21=>s01 (L e17 h5) (fun h15=>let h25:=f2 (L e40 h15) (L e52 h24);
s01 (R e12 h21) (fun h3=>let h0:=f2 (R e1 h3) (R e2 h24);
s01 (L e0 h0) (fun h2=>let h13:=f1 (L e8 h2) (R e37 h25);
let h14:=f1 (L e9 h2) (R e38 h25);
let h11:=f2 (R e33 h15) (R e32 h13);
let h7:=f1 (L e6 h2) (R e25 h11);
let h10:=f0 (L e24 h7) (R e31 h21);
let h6:=f1 (R e20 h10) (R e21 h11);
let h20:=f2 (L e39 h15) (L e22 h6);
let h23:=f0 (L e23 h6) (L e42 h16);
B (R e48 h23) (L e16 h4) (R e47 h20)) (fun h2=>let h1:=f2 (R e4 h3) (R e3 h2);
let h8:=f2 (L e10 h3) (L e7 h2);
let h12:=f0 (R e36 h24) (L e5 h1);
let h13:=f0 (L e8 h2) (R e37 h25);
B (L e34 h12) (L e9 h2) (R e38 h25))) (fun h3=>let h17:=f2 (R e44 h18) (L e11 h3);
let h12:=f0 (R e36 h24) (R e35 h17);
let h14:=f1 (L e34 h12) (R e38 h25);
let h1:=f2 (R e5 h12) (R e4 h3);
let h2:=f0 (R e9 h14) (L e3 h1);
let h8:=f2 (L e7 h2) (L e10 h3);
let h13:=f1 (L e8 h2) (R e37 h25);
let h0:=f2 (R e0 h2) (R e1 h3);
let h11:=f2 (R e33 h15) (R e32 h13);
let h7:=f1 (L e6 h2) (R e25 h11);
let h10:=f0 (L e24 h7) (L e26 h8);
let h6:=f1 (R e20 h10) (R e21 h11);
let h20:=f2 (L e39 h15) (L e22 h6);
let h23:=f0 (L e23 h6) (L e42 h16);
B (R e48 h23) (L e16 h4) (R e47 h20))) (fun h15=>let h20:=f2 (R e49 h26) (L e39 h15);
let h19:=f0 (L e16 h4) (R e47 h20);
let h23:=f1 (L e48 h19) (L e42 h16);
let h6:=f0 (R e23 h23) (R e22 h20);
let h10:=f1 (L e20 h6) (R e31 h21);
let h11:=f2 (L e21 h6) (R e33 h15);
let h7:=f0 (R e24 h10) (R e25 h11);
s12 (R e6 h7) (fun h2=>let h13:=f0 (L e8 h2) (L e32 h11);
let h25:=f2 (L e37 h13) (L e40 h15);
let h14:=f0 (L e9 h2) (R e38 h25);
let h12:=f2 (R e34 h14) (R e36 h24);
let h17:=f1 (R e44 h18) (L e35 h12);
let h1:=f0 (R e3 h2) (R e5 h12);
B (L e4 h1) (R e11 h17) (R e12 h21)) (fun h2=>let h0:=f0 (R e2 h24) (R e0 h2);
let h3:=f1 (L e1 h0) (R e12 h21);
let h8:=f0 (L e10 h3) (L e7 h2);
let h17:=f2 (R e44 h18) (L e11 h3);
let h1:=f0 (R e4 h3) (R e3 h2);
B (L e5 h1) (R e36 h24) (R e35 h17)))))) (fun h9=>let h19:=f0 (L e16 h4) (L e28 h9);
s02 (R e36 h24) (fun h12=>s12 (L e48 h19) (fun h23=>s02 (R e23 h23) (fun h6=>s12 (L e20 h6) (fun h10=>s12 (L e35 h12) (fun h17=>let h22:=f0 (L e45 h17) (L e29 h9);
let h16:=f2 (R e41 h22) (L e14 h4);
let h21:=f2 (R e50 h22) (L e31 h10);
let h3:=f0 (R e11 h17) (R e12 h21);
let h8:=f2 (L e10 h3) (R e26 h10);
let h0:=f2 (R e1 h3) (R e2 h24);
s01 (L e0 h0) (fun h2=>let h7:=f2 (L e6 h2) (R e24 h10);
let h11:=f1 (L e21 h6) (L e25 h7);
let h13:=f2 (L e8 h2) (L e32 h11);
let h25:=f0 (L e52 h24) (L e37 h13);
let h15:=f2 (R e40 h25) (L e33 h11);
let h20:=f1 (L e22 h6) (L e39 h15);
let h26:=f0 (L e49 h20) (L e30 h9);
B (R e19 h26) (L e13 h4) (R e17 h15)) (fun h2=>let h1:=f2 (R e4 h3) (R e3 h2);
let h14:=f2 (L e34 h12) (L e9 h2);
let h25:=f0 (L e52 h24) (L e38 h14);
let h13:=f2 (R e37 h25) (L e8 h2);
let h11:=f1 (L e21 h6) (R e32 h13);
let h15:=f2 (R e40 h25) (L e33 h11);
let h20:=f1 (L e22 h6) (L e39 h15);
let h26:=f0 (L e49 h20) (L e30 h9);
B (R e19 h26) (L e13 h4) (R e17 h15))) (fun h17=>s12 (L e22 h6) (fun h20=>let h26:=f0 (L e49 h20) (L e30 h9);
let h5:=f2 (R e19 h26) (L e13 h4);
let h15:=f0 (R e39 h20) (L e17 h5);
let h16:=f2 (R e43 h26) (L e14 h4);
let h25:=f2 (L e40 h15) (L e52 h24);
let h14:=f1 (L e34 h12) (R e38 h25);
s02 (R e9 h14) (fun h2=>let h0:=f2 (R e0 h2) (R e2 h24);
let h7:=f2 (L e6 h2) (R e24 h10);
let h8:=f2 (L e7 h2) (R e26 h10);
let h11:=f1 (L e21 h6) (L e25 h7);
B (L e8 h2) (L e32 h11) (R e37 h25)) (fun h2=>let h0:=f0 (R e2 h24) (R e0 h2);
let h1:=f1 (R e5 h12) (R e3 h2);
B (L e1 h0) (L e4 h1) (R e11 h17))) (fun h20=>s12 (L e21 h6) (fun h11=>let h15:=f0 (L e33 h11) (R e39 h20);
let h25:=f2 (L e40 h15) (L e52 h24);
let h5:=f2 (R e17 h15) (L e13 h4);
let h13:=f0 (L e32 h11) (R e37 h25);
let h14:=f1 (L e34 h12) (R e38 h25);
let h2:=f2 (R e8 h13) (R e9 h14);
let h7:=f0 (R e24 h10) (L e6 h2);
let h8:=f0 (R e26 h10) (L e7 h2);
let h0:=f0 (R e2 h24) (R e0 h2);
let h1:=f1 (R e5 h12) (R e3 h2);
B (L e1 h0) (L e4 h1) (R e11 h17)) (fun h11=>let h7:=f0 (R e24 h10) (R e25 h11);
s12 (R e6 h7) (fun h2=>let h1:=f2 (R e5 h12) (R e3 h2);
let h13:=f0 (L e8 h2) (L e32 h11);
let h14:=f2 (L e34 h12) (L e9 h2);
B (L e37 h13) (L e52 h24) (L e38 h14)) (fun h2=>let h0:=f0 (R e2 h24) (R e0 h2);
let h1:=f1 (R e5 h12) (R e3 h2);
B (L e1 h0) (L e4 h1) (R e11 h17)))))) (fun h10=>let h21:=f0 (R e51 h23) (L e31 h10);
let h22:=f1 (L e50 h21) (L e29 h9);
let h17:=f2 (L e35 h12) (R e45 h22);
let h3:=f1 (R e12 h21) (R e11 h17);
let h8:=f0 (L e10 h3) (R e26 h10);
let h1:=f2 (R e5 h12) (R e4 h3);
let h2:=f1 (R e7 h8) (L e3 h1);
let h7:=f0 (L e6 h2) (R e24 h10);
let h14:=f2 (L e34 h12) (L e9 h2);
let h25:=f0 (L e52 h24) (L e38 h14);
let h13:=f2 (R e37 h25) (L e8 h2);
let h11:=f1 (L e21 h6) (R e32 h13);
let h15:=f2 (R e40 h25) (L e33 h11);
let h20:=f1 (L e22 h6) (L e39 h15);
let h26:=f0 (L e49 h20) (L e30 h9);
B (R e19 h26) (L e13 h4) (R e17 h15))) (fun h6=>let h20:=f1 (L e47 h19) (L e22 h6);
let h26:=f0 (L e49 h20) (L e30 h9);
let h5:=f2 (R e19 h26) (L e13 h4);
let h15:=f0 (R e39 h20) (L e17 h5);
let h16:=f2 (R e43 h26) (L e14 h4);
let h25:=f2 (L e40 h15) (L e52 h24);
let h11:=f1 (R e33 h15) (L e21 h6);
let h13:=f0 (L e32 h11) (R e37 h25);
let h14:=f1 (L e34 h12) (R e38 h25);
let h2:=f2 (R e8 h13) (R e9 h14);
let h7:=f0 (R e25 h11) (L e6 h2);
let h10:=f1 (L e24 h7) (L e20 h6);
let h0:=f0 (R e2 h24) (R e0 h2);
let h1:=f1 (R e5 h12) (R e3 h2);
let h3:=f2 (L e1 h0) (L e4 h1);
let h8:=f0 (R e26 h10) (L e7 h2);
let h17:=f1 (L e35 h12) (L e11 h3);
let h21:=f0 (L e31 h10) (L e12 h3);
B (L e50 h21) (L e45 h17) (L e29 h9))) (fun h23=>let h16:=f0 (L e14 h4) (R e42 h23);
let h22:=f1 (L e41 h16) (L e29 h9);
let h26:=f1 (L e43 h16) (L e30 h9);
let h17:=f2 (L e35 h12) (R e45 h22);
let h20:=f2 (L e47 h19) (R e49 h26);
let h21:=f0 (R e50 h22) (R e51 h23);
let h3:=f1 (R e12 h21) (R e11 h17);
let h1:=f2 (R e5 h12) (R e4 h3);
s01 (L e3 h1) (fun h2=>let h0:=f2 (R e0 h2) (R e1 h3);
let h8:=f2 (L e7 h2) (L e10 h3);
let h10:=f1 (R e31 h21) (L e26 h8);
let h6:=f0 (R e20 h10) (R e22 h20);
let h7:=f2 (L e6 h2) (R e24 h10);
let h11:=f1 (L e21 h6) (L e25 h7);
let h13:=f2 (L e8 h2) (L e32 h11);
let h15:=f0 (L e33 h11) (R e39 h20);
B (L e40 h15) (L e52 h24) (L e37 h13)) (fun h2=>let h14:=f2 (L e34 h12) (L e9 h2);
let h25:=f0 (L e52 h24) (L e38 h14);
let h13:=f2 (R e37 h25) (L e8 h2);
let h15:=f1 (R e40 h25) (R e39 h20);
let h11:=f0 (R e33 h15) (R e32 h13);
let h6:=f1 (R e21 h11) (R e22 h20);
let h7:=f2 (R e25 h11) (L e6 h2);
B (R e31 h21) (L e20 h6) (L e24 h7)))) (fun h12=>let h17:=f1 (R e44 h18) (L e35 h12);
let h22:=f0 (L e45 h17) (L e29 h9);
let h16:=f2 (R e41 h22) (L e14 h4);
let h23:=f1 (L e48 h19) (L e42 h16);
let h21:=f2 (R e50 h22) (R e51 h23);
let h3:=f0 (R e11 h17) (R e12 h21);
let h0:=f2 (R e1 h3) (R e2 h24);
let h1:=f1 (R e4 h3) (R e5 h12);
let h2:=f0 (L e3 h1) (L e0 h0);
let h14:=f1 (L e9 h2) (L e34 h12);
s02 (R e23 h23) (fun h6=>let h10:=f1 (L e20 h6) (R e31 h21);
let h7:=f2 (L e6 h2) (R e24 h10);
let h8:=f2 (L e7 h2) (R e26 h10);
let h11:=f1 (L e21 h6) (L e25 h7);
let h13:=f2 (L e8 h2) (L e32 h11);
let h25:=f0 (L e38 h14) (L e37 h13);
let h15:=f2 (R e40 h25) (L e33 h11);
let h20:=f1 (L e22 h6) (L e39 h15);
let h26:=f0 (L e49 h20) (L e30 h9);
B (R e19 h26) (L e13 h4) (R e17 h15)) (fun h6=>let h20:=f1 (L e47 h19) (L e22 h6);
let h26:=f0 (L e49 h20) (L e30 h9);
let h5:=f2 (R e19 h26) (L e13 h4);
let h15:=f0 (R e39 h20) (L e17 h5);
let h25:=f2 (L e40 h15) (L e38 h14);
let h11:=f1 (R e33 h15) (L e21 h6);
B (L e8 h2) (L e32 h11) (R e37 h25))))) (fun h4=>let h5:=f0 (R e18 h24) (L e13 h4);
s12 (R e27 h18) (fun h9=>let h19:=f0 (L e28 h9) (L e16 h4);
let h26:=f2 (L e19 h5) (L e30 h9);
let h20:=f1 (L e47 h19) (R e49 h26);
let h15:=f2 (L e17 h5) (R e39 h20);
let h25:=f0 (L e52 h24) (L e40 h15);
s01 (R e33 h15) (fun h11=>let h6:=f2 (R e21 h11) (R e22 h20);
let h23:=f1 (L e48 h19) (L e23 h6);
let h16:=f0 (R e42 h23) (L e14 h4);
let h22:=f2 (L e41 h16) (L e29 h9);
let h17:=f1 (R e44 h18) (R e45 h22);
let h21:=f0 (R e51 h23) (R e50 h22);
let h3:=f2 (R e12 h21) (R e11 h17);
let h10:=f1 (R e31 h21) (L e20 h6);
let h0:=f0 (R e2 h24) (R e1 h3);
let h7:=f2 (R e25 h11) (R e24 h10);
let h8:=f0 (R e26 h10) (L e10 h3);
let h2:=f1 (L e0 h0) (R e6 h7);
let h13:=f2 (L e32 h11) (L e8 h2);
let h14:=f2 (R e38 h25) (L e9 h2);
let h1:=f0 (R e3 h2) (R e4 h3);
B (L e5 h1) (R e35 h17) (R e34 h14)) (fun h11=>let h13:=f2 (R e37 h25) (L e32 h11);
s02 (L e29 h9) (fun h22=>let h16:=f1 (R e41 h22) (L e14 h4);
let h23:=f2 (L e48 h19) (L e42 h16);
let h6:=f0 (R e21 h11) (R e23 h23);
let h21:=f1 (R e50 h22) (R e51 h23);
let h10:=f2 (L e20 h6) (R e31 h21);
let h7:=f0 (R e25 h11) (R e24 h10);
let h2:=f1 (R e6 h7) (R e8 h13);
let h8:=f0 (L e7 h2) (R e26 h10);
let h14:=f2 (R e38 h25) (L e9 h2);
let h3:=f2 (R e10 h8) (R e12 h21);
let h12:=f0 (R e36 h24) (R e34 h14);
let h17:=f1 (L e35 h12) (L e11 h3);
let h0:=f0 (R e0 h2) (R e1 h3);
B (R e5 h12) (R e3 h2) (R e4 h3)) (fun h22=>let h17:=f1 (R e44 h18) (R e45 h22);
s01 (R e8 h13) (fun h2=>let h0:=f2 (R e0 h2) (R e2 h24);
let h3:=f0 (R e11 h17) (L e1 h0);
let h7:=f2 (L e6 h2) (R e25 h11);
let h21:=f1 (L e12 h3) (R e50 h22);
let h23:=f2 (L e48 h19) (L e51 h21);
let h6:=f0 (R e21 h11) (R e23 h23);
B (L e20 h6) (R e31 h21) (L e24 h7)) (fun h2=>let h14:=f2 (R e38 h25) (L e9 h2);
let h12:=f0 (R e35 h17) (R e34 h14);
let h1:=f2 (R e5 h12) (R e3 h2);
let h3:=f0 (R e11 h17) (L e4 h1);
let h8:=f2 (L e10 h3) (L e7 h2);
let h21:=f1 (L e12 h3) (R e50 h22);
let h23:=f2 (L e48 h19) (L e51 h21);
let h0:=f2 (R e1 h3) (R e0 h2);
let h6:=f0 (R e21 h11) (R e23 h23);
B (L e20 h6) (R e31 h21) (L e26 h8))))) (fun h9=>let h26:=f1 (L e19 h5) (L e30 h9);
let h16:=f0 (R e43 h26) (L e14 h4);
let h22:=f1 (L e41 h16) (L e29 h9);
let h17:=f2 (R e44 h18) (R e45 h22);
let h12:=f0 (R e36 h24) (R e35 h17);
s01 (R e11 h17) (fun h3=>let h0:=f2 (R e1 h3) (R e2 h24);
let h21:=f2 (L e12 h3) (R e50 h22);
let h23:=f1 (L e42 h16) (L e51 h21);
let h19:=f0 (R e48 h23) (L e16 h4);
let h20:=f2 (L e47 h19) (R e49 h26);
let h6:=f0 (R e23 h23) (R e22 h20);
let h10:=f1 (L e20 h6) (R e31 h21);
let h15:=f1 (L e17 h5) (R e39 h20);
let h8:=f2 (L e10 h3) (R e26 h10);
let h11:=f2 (L e21 h6) (R e33 h15);
let h7:=f0 (R e24 h10) (R e25 h11);
let h2:=f1 (R e6 h7) (L e0 h0);
let h13:=f0 (L e8 h2) (L e32 h11);
let h14:=f2 (L e34 h12) (L e9 h2);
B (L e37 h13) (L e40 h15) (L e38 h14)) (fun h3=>let h1:=f2 (R e5 h12) (R e4 h3);
s02 (R e49 h26) (fun h20=>let h19:=f1 (R e47 h20) (L e16 h4);
let h23:=f2 (L e42 h16) (L e48 h19);
let h6:=f1 (R e22 h20) (R e23 h23);
let h21:=f0 (L e12 h3) (R e51 h23);
let h10:=f2 (R e31 h21) (L e20 h6);
let h8:=f0 (L e10 h3) (R e26 h10);
let h2:=f1 (R e7 h8) (L e3 h1);
let h7:=f0 (L e6 h2) (R e24 h10);
let h11:=f2 (L e25 h7) (L e21 h6);
let h13:=f0 (L e8 h2) (L e32 h11);
let h14:=f2 (L e34 h12) (L e9 h2);
let h15:=f1 (L e17 h5) (L e33 h11);
B (L e37 h13) (L e40 h15) (L e38 h14)) (fun h20=>let h15:=f1 (L e17 h5) (R e39 h20);
s01 (L e3 h1) (fun h2=>let h0:=f2 (R e0 h2) (R e1 h3);
let h8:=f2 (L e7 h2) (L e10 h3);
s01 (R e22 h20) (fun h6=>let h10:=f1 (L e20 h6) (L e26 h8);
let h11:=f2 (L e21 h6) (R e33 h15);
let h13:=f1 (L e8 h2) (L e32 h11);
B (L e6 h2) (R e24 h10) (R e25 h11)) (fun h6=>let h10:=f0 (L e20 h6) (L e26 h8);
let h21:=f2 (L e31 h10) (L e12 h3);
B (L e42 h16) (L e23 h6) (L e51 h21))) (fun h2=>let h14:=f2 (L e34 h12) (L e9 h2);
let h25:=f0 (L e40 h15) (L e38 h14);
let h13:=f2 (R e37 h25) (L e8 h2);
let h11:=f0 (R e33 h15) (R e32 h13);
let h6:=f1 (R e21 h11) (R e22 h20);
let h7:=f2 (R e25 h11) (L e6 h2);
let h10:=f0 (L e20 h6) (L e24 h7);
let h21:=f2 (L e31 h10) (L e12 h3);
B (L e42 h16) (L e23 h6) (L e51 h21))))))
  )
