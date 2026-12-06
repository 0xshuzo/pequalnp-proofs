theorem PEqualNP.Outside.L_lib_27360 : (∀ (E : List (Nat × Nat)),
  E = [(0, 11), (0, 22), (0, 29), (1, 4), (1, 7), (1, 10), (1, 18), (2, 4), (2, 6), (2, 18), (2, 19), (3, 9), (3, 11), (3, 29), (4, 9), (4, 29), (5, 7), (5, 11), (5, 18), (6, 13), (6, 16), (6, 26), (7, 14), (7, 15), (8, 12), (8, 14), (8, 21), (8, 23), (8, 25), (8, 28), (9, 10), (9, 20), (10, 14), (10, 17), (11, 13), (11, 15), (11, 16), (11, 20), (12, 26), (12, 27), (12, 28), (13, 17), (14, 22), (15, 22), (16, 18), (17, 20), (17, 26), (19, 22), (19, 26), (19, 29), (21, 24), (21, 28), (23, 25), (23, 27), (24, 26), (24, 27), (25, 26)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 8) (col 28) (col v)
  have e0 : c 0 ≠ c 11 := perm_ne he29 he0
  have e1 : c 0 ≠ c 22 := perm_ne he29 he1
  have e2 : c 0 ≠ c 29 := perm_ne he29 he2
  have e3 : c 1 ≠ c 4 := perm_ne he29 he3
  have e4 : c 1 ≠ c 7 := perm_ne he29 he4
  have e5 : c 1 ≠ c 10 := perm_ne he29 he5
  have e6 : c 1 ≠ c 18 := perm_ne he29 he6
  have e7 : c 2 ≠ c 4 := perm_ne he29 he7
  have e8 : c 2 ≠ c 6 := perm_ne he29 he8
  have e9 : c 2 ≠ c 18 := perm_ne he29 he9
  have e10 : c 2 ≠ c 19 := perm_ne he29 he10
  have e11 : c 3 ≠ c 9 := perm_ne he29 he11
  have e12 : c 3 ≠ c 11 := perm_ne he29 he12
  have e13 : c 3 ≠ c 29 := perm_ne he29 he13
  have e14 : c 4 ≠ c 9 := perm_ne he29 he14
  have e15 : c 4 ≠ c 29 := perm_ne he29 he15
  have e16 : c 5 ≠ c 7 := perm_ne he29 he16
  have e17 : c 5 ≠ c 11 := perm_ne he29 he17
  have e18 : c 5 ≠ c 18 := perm_ne he29 he18
  have e19 : c 6 ≠ c 13 := perm_ne he29 he19
  have e20 : c 6 ≠ c 16 := perm_ne he29 he20
  have e21 : c 6 ≠ c 26 := perm_ne he29 he21
  have e22 : c 7 ≠ c 14 := perm_ne he29 he22
  have e23 : c 7 ≠ c 15 := perm_ne he29 he23
  have e24 : c 8 ≠ c 12 := perm_ne he29 he24
  have e25 : c 8 ≠ c 14 := perm_ne he29 he25
  have e26 : c 8 ≠ c 21 := perm_ne he29 he26
  have e27 : c 8 ≠ c 23 := perm_ne he29 he27
  have e28 : c 8 ≠ c 25 := perm_ne he29 he28
  have e30 : c 9 ≠ c 10 := perm_ne he29 he30
  have e31 : c 9 ≠ c 20 := perm_ne he29 he31
  have e32 : c 10 ≠ c 14 := perm_ne he29 he32
  have e33 : c 10 ≠ c 17 := perm_ne he29 he33
  have e34 : c 11 ≠ c 13 := perm_ne he29 he34
  have e35 : c 11 ≠ c 15 := perm_ne he29 he35
  have e36 : c 11 ≠ c 16 := perm_ne he29 he36
  have e37 : c 11 ≠ c 20 := perm_ne he29 he37
  have e38 : c 12 ≠ c 26 := perm_ne he29 he38
  have e39 : c 12 ≠ c 27 := perm_ne he29 he39
  have e40 : c 12 ≠ c 28 := perm_ne he29 he40
  have e41 : c 13 ≠ c 17 := perm_ne he29 he41
  have e42 : c 14 ≠ c 22 := perm_ne he29 he42
  have e43 : c 15 ≠ c 22 := perm_ne he29 he43
  have e44 : c 16 ≠ c 18 := perm_ne he29 he44
  have e45 : c 17 ≠ c 20 := perm_ne he29 he45
  have e46 : c 17 ≠ c 26 := perm_ne he29 he46
  have e47 : c 19 ≠ c 22 := perm_ne he29 he47
  have e48 : c 19 ≠ c 26 := perm_ne he29 he48
  have e49 : c 19 ≠ c 29 := perm_ne he29 he49
  have e50 : c 21 ≠ c 24 := perm_ne he29 he50
  have e51 : c 21 ≠ c 28 := perm_ne he29 he51
  have e52 : c 23 ≠ c 25 := perm_ne he29 he52
  have e53 : c 23 ≠ c 27 := perm_ne he29 he53
  have e54 : c 24 ≠ c 26 := perm_ne he29 he54
  have e55 : c 24 ≠ c 27 := perm_ne he29 he55
  have e56 : c 25 ≠ c 26 := perm_ne he29 he56
  have h8 : c 8 = 0 := perm_a _ _
  have h28 : c 28 = 1 := perm_b he29
  exact (
let h12:=f2 (L e24 h8) (R e40 h28);
let h21:=f2 (L e26 h8) (R e51 h28);
s01 (L e38 h12) (fun h26=>let h24:=f1 (R e54 h26) (L e50 h21);
let h27:=f0 (L e55 h24) (L e39 h12);
s12 (L e27 h8) (fun h23=>let h25:=f2 (L e28 h8) (L e52 h23);
s12 (R e21 h26) (fun h6=>s02 (R e8 h6) (fun h2=>s12 (R e46 h26) (fun h17=>s02 (R e33 h17) (fun h10=>s02 (L e20 h6) (fun h16=>s12 (R e5 h10) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
s12 (R e36 h16) (fun h11=>let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h14:=f1 (L e25 h8) (L e22 h7);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4)) (fun h11=>let h3:=f0 (R e11 h9) (R e12 h11);
let h13:=f0 (L e19 h6) (L e34 h11);
let h20:=f0 (L e31 h9) (L e37 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14))) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
let h20:=f0 (L e45 h17) (L e31 h9);
s12 (R e36 h16) (fun h11=>let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1)) (fun h11=>let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h13:=f0 (L e19 h6) (L e34 h11);
let h14:=f2 (L e25 h8) (L e22 h7);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19)))) (fun h16=>let h18:=f1 (L e9 h2) (L e44 h16);
let h1:=f2 (R e5 h10) (R e6 h18);
let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h20:=f0 (L e45 h17) (L e31 h9);
let h11:=f1 (R e37 h20) (R e36 h16);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1))) (fun h10=>let h14:=f1 (L e25 h8) (L e32 h10);
s02 (R e22 h14) (fun h7=>let h1:=f1 (R e4 h7) (R e5 h10);
let h4:=f2 (L e7 h2) (L e3 h1);
let h18:=f2 (L e9 h2) (L e6 h1);
let h5:=f1 (R e16 h7) (R e18 h18);
let h16:=f0 (L e20 h6) (R e44 h18);
let h11:=f2 (R e36 h16) (L e17 h5);
let h13:=f0 (L e19 h6) (L e34 h11);
let h15:=f1 (L e23 h7) (L e35 h11);
let h20:=f0 (L e45 h17) (L e37 h11);
let h9:=f1 (R e31 h20) (L e14 h4);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e42 h14) (L e47 h19)) (fun h7=>s01 (R e16 h7) (fun h5=>s12 (L e17 h5) (fun h11=>let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
let h29:=f2 (L e2 h0) (L e49 h19);
let h3:=f0 (R e12 h11) (R e13 h29);
let h4:=f1 (L e7 h2) (R e15 h29);
B (L e11 h3) (L e14 h4) (R e30 h10)) (fun h11=>let h13:=f0 (L e19 h6) (L e34 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
let h20:=f0 (L e45 h17) (L e37 h11);
let h9:=f1 (R e31 h20) (R e30 h10);
let h3:=f0 (R e11 h9) (R e12 h11);
let h4:=f2 (L e7 h2) (R e14 h9);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e42 h14) (L e47 h19))) (fun h5=>let h18:=f2 (L e9 h2) (L e18 h5);
let h16:=f0 (L e20 h6) (R e44 h18);
let h11:=f2 (R e36 h16) (L e17 h5);
let h13:=f0 (L e19 h6) (L e34 h11);
let h20:=f0 (L e45 h17) (L e37 h11);
let h9:=f1 (R e31 h20) (R e30 h10);
let h3:=f0 (R e11 h9) (R e12 h11);
let h4:=f2 (L e7 h2) (R e14 h9);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e42 h14) (L e47 h19))))) (fun h17=>let h13:=f0 (L e19 h6) (R e41 h17);
s02 (L e20 h6) (fun h16=>s12 (R e34 h13) (fun h11=>let h20:=f0 (L e37 h11) (L e45 h17);
s12 (L e7 h2) (fun h4=>let h9:=f2 (R e31 h20) (L e14 h4);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
let h7:=f2 (R e23 h15) (R e22 h14);
let h10:=f0 (R e32 h14) (L e30 h9);
B (R e5 h10) (R e3 h4) (R e4 h7)) (fun h4=>let h9:=f1 (R e31 h20) (L e14 h4);
let h10:=f0 (L e30 h9) (R e33 h17);
let h1:=f1 (R e5 h10) (R e3 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h14:=f1 (L e25 h8) (L e22 h7);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4))) (fun h11=>s01 (R e33 h17) (fun h10=>s12 (R e5 h10) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
let h20:=f0 (L e31 h9) (L e37 h11);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14)) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h14:=f2 (L e25 h8) (L e22 h7);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19))) (fun h10=>let h14:=f2 (L e25 h8) (L e32 h10);
s02 (R e5 h10) (fun h1=>let h7:=f1 (L e4 h1) (R e22 h14);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h5:=f0 (R e16 h7) (R e17 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
let h29:=f1 (L e2 h0) (L e49 h19);
let h3:=f0 (R e13 h29) (R e12 h11);
let h4:=f2 (L e3 h1) (R e15 h29);
B (L e11 h3) (R e30 h10) (L e14 h4)) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h18:=f1 (L e9 h2) (L e6 h1);
let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19))))) (fun h16=>let h11:=f1 (R e34 h13) (R e36 h16);
let h18:=f1 (L e9 h2) (L e44 h16);
let h20:=f0 (L e37 h11) (L e45 h17);
s02 (R e6 h18) (fun h1=>let h10:=f1 (L e5 h1) (R e33 h17);
let h14:=f2 (L e25 h8) (L e32 h10);
let h7:=f1 (L e4 h1) (R e22 h14);
let h9:=f2 (R e31 h20) (R e30 h10);
let h3:=f0 (R e12 h11) (R e11 h9);
let h4:=f1 (L e3 h1) (R e14 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e47 h19) (L e42 h14)) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e31 h20) (L e14 h4);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1))))) (fun h2=>let h19:=f1 (R e48 h26) (L e10 h2);
s01 (L e7 h2) (fun h4=>let h29:=f2 (L e15 h4) (L e49 h19);
s12 (R e3 h4) (fun h1=>let h18:=f0 (L e6 h1) (L e9 h2);
let h16:=f2 (R e44 h18) (L e20 h6);
s01 (R e36 h16) (fun h11=>let h0:=f1 (R e0 h11) (R e2 h29);
let h3:=f1 (R e12 h11) (R e13 h29);
let h9:=f2 (L e14 h4) (L e11 h3);
let h10:=f0 (L e5 h1) (L e30 h9);
let h13:=f2 (L e34 h11) (L e19 h6);
let h17:=f1 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9)) (fun h11=>let h0:=f0 (R e0 h11) (R e2 h29);
let h3:=f0 (R e12 h11) (R e13 h29);
let h5:=f2 (R e18 h18) (R e17 h11);
let h7:=f0 (L e4 h1) (L e16 h5);
let h15:=f2 (L e23 h7) (L e35 h11);
B (L e1 h0) (L e47 h19) (L e43 h15))) (fun h1=>s01 (L e4 h1) (fun h7=>s01 (L e5 h1) (fun h10=>s01 (R e2 h29) (fun h0=>let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e22 h7) (R e42 h22);
let h15:=f1 (L e23 h7) (R e43 h22);
let h11:=f2 (L e0 h0) (R e35 h15);
let h13:=f0 (L e19 h6) (L e34 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
let h18:=f1 (L e44 h16) (L e6 h1);
B (R e16 h7) (R e18 h18) (R e17 h11)) (fun h0=>s02 (L e0 h0) (fun h11=>let h3:=f1 (R e12 h11) (R e13 h29);
let h9:=f2 (L e14 h4) (L e11 h3);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9)) (fun h11=>let h5:=f1 (R e16 h7) (R e17 h11);
let h13:=f0 (L e19 h6) (L e34 h11);
let h15:=f1 (L e23 h7) (L e35 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
B (L e44 h16) (L e18 h5) (L e6 h1)))) (fun h10=>let h9:=f2 (L e14 h4) (R e30 h10);
let h14:=f2 (L e22 h7) (L e32 h10);
let h17:=f2 (R e46 h26) (L e33 h10);
let h22:=f0 (L e47 h19) (L e42 h14);
let h0:=f1 (R e1 h22) (R e2 h29);
let h13:=f0 (L e19 h6) (R e41 h17);
let h11:=f2 (R e34 h13) (L e0 h0);
let h15:=f1 (L e23 h7) (L e35 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
let h18:=f1 (L e44 h16) (L e6 h1);
B (R e16 h7) (R e18 h18) (R e17 h11))) (fun h7=>let h14:=f2 (L e25 h8) (L e22 h7);
let h22:=f0 (L e47 h19) (L e42 h14);
let h0:=f1 (R e1 h22) (R e2 h29);
let h15:=f2 (R e43 h22) (L e23 h7);
let h11:=f0 (L e0 h0) (R e35 h15);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (R e46 h26) (L e41 h13);
let h20:=f2 (L e37 h11) (L e45 h17);
let h3:=f1 (R e12 h11) (R e13 h29);
let h5:=f2 (R e17 h11) (R e16 h7);
B (L e14 h4) (L e11 h3) (R e31 h20)))) (fun h4=>s01 (L e9 h2) (fun h18=>let h1:=f2 (R e6 h18) (R e3 h4);
let h16:=f2 (R e44 h18) (L e20 h6);
s12 (R e46 h26) (fun h17=>let h10:=f0 (R e33 h17) (L e5 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h20:=f0 (L e45 h17) (L e31 h9);
let h11:=f1 (R e37 h20) (R e36 h16);
let h3:=f0 (R e12 h11) (R e11 h9);
let h5:=f2 (R e18 h18) (R e17 h11);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1)) (fun h17=>let h13:=f0 (L e19 h6) (R e41 h17);
let h11:=f1 (R e34 h13) (R e36 h16);
let h20:=f0 (L e37 h11) (L e45 h17);
let h5:=f2 (R e18 h18) (R e17 h11);
let h9:=f2 (R e31 h20) (L e14 h4);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1))) (fun h18=>s12 (L e25 h8) (fun h14=>s02 (R e3 h4) (fun h1=>let h7:=f2 (L e4 h1) (R e22 h14);
let h10:=f2 (L e5 h1) (R e32 h14);
let h17:=f1 (R e46 h26) (L e33 h10);
let h5:=f0 (R e18 h18) (R e16 h7);
let h9:=f0 (L e14 h4) (R e30 h10);
let h20:=f2 (L e31 h9) (L e45 h17);
let h11:=f1 (L e17 h5) (R e37 h20);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h3:=f2 (R e11 h9) (R e12 h11);
B (L e2 h0) (L e15 h4) (L e13 h3)) (fun h1=>let h7:=f0 (R e22 h14) (L e4 h1);
let h10:=f0 (R e32 h14) (L e5 h1);
let h5:=f2 (R e16 h7) (R e18 h18);
let h9:=f2 (R e30 h10) (L e14 h4);
s01 (L e17 h5) (fun h11=>let h3:=f1 (R e12 h11) (R e11 h9);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9)) (fun h11=>let h3:=f0 (R e12 h11) (R e11 h9);
let h15:=f2 (L e23 h7) (L e35 h11);
let h20:=f0 (L e37 h11) (L e31 h9);
let h22:=f0 (L e42 h14) (L e43 h15);
let h29:=f2 (L e13 h3) (L e15 h4);
B (R e1 h22) (R e0 h11) (R e2 h29)))) (fun h14=>let h22:=f0 (L e47 h19) (L e42 h14);
s02 (R e3 h4) (fun h1=>let h7:=f1 (L e4 h1) (R e22 h14);
let h10:=f1 (L e5 h1) (R e32 h14);
let h15:=f2 (R e43 h22) (L e23 h7);
let h17:=f2 (R e46 h26) (L e33 h10);
let h13:=f0 (L e19 h6) (R e41 h17);
let h11:=f1 (R e34 h13) (R e35 h15);
let h20:=f0 (L e37 h11) (L e45 h17);
let h0:=f2 (R e1 h22) (R e0 h11);
let h9:=f2 (R e31 h20) (L e14 h4);
let h29:=f0 (L e15 h4) (L e2 h0);
B (R e13 h29) (R e12 h11) (R e11 h9)) (fun h1=>s02 (L e14 h4) (fun h9=>let h10:=f1 (L e30 h9) (L e5 h1);
let h17:=f2 (R e46 h26) (L e33 h10);
let h20:=f1 (L e31 h9) (L e45 h17);
let h13:=f0 (L e19 h6) (R e41 h17);
let h11:=f2 (R e34 h13) (R e37 h20);
let h15:=f1 (R e43 h22) (L e35 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
let h0:=f1 (R e1 h22) (R e0 h11);
let h3:=f1 (R e11 h9) (R e12 h11);
let h5:=f0 (R e18 h18) (R e17 h11);
B (L e16 h5) (R e23 h15) (L e4 h1)) (fun h9=>s12 (R e1 h22) (fun h0=>s02 (L e0 h0) (fun h11=>let h3:=f1 (R e12 h11) (R e11 h9);
let h5:=f2 (R e17 h11) (R e18 h18);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (R e46 h26) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9)) (fun h11=>let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h13:=f0 (L e19 h6) (L e34 h11);
B (R e43 h22) (L e23 h7) (L e35 h11))) (fun h0=>let h29:=f0 (L e15 h4) (L e2 h0);
let h3:=f1 (R e13 h29) (R e11 h9);
let h11:=f0 (L e12 h3) (L e0 h0);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (R e46 h26) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9))))))))) (fun h6=>s01 (R e8 h6) (fun h2=>s12 (R e46 h26) (fun h17=>let h13:=f0 (R e41 h17) (L e19 h6);
s01 (L e20 h6) (fun h16=>s12 (R e34 h13) (fun h11=>s02 (R e33 h17) (fun h10=>s12 (R e5 h10) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h14:=f1 (L e25 h8) (L e22 h7);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4)) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
let h20:=f0 (L e37 h11) (L e31 h9);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1))) (fun h10=>let h14:=f1 (L e25 h8) (L e32 h10);
s01 (R e5 h10) (fun h1=>let h7:=f2 (L e4 h1) (R e22 h14);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h5:=f0 (R e17 h11) (R e16 h7);
let h19:=f1 (L e10 h2) (R e47 h22);
let h29:=f2 (L e2 h0) (L e49 h19);
let h3:=f0 (R e12 h11) (R e13 h29);
let h4:=f1 (L e3 h1) (R e15 h29);
B (L e11 h3) (L e14 h4) (R e30 h10)) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h18:=f2 (L e9 h2) (L e6 h1);
let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4)))) (fun h11=>let h20:=f0 (L e45 h17) (L e37 h11);
s12 (L e7 h2) (fun h4=>let h9:=f2 (R e31 h20) (L e14 h4);
let h10:=f0 (R e33 h17) (L e30 h9);
let h1:=f2 (R e5 h10) (R e3 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h14:=f2 (L e25 h8) (L e22 h7);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19)) (fun h4=>let h9:=f1 (R e31 h20) (L e14 h4);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
let h7:=f1 (R e23 h15) (R e22 h14);
let h10:=f0 (L e30 h9) (R e32 h14);
B (R e5 h10) (R e4 h7) (R e3 h4)))) (fun h16=>let h11:=f2 (R e34 h13) (R e36 h16);
let h18:=f2 (L e9 h2) (L e44 h16);
let h20:=f0 (L e45 h17) (L e37 h11);
s01 (R e6 h18) (fun h1=>let h10:=f2 (L e5 h1) (R e33 h17);
let h14:=f1 (L e25 h8) (L e32 h10);
let h7:=f2 (L e4 h1) (R e22 h14);
let h9:=f1 (R e31 h20) (R e30 h10);
let h3:=f0 (R e11 h9) (R e12 h11);
let h4:=f2 (L e3 h1) (R e14 h9);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e42 h14) (L e47 h19)) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e31 h20) (L e14 h4);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14)))) (fun h17=>s01 (R e33 h17) (fun h10=>s01 (L e20 h6) (fun h16=>s12 (R e5 h10) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
let h20:=f0 (L e31 h9) (L e45 h17);
s12 (R e36 h16) (fun h11=>let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h13:=f0 (L e34 h11) (L e19 h6);
let h14:=f1 (L e25 h8) (L e22 h7);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4)) (fun h11=>let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14))) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
s12 (R e36 h16) (fun h11=>let h3:=f0 (R e12 h11) (R e11 h9);
let h13:=f0 (L e34 h11) (L e19 h6);
let h20:=f0 (L e37 h11) (L e31 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1)) (fun h11=>let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h14:=f2 (L e25 h8) (L e22 h7);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19)))) (fun h16=>let h18:=f2 (L e9 h2) (L e44 h16);
let h1:=f1 (R e5 h10) (R e6 h18);
let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h20:=f0 (L e31 h9) (L e45 h17);
let h11:=f2 (R e37 h20) (R e36 h16);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14))) (fun h10=>let h14:=f2 (L e25 h8) (L e32 h10);
s01 (R e22 h14) (fun h7=>let h1:=f2 (R e4 h7) (R e5 h10);
let h4:=f1 (L e7 h2) (L e3 h1);
let h18:=f1 (L e9 h2) (L e6 h1);
let h5:=f2 (R e16 h7) (R e18 h18);
let h16:=f0 (R e44 h18) (L e20 h6);
let h11:=f1 (R e36 h16) (L e17 h5);
let h13:=f0 (L e34 h11) (L e19 h6);
let h15:=f2 (L e23 h7) (L e35 h11);
let h20:=f0 (L e37 h11) (L e45 h17);
let h9:=f2 (R e31 h20) (L e14 h4);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e47 h19) (L e42 h14)) (fun h7=>s02 (R e16 h7) (fun h5=>s12 (L e17 h5) (fun h11=>let h13:=f0 (L e34 h11) (L e19 h6);
let h16:=f0 (L e36 h11) (L e20 h6);
let h20:=f0 (L e37 h11) (L e45 h17);
let h9:=f2 (R e31 h20) (R e30 h10);
let h3:=f0 (R e12 h11) (R e11 h9);
let h4:=f1 (L e7 h2) (R e14 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e47 h19) (L e42 h14)) (fun h11=>let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
let h29:=f1 (L e2 h0) (L e49 h19);
let h3:=f0 (R e13 h29) (R e12 h11);
let h4:=f2 (L e7 h2) (R e15 h29);
B (L e11 h3) (R e30 h10) (L e14 h4))) (fun h5=>let h18:=f1 (L e9 h2) (L e18 h5);
let h16:=f0 (R e44 h18) (L e20 h6);
let h11:=f1 (R e36 h16) (L e17 h5);
let h13:=f0 (L e34 h11) (L e19 h6);
let h20:=f0 (L e37 h11) (L e45 h17);
let h9:=f2 (R e31 h20) (R e30 h10);
let h3:=f0 (R e12 h11) (R e11 h9);
let h4:=f1 (L e7 h2) (R e14 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e47 h19) (L e42 h14)))))) (fun h2=>let h19:=f2 (R e48 h26) (L e10 h2);
s02 (L e7 h2) (fun h4=>let h29:=f1 (L e15 h4) (L e49 h19);
s12 (R e3 h4) (fun h1=>s02 (L e4 h1) (fun h7=>s02 (L e5 h1) (fun h10=>s02 (R e2 h29) (fun h0=>let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e22 h7) (R e42 h22);
let h15:=f2 (L e23 h7) (R e43 h22);
let h11:=f1 (L e0 h0) (R e35 h15);
let h13:=f0 (L e34 h11) (L e19 h6);
let h16:=f0 (L e36 h11) (L e20 h6);
let h18:=f2 (L e44 h16) (L e6 h1);
B (R e16 h7) (R e17 h11) (R e18 h18)) (fun h0=>s01 (L e0 h0) (fun h11=>let h3:=f2 (R e12 h11) (R e13 h29);
let h9:=f1 (L e14 h4) (L e11 h3);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h11=>let h5:=f2 (R e16 h7) (R e17 h11);
let h13:=f0 (L e34 h11) (L e19 h6);
let h15:=f2 (L e23 h7) (L e35 h11);
let h16:=f0 (L e36 h11) (L e20 h6);
B (L e44 h16) (L e6 h1) (L e18 h5)))) (fun h10=>let h9:=f1 (L e14 h4) (R e30 h10);
let h14:=f1 (L e22 h7) (L e32 h10);
let h17:=f1 (R e46 h26) (L e33 h10);
let h22:=f0 (L e42 h14) (L e47 h19);
let h0:=f2 (R e1 h22) (R e2 h29);
let h13:=f0 (R e41 h17) (L e19 h6);
let h11:=f1 (R e34 h13) (L e0 h0);
let h15:=f2 (L e23 h7) (L e35 h11);
let h16:=f0 (L e36 h11) (L e20 h6);
let h18:=f2 (L e44 h16) (L e6 h1);
B (R e16 h7) (R e17 h11) (R e18 h18))) (fun h7=>let h14:=f1 (L e25 h8) (L e22 h7);
let h22:=f0 (L e42 h14) (L e47 h19);
let h0:=f2 (R e1 h22) (R e2 h29);
let h15:=f1 (R e43 h22) (L e23 h7);
let h11:=f0 (R e35 h15) (L e0 h0);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (R e46 h26) (L e41 h13);
let h20:=f1 (L e37 h11) (L e45 h17);
let h3:=f2 (R e12 h11) (R e13 h29);
let h5:=f1 (R e17 h11) (R e16 h7);
B (L e14 h4) (R e31 h20) (L e11 h3))) (fun h1=>let h18:=f0 (L e9 h2) (L e6 h1);
let h16:=f1 (R e44 h18) (L e20 h6);
s02 (R e36 h16) (fun h11=>let h0:=f2 (R e0 h11) (R e2 h29);
let h3:=f2 (R e12 h11) (R e13 h29);
let h9:=f1 (L e14 h4) (L e11 h3);
let h10:=f0 (L e30 h9) (L e5 h1);
let h13:=f1 (L e34 h11) (L e19 h6);
let h17:=f2 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h11=>let h0:=f0 (R e2 h29) (R e0 h11);
let h3:=f0 (R e13 h29) (R e12 h11);
let h5:=f1 (R e18 h18) (R e17 h11);
let h7:=f0 (L e16 h5) (L e4 h1);
let h15:=f1 (L e23 h7) (L e35 h11);
B (L e1 h0) (L e43 h15) (L e47 h19)))) (fun h4=>s02 (L e9 h2) (fun h18=>let h1:=f1 (R e6 h18) (R e3 h4);
let h16:=f1 (R e44 h18) (L e20 h6);
s12 (R e46 h26) (fun h17=>let h13:=f0 (R e41 h17) (L e19 h6);
let h11:=f2 (R e34 h13) (R e36 h16);
let h20:=f0 (L e45 h17) (L e37 h11);
let h5:=f1 (R e18 h18) (R e17 h11);
let h9:=f1 (R e31 h20) (L e14 h4);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14)) (fun h17=>let h10:=f0 (L e5 h1) (R e33 h17);
let h9:=f1 (R e30 h10) (L e14 h4);
let h20:=f0 (L e31 h9) (L e45 h17);
let h11:=f2 (R e37 h20) (R e36 h16);
let h3:=f0 (R e11 h9) (R e12 h11);
let h5:=f1 (R e18 h18) (R e17 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14))) (fun h18=>s12 (L e25 h8) (fun h14=>let h22:=f0 (L e42 h14) (L e47 h19);
s01 (R e3 h4) (fun h1=>let h7:=f2 (L e4 h1) (R e22 h14);
let h10:=f2 (L e5 h1) (R e32 h14);
let h15:=f1 (R e43 h22) (L e23 h7);
let h17:=f1 (R e46 h26) (L e33 h10);
let h13:=f0 (R e41 h17) (L e19 h6);
let h11:=f2 (R e34 h13) (R e35 h15);
let h20:=f0 (L e45 h17) (L e37 h11);
let h0:=f1 (R e1 h22) (R e0 h11);
let h9:=f1 (R e31 h20) (L e14 h4);
let h29:=f0 (L e2 h0) (L e15 h4);
B (R e13 h29) (R e11 h9) (R e12 h11)) (fun h1=>s01 (L e14 h4) (fun h9=>let h10:=f2 (L e30 h9) (L e5 h1);
let h17:=f1 (R e46 h26) (L e33 h10);
let h20:=f2 (L e31 h9) (L e45 h17);
let h13:=f0 (R e41 h17) (L e19 h6);
let h11:=f1 (R e34 h13) (R e37 h20);
let h15:=f2 (R e43 h22) (L e35 h11);
let h16:=f0 (L e36 h11) (L e20 h6);
let h0:=f2 (R e1 h22) (R e0 h11);
let h3:=f2 (R e11 h9) (R e12 h11);
let h5:=f0 (R e17 h11) (R e18 h18);
B (L e16 h5) (L e4 h1) (R e23 h15)) (fun h9=>s12 (R e1 h22) (fun h0=>let h29:=f0 (L e2 h0) (L e15 h4);
let h3:=f2 (R e13 h29) (R e11 h9);
let h11:=f0 (L e0 h0) (L e12 h3);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (R e46 h26) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h0=>s01 (L e0 h0) (fun h11=>let h3:=f2 (R e12 h11) (R e11 h9);
let h5:=f1 (R e17 h11) (R e18 h18);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (R e46 h26) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h11=>let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h13:=f0 (L e34 h11) (L e19 h6);
B (R e43 h22) (L e35 h11) (L e23 h7)))))) (fun h14=>s01 (R e3 h4) (fun h1=>let h7:=f1 (L e4 h1) (R e22 h14);
let h10:=f1 (L e5 h1) (R e32 h14);
let h17:=f2 (R e46 h26) (L e33 h10);
let h5:=f0 (R e16 h7) (R e18 h18);
let h9:=f0 (R e30 h10) (L e14 h4);
let h20:=f1 (L e31 h9) (L e45 h17);
let h11:=f2 (L e17 h5) (R e37 h20);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h3:=f1 (R e11 h9) (R e12 h11);
B (L e2 h0) (L e13 h3) (L e15 h4)) (fun h1=>let h7:=f0 (L e4 h1) (R e22 h14);
let h10:=f0 (L e5 h1) (R e32 h14);
let h5:=f1 (R e16 h7) (R e18 h18);
let h9:=f1 (R e30 h10) (L e14 h4);
s02 (L e17 h5) (fun h11=>let h3:=f2 (R e12 h11) (R e11 h9);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h11=>let h3:=f0 (R e11 h9) (R e12 h11);
let h15:=f1 (L e23 h7) (L e35 h11);
let h20:=f0 (L e31 h9) (L e37 h11);
let h22:=f0 (L e43 h15) (L e42 h14);
let h29:=f1 (L e13 h3) (L e15 h4);
B (R e1 h22) (R e2 h29) (R e0 h11))))))))) (fun h23=>let h25:=f1 (L e28 h8) (L e52 h23);
s12 (R e21 h26) (fun h6=>s02 (R e8 h6) (fun h2=>s12 (R e46 h26) (fun h17=>s02 (R e33 h17) (fun h10=>s02 (L e20 h6) (fun h16=>s12 (R e5 h10) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
s12 (R e36 h16) (fun h11=>let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h14:=f1 (L e25 h8) (L e22 h7);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4)) (fun h11=>let h3:=f0 (R e11 h9) (R e12 h11);
let h13:=f0 (L e19 h6) (L e34 h11);
let h20:=f0 (L e31 h9) (L e37 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14))) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
let h20:=f0 (L e45 h17) (L e31 h9);
s12 (R e36 h16) (fun h11=>let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1)) (fun h11=>let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h13:=f0 (L e19 h6) (L e34 h11);
let h14:=f2 (L e25 h8) (L e22 h7);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19)))) (fun h16=>let h18:=f1 (L e9 h2) (L e44 h16);
let h1:=f2 (R e5 h10) (R e6 h18);
let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h20:=f0 (L e45 h17) (L e31 h9);
let h11:=f1 (R e37 h20) (R e36 h16);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1))) (fun h10=>let h14:=f1 (L e25 h8) (L e32 h10);
s02 (R e22 h14) (fun h7=>let h1:=f1 (R e4 h7) (R e5 h10);
let h4:=f2 (L e7 h2) (L e3 h1);
let h18:=f2 (L e9 h2) (L e6 h1);
let h5:=f1 (R e16 h7) (R e18 h18);
let h16:=f0 (L e20 h6) (R e44 h18);
let h11:=f2 (R e36 h16) (L e17 h5);
let h13:=f0 (L e19 h6) (L e34 h11);
let h15:=f1 (L e23 h7) (L e35 h11);
let h20:=f0 (L e45 h17) (L e37 h11);
let h9:=f1 (R e31 h20) (L e14 h4);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e42 h14) (L e47 h19)) (fun h7=>s01 (R e16 h7) (fun h5=>s12 (L e17 h5) (fun h11=>let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
let h29:=f2 (L e2 h0) (L e49 h19);
let h3:=f0 (R e12 h11) (R e13 h29);
let h4:=f1 (L e7 h2) (R e15 h29);
B (L e11 h3) (L e14 h4) (R e30 h10)) (fun h11=>let h13:=f0 (L e19 h6) (L e34 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
let h20:=f0 (L e45 h17) (L e37 h11);
let h9:=f1 (R e31 h20) (R e30 h10);
let h3:=f0 (R e11 h9) (R e12 h11);
let h4:=f2 (L e7 h2) (R e14 h9);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e42 h14) (L e47 h19))) (fun h5=>let h18:=f2 (L e9 h2) (L e18 h5);
let h16:=f0 (L e20 h6) (R e44 h18);
let h11:=f2 (R e36 h16) (L e17 h5);
let h13:=f0 (L e19 h6) (L e34 h11);
let h20:=f0 (L e45 h17) (L e37 h11);
let h9:=f1 (R e31 h20) (R e30 h10);
let h3:=f0 (R e11 h9) (R e12 h11);
let h4:=f2 (L e7 h2) (R e14 h9);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e42 h14) (L e47 h19))))) (fun h17=>let h13:=f0 (L e19 h6) (R e41 h17);
s02 (L e20 h6) (fun h16=>s12 (R e34 h13) (fun h11=>let h20:=f0 (L e37 h11) (L e45 h17);
s12 (L e7 h2) (fun h4=>let h9:=f2 (R e31 h20) (L e14 h4);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
let h7:=f2 (R e23 h15) (R e22 h14);
let h10:=f0 (R e32 h14) (L e30 h9);
B (R e5 h10) (R e3 h4) (R e4 h7)) (fun h4=>let h9:=f1 (R e31 h20) (L e14 h4);
let h10:=f0 (L e30 h9) (R e33 h17);
let h1:=f1 (R e5 h10) (R e3 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h14:=f1 (L e25 h8) (L e22 h7);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4))) (fun h11=>s01 (R e33 h17) (fun h10=>s12 (R e5 h10) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
let h20:=f0 (L e31 h9) (L e37 h11);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14)) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h14:=f2 (L e25 h8) (L e22 h7);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19))) (fun h10=>let h14:=f2 (L e25 h8) (L e32 h10);
s02 (R e5 h10) (fun h1=>let h7:=f1 (L e4 h1) (R e22 h14);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h5:=f0 (R e16 h7) (R e17 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
let h29:=f1 (L e2 h0) (L e49 h19);
let h3:=f0 (R e13 h29) (R e12 h11);
let h4:=f2 (L e3 h1) (R e15 h29);
B (L e11 h3) (R e30 h10) (L e14 h4)) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h18:=f1 (L e9 h2) (L e6 h1);
let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19))))) (fun h16=>let h11:=f1 (R e34 h13) (R e36 h16);
let h18:=f1 (L e9 h2) (L e44 h16);
let h20:=f0 (L e37 h11) (L e45 h17);
s02 (R e6 h18) (fun h1=>let h10:=f1 (L e5 h1) (R e33 h17);
let h14:=f2 (L e25 h8) (L e32 h10);
let h7:=f1 (L e4 h1) (R e22 h14);
let h9:=f2 (R e31 h20) (R e30 h10);
let h3:=f0 (R e12 h11) (R e11 h9);
let h4:=f1 (L e3 h1) (R e14 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e47 h19) (L e42 h14)) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e31 h20) (L e14 h4);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1))))) (fun h2=>let h19:=f1 (R e48 h26) (L e10 h2);
s01 (L e7 h2) (fun h4=>let h29:=f2 (L e15 h4) (L e49 h19);
s12 (R e3 h4) (fun h1=>let h18:=f0 (L e6 h1) (L e9 h2);
let h16:=f2 (R e44 h18) (L e20 h6);
s01 (R e36 h16) (fun h11=>let h0:=f1 (R e0 h11) (R e2 h29);
let h3:=f1 (R e12 h11) (R e13 h29);
let h9:=f2 (L e14 h4) (L e11 h3);
let h10:=f0 (L e5 h1) (L e30 h9);
let h13:=f2 (L e34 h11) (L e19 h6);
let h17:=f1 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9)) (fun h11=>let h0:=f0 (R e0 h11) (R e2 h29);
let h3:=f0 (R e12 h11) (R e13 h29);
let h5:=f2 (R e18 h18) (R e17 h11);
let h7:=f0 (L e4 h1) (L e16 h5);
let h15:=f2 (L e23 h7) (L e35 h11);
B (L e1 h0) (L e47 h19) (L e43 h15))) (fun h1=>s01 (L e4 h1) (fun h7=>s01 (L e5 h1) (fun h10=>s01 (R e2 h29) (fun h0=>let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e22 h7) (R e42 h22);
let h15:=f1 (L e23 h7) (R e43 h22);
let h11:=f2 (L e0 h0) (R e35 h15);
let h13:=f0 (L e19 h6) (L e34 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
let h18:=f1 (L e44 h16) (L e6 h1);
B (R e16 h7) (R e18 h18) (R e17 h11)) (fun h0=>s02 (L e0 h0) (fun h11=>let h3:=f1 (R e12 h11) (R e13 h29);
let h9:=f2 (L e14 h4) (L e11 h3);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9)) (fun h11=>let h5:=f1 (R e16 h7) (R e17 h11);
let h13:=f0 (L e19 h6) (L e34 h11);
let h15:=f1 (L e23 h7) (L e35 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
B (L e44 h16) (L e18 h5) (L e6 h1)))) (fun h10=>let h9:=f2 (L e14 h4) (R e30 h10);
let h14:=f2 (L e22 h7) (L e32 h10);
let h17:=f2 (R e46 h26) (L e33 h10);
let h22:=f0 (L e47 h19) (L e42 h14);
let h0:=f1 (R e1 h22) (R e2 h29);
let h13:=f0 (L e19 h6) (R e41 h17);
let h11:=f2 (R e34 h13) (L e0 h0);
let h15:=f1 (L e23 h7) (L e35 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
let h18:=f1 (L e44 h16) (L e6 h1);
B (R e16 h7) (R e18 h18) (R e17 h11))) (fun h7=>let h14:=f2 (L e25 h8) (L e22 h7);
let h22:=f0 (L e47 h19) (L e42 h14);
let h0:=f1 (R e1 h22) (R e2 h29);
let h15:=f2 (R e43 h22) (L e23 h7);
let h11:=f0 (L e0 h0) (R e35 h15);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (R e46 h26) (L e41 h13);
let h20:=f2 (L e37 h11) (L e45 h17);
let h3:=f1 (R e12 h11) (R e13 h29);
let h5:=f2 (R e17 h11) (R e16 h7);
B (L e14 h4) (L e11 h3) (R e31 h20)))) (fun h4=>s01 (L e9 h2) (fun h18=>let h1:=f2 (R e6 h18) (R e3 h4);
let h16:=f2 (R e44 h18) (L e20 h6);
s12 (R e46 h26) (fun h17=>let h10:=f0 (R e33 h17) (L e5 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h20:=f0 (L e45 h17) (L e31 h9);
let h11:=f1 (R e37 h20) (R e36 h16);
let h3:=f0 (R e12 h11) (R e11 h9);
let h5:=f2 (R e18 h18) (R e17 h11);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1)) (fun h17=>let h13:=f0 (L e19 h6) (R e41 h17);
let h11:=f1 (R e34 h13) (R e36 h16);
let h20:=f0 (L e37 h11) (L e45 h17);
let h5:=f2 (R e18 h18) (R e17 h11);
let h9:=f2 (R e31 h20) (L e14 h4);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1))) (fun h18=>s12 (L e25 h8) (fun h14=>s02 (R e3 h4) (fun h1=>let h7:=f2 (L e4 h1) (R e22 h14);
let h10:=f2 (L e5 h1) (R e32 h14);
let h17:=f1 (R e46 h26) (L e33 h10);
let h5:=f0 (R e18 h18) (R e16 h7);
let h9:=f0 (L e14 h4) (R e30 h10);
let h20:=f2 (L e31 h9) (L e45 h17);
let h11:=f1 (L e17 h5) (R e37 h20);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h3:=f2 (R e11 h9) (R e12 h11);
B (L e2 h0) (L e15 h4) (L e13 h3)) (fun h1=>let h7:=f0 (R e22 h14) (L e4 h1);
let h10:=f0 (R e32 h14) (L e5 h1);
let h5:=f2 (R e16 h7) (R e18 h18);
let h9:=f2 (R e30 h10) (L e14 h4);
s01 (L e17 h5) (fun h11=>let h3:=f1 (R e12 h11) (R e11 h9);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9)) (fun h11=>let h3:=f0 (R e12 h11) (R e11 h9);
let h15:=f2 (L e23 h7) (L e35 h11);
let h20:=f0 (L e37 h11) (L e31 h9);
let h22:=f0 (L e42 h14) (L e43 h15);
let h29:=f2 (L e13 h3) (L e15 h4);
B (R e1 h22) (R e0 h11) (R e2 h29)))) (fun h14=>let h22:=f0 (L e47 h19) (L e42 h14);
s02 (R e3 h4) (fun h1=>let h7:=f1 (L e4 h1) (R e22 h14);
let h10:=f1 (L e5 h1) (R e32 h14);
let h15:=f2 (R e43 h22) (L e23 h7);
let h17:=f2 (R e46 h26) (L e33 h10);
let h13:=f0 (L e19 h6) (R e41 h17);
let h11:=f1 (R e34 h13) (R e35 h15);
let h20:=f0 (L e37 h11) (L e45 h17);
let h0:=f2 (R e1 h22) (R e0 h11);
let h9:=f2 (R e31 h20) (L e14 h4);
let h29:=f0 (L e15 h4) (L e2 h0);
B (R e13 h29) (R e12 h11) (R e11 h9)) (fun h1=>s02 (L e14 h4) (fun h9=>let h10:=f1 (L e30 h9) (L e5 h1);
let h17:=f2 (R e46 h26) (L e33 h10);
let h20:=f1 (L e31 h9) (L e45 h17);
let h13:=f0 (L e19 h6) (R e41 h17);
let h11:=f2 (R e34 h13) (R e37 h20);
let h15:=f1 (R e43 h22) (L e35 h11);
let h16:=f0 (L e20 h6) (L e36 h11);
let h0:=f1 (R e1 h22) (R e0 h11);
let h3:=f1 (R e11 h9) (R e12 h11);
let h5:=f0 (R e18 h18) (R e17 h11);
B (L e16 h5) (R e23 h15) (L e4 h1)) (fun h9=>s12 (R e1 h22) (fun h0=>s02 (L e0 h0) (fun h11=>let h3:=f1 (R e12 h11) (R e11 h9);
let h5:=f2 (R e17 h11) (R e18 h18);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (R e46 h26) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9)) (fun h11=>let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h13:=f0 (L e19 h6) (L e34 h11);
B (R e43 h22) (L e23 h7) (L e35 h11))) (fun h0=>let h29:=f0 (L e15 h4) (L e2 h0);
let h3:=f1 (R e13 h29) (R e11 h9);
let h11:=f0 (L e12 h3) (L e0 h0);
let h13:=f2 (L e34 h11) (L e19 h6);
let h16:=f2 (L e36 h11) (L e20 h6);
let h17:=f1 (R e46 h26) (L e41 h13);
B (L e37 h11) (L e45 h17) (L e31 h9))))))))) (fun h6=>s01 (R e8 h6) (fun h2=>s12 (R e46 h26) (fun h17=>let h13:=f0 (R e41 h17) (L e19 h6);
s01 (L e20 h6) (fun h16=>s12 (R e34 h13) (fun h11=>s02 (R e33 h17) (fun h10=>s12 (R e5 h10) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h14:=f1 (L e25 h8) (L e22 h7);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4)) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
let h20:=f0 (L e37 h11) (L e31 h9);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1))) (fun h10=>let h14:=f1 (L e25 h8) (L e32 h10);
s01 (R e5 h10) (fun h1=>let h7:=f2 (L e4 h1) (R e22 h14);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h5:=f0 (R e17 h11) (R e16 h7);
let h19:=f1 (L e10 h2) (R e47 h22);
let h29:=f2 (L e2 h0) (L e49 h19);
let h3:=f0 (R e12 h11) (R e13 h29);
let h4:=f1 (L e3 h1) (R e15 h29);
B (L e11 h3) (L e14 h4) (R e30 h10)) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h18:=f2 (L e9 h2) (L e6 h1);
let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4)))) (fun h11=>let h20:=f0 (L e45 h17) (L e37 h11);
s12 (L e7 h2) (fun h4=>let h9:=f2 (R e31 h20) (L e14 h4);
let h10:=f0 (R e33 h17) (L e30 h9);
let h1:=f2 (R e5 h10) (R e3 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h14:=f2 (L e25 h8) (L e22 h7);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19)) (fun h4=>let h9:=f1 (R e31 h20) (L e14 h4);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
let h7:=f1 (R e23 h15) (R e22 h14);
let h10:=f0 (L e30 h9) (R e32 h14);
B (R e5 h10) (R e4 h7) (R e3 h4)))) (fun h16=>let h11:=f2 (R e34 h13) (R e36 h16);
let h18:=f2 (L e9 h2) (L e44 h16);
let h20:=f0 (L e45 h17) (L e37 h11);
s01 (R e6 h18) (fun h1=>let h10:=f2 (L e5 h1) (R e33 h17);
let h14:=f1 (L e25 h8) (L e32 h10);
let h7:=f2 (L e4 h1) (R e22 h14);
let h9:=f1 (R e31 h20) (R e30 h10);
let h3:=f0 (R e11 h9) (R e12 h11);
let h4:=f2 (L e3 h1) (R e14 h9);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e42 h14) (L e47 h19)) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e31 h20) (L e14 h4);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14)))) (fun h17=>s01 (R e33 h17) (fun h10=>s01 (L e20 h6) (fun h16=>s12 (R e5 h10) (fun h1=>let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h18:=f2 (L e9 h2) (L e6 h1);
let h20:=f0 (L e31 h9) (L e45 h17);
s12 (R e36 h16) (fun h11=>let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h13:=f0 (L e34 h11) (L e19 h6);
let h14:=f1 (L e25 h8) (L e22 h7);
let h15:=f0 (L e35 h11) (L e23 h7);
let h22:=f2 (L e43 h15) (L e42 h14);
let h0:=f0 (R e0 h11) (R e1 h22);
let h19:=f1 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e49 h19) (L e15 h4)) (fun h11=>let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14))) (fun h1=>let h4:=f1 (L e7 h2) (L e3 h1);
let h9:=f2 (R e30 h10) (L e14 h4);
let h18:=f1 (L e9 h2) (L e6 h1);
s12 (R e36 h16) (fun h11=>let h3:=f0 (R e12 h11) (R e11 h9);
let h13:=f0 (L e34 h11) (L e19 h6);
let h20:=f0 (L e37 h11) (L e31 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
let h22:=f2 (L e1 h0) (L e47 h19);
let h14:=f1 (L e25 h8) (R e42 h22);
let h15:=f0 (L e35 h11) (R e43 h22);
B (R e23 h15) (R e22 h14) (L e4 h1)) (fun h11=>let h5:=f0 (R e18 h18) (R e17 h11);
let h7:=f1 (L e16 h5) (L e4 h1);
let h14:=f2 (L e25 h8) (L e22 h7);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
B (L e2 h0) (L e15 h4) (L e49 h19)))) (fun h16=>let h18:=f2 (L e9 h2) (L e44 h16);
let h1:=f1 (R e5 h10) (R e6 h18);
let h4:=f2 (L e7 h2) (L e3 h1);
let h9:=f1 (R e30 h10) (L e14 h4);
let h20:=f0 (L e31 h9) (L e45 h17);
let h11:=f2 (R e37 h20) (R e36 h16);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h19:=f2 (L e10 h2) (R e49 h29);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14))) (fun h10=>let h14:=f2 (L e25 h8) (L e32 h10);
s01 (R e22 h14) (fun h7=>let h1:=f2 (R e4 h7) (R e5 h10);
let h4:=f1 (L e7 h2) (L e3 h1);
let h18:=f1 (L e9 h2) (L e6 h1);
let h5:=f2 (R e16 h7) (R e18 h18);
let h16:=f0 (R e44 h18) (L e20 h6);
let h11:=f1 (R e36 h16) (L e17 h5);
let h13:=f0 (L e34 h11) (L e19 h6);
let h15:=f2 (L e23 h7) (L e35 h11);
let h20:=f0 (L e37 h11) (L e45 h17);
let h9:=f2 (R e31 h20) (L e14 h4);
let h3:=f0 (R e12 h11) (R e11 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e47 h19) (L e42 h14)) (fun h7=>s02 (R e16 h7) (fun h5=>s12 (L e17 h5) (fun h11=>let h13:=f0 (L e34 h11) (L e19 h6);
let h16:=f0 (L e36 h11) (L e20 h6);
let h20:=f0 (L e37 h11) (L e45 h17);
let h9:=f2 (R e31 h20) (R e30 h10);
let h3:=f0 (R e12 h11) (R e11 h9);
let h4:=f1 (L e7 h2) (R e14 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e47 h19) (L e42 h14)) (fun h11=>let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h19:=f2 (L e10 h2) (R e47 h22);
let h29:=f1 (L e2 h0) (L e49 h19);
let h3:=f0 (R e13 h29) (R e12 h11);
let h4:=f2 (L e7 h2) (R e15 h29);
B (L e11 h3) (R e30 h10) (L e14 h4))) (fun h5=>let h18:=f1 (L e9 h2) (L e18 h5);
let h16:=f0 (R e44 h18) (L e20 h6);
let h11:=f1 (R e36 h16) (L e17 h5);
let h13:=f0 (L e34 h11) (L e19 h6);
let h20:=f0 (L e37 h11) (L e45 h17);
let h9:=f2 (R e31 h20) (R e30 h10);
let h3:=f0 (R e12 h11) (R e11 h9);
let h4:=f1 (L e7 h2) (R e14 h9);
let h29:=f2 (L e13 h3) (L e15 h4);
let h0:=f0 (R e0 h11) (R e2 h29);
let h19:=f1 (L e10 h2) (R e49 h29);
B (L e1 h0) (L e47 h19) (L e42 h14)))))) (fun h2=>let h19:=f2 (R e48 h26) (L e10 h2);
s02 (L e7 h2) (fun h4=>let h29:=f1 (L e15 h4) (L e49 h19);
s12 (R e3 h4) (fun h1=>s02 (L e4 h1) (fun h7=>s02 (L e5 h1) (fun h10=>s02 (R e2 h29) (fun h0=>let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e22 h7) (R e42 h22);
let h15:=f2 (L e23 h7) (R e43 h22);
let h11:=f1 (L e0 h0) (R e35 h15);
let h13:=f0 (L e34 h11) (L e19 h6);
let h16:=f0 (L e36 h11) (L e20 h6);
let h18:=f2 (L e44 h16) (L e6 h1);
B (R e16 h7) (R e17 h11) (R e18 h18)) (fun h0=>s01 (L e0 h0) (fun h11=>let h3:=f2 (R e12 h11) (R e13 h29);
let h9:=f1 (L e14 h4) (L e11 h3);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h11=>let h5:=f2 (R e16 h7) (R e17 h11);
let h13:=f0 (L e34 h11) (L e19 h6);
let h15:=f2 (L e23 h7) (L e35 h11);
let h16:=f0 (L e36 h11) (L e20 h6);
B (L e44 h16) (L e6 h1) (L e18 h5)))) (fun h10=>let h9:=f1 (L e14 h4) (R e30 h10);
let h14:=f1 (L e22 h7) (L e32 h10);
let h17:=f1 (R e46 h26) (L e33 h10);
let h22:=f0 (L e42 h14) (L e47 h19);
let h0:=f2 (R e1 h22) (R e2 h29);
let h13:=f0 (R e41 h17) (L e19 h6);
let h11:=f1 (R e34 h13) (L e0 h0);
let h15:=f2 (L e23 h7) (L e35 h11);
let h16:=f0 (L e36 h11) (L e20 h6);
let h18:=f2 (L e44 h16) (L e6 h1);
B (R e16 h7) (R e17 h11) (R e18 h18))) (fun h7=>let h14:=f1 (L e25 h8) (L e22 h7);
let h22:=f0 (L e42 h14) (L e47 h19);
let h0:=f2 (R e1 h22) (R e2 h29);
let h15:=f1 (R e43 h22) (L e23 h7);
let h11:=f0 (R e35 h15) (L e0 h0);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (R e46 h26) (L e41 h13);
let h20:=f1 (L e37 h11) (L e45 h17);
let h3:=f2 (R e12 h11) (R e13 h29);
let h5:=f1 (R e17 h11) (R e16 h7);
B (L e14 h4) (R e31 h20) (L e11 h3))) (fun h1=>let h18:=f0 (L e9 h2) (L e6 h1);
let h16:=f1 (R e44 h18) (L e20 h6);
s02 (R e36 h16) (fun h11=>let h0:=f2 (R e0 h11) (R e2 h29);
let h3:=f2 (R e12 h11) (R e13 h29);
let h9:=f1 (L e14 h4) (L e11 h3);
let h10:=f0 (L e30 h9) (L e5 h1);
let h13:=f1 (L e34 h11) (L e19 h6);
let h17:=f2 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h11=>let h0:=f0 (R e2 h29) (R e0 h11);
let h3:=f0 (R e13 h29) (R e12 h11);
let h5:=f1 (R e18 h18) (R e17 h11);
let h7:=f0 (L e16 h5) (L e4 h1);
let h15:=f1 (L e23 h7) (L e35 h11);
B (L e1 h0) (L e43 h15) (L e47 h19)))) (fun h4=>s02 (L e9 h2) (fun h18=>let h1:=f1 (R e6 h18) (R e3 h4);
let h16:=f1 (R e44 h18) (L e20 h6);
s12 (R e46 h26) (fun h17=>let h13:=f0 (R e41 h17) (L e19 h6);
let h11:=f2 (R e34 h13) (R e36 h16);
let h20:=f0 (L e45 h17) (L e37 h11);
let h5:=f1 (R e18 h18) (R e17 h11);
let h9:=f1 (R e31 h20) (L e14 h4);
let h3:=f0 (R e11 h9) (R e12 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14)) (fun h17=>let h10:=f0 (L e5 h1) (R e33 h17);
let h9:=f1 (R e30 h10) (L e14 h4);
let h20:=f0 (L e31 h9) (L e45 h17);
let h11:=f2 (R e37 h20) (R e36 h16);
let h3:=f0 (R e11 h9) (R e12 h11);
let h5:=f1 (R e18 h18) (R e17 h11);
let h29:=f1 (L e13 h3) (L e15 h4);
let h0:=f0 (R e2 h29) (R e0 h11);
let h22:=f1 (L e1 h0) (L e47 h19);
let h14:=f2 (L e25 h8) (R e42 h22);
let h15:=f0 (R e43 h22) (L e35 h11);
B (R e23 h15) (L e4 h1) (R e22 h14))) (fun h18=>s12 (L e25 h8) (fun h14=>let h22:=f0 (L e42 h14) (L e47 h19);
s01 (R e3 h4) (fun h1=>let h7:=f2 (L e4 h1) (R e22 h14);
let h10:=f2 (L e5 h1) (R e32 h14);
let h15:=f1 (R e43 h22) (L e23 h7);
let h17:=f1 (R e46 h26) (L e33 h10);
let h13:=f0 (R e41 h17) (L e19 h6);
let h11:=f2 (R e34 h13) (R e35 h15);
let h20:=f0 (L e45 h17) (L e37 h11);
let h0:=f1 (R e1 h22) (R e0 h11);
let h9:=f1 (R e31 h20) (L e14 h4);
let h29:=f0 (L e2 h0) (L e15 h4);
B (R e13 h29) (R e11 h9) (R e12 h11)) (fun h1=>s01 (L e14 h4) (fun h9=>let h10:=f2 (L e30 h9) (L e5 h1);
let h17:=f1 (R e46 h26) (L e33 h10);
let h20:=f2 (L e31 h9) (L e45 h17);
let h13:=f0 (R e41 h17) (L e19 h6);
let h11:=f1 (R e34 h13) (R e37 h20);
let h15:=f2 (R e43 h22) (L e35 h11);
let h16:=f0 (L e36 h11) (L e20 h6);
let h0:=f2 (R e1 h22) (R e0 h11);
let h3:=f2 (R e11 h9) (R e12 h11);
let h5:=f0 (R e17 h11) (R e18 h18);
B (L e16 h5) (L e4 h1) (R e23 h15)) (fun h9=>s12 (R e1 h22) (fun h0=>let h29:=f0 (L e2 h0) (L e15 h4);
let h3:=f2 (R e13 h29) (R e11 h9);
let h11:=f0 (L e0 h0) (L e12 h3);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (R e46 h26) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h0=>s01 (L e0 h0) (fun h11=>let h3:=f2 (R e12 h11) (R e11 h9);
let h5:=f1 (R e17 h11) (R e18 h18);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (R e46 h26) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h11=>let h5:=f0 (R e17 h11) (R e18 h18);
let h7:=f2 (L e16 h5) (L e4 h1);
let h13:=f0 (L e34 h11) (L e19 h6);
B (R e43 h22) (L e35 h11) (L e23 h7)))))) (fun h14=>s01 (R e3 h4) (fun h1=>let h7:=f1 (L e4 h1) (R e22 h14);
let h10:=f1 (L e5 h1) (R e32 h14);
let h17:=f2 (R e46 h26) (L e33 h10);
let h5:=f0 (R e16 h7) (R e18 h18);
let h9:=f0 (R e30 h10) (L e14 h4);
let h20:=f1 (L e31 h9) (L e45 h17);
let h11:=f2 (L e17 h5) (R e37 h20);
let h15:=f0 (L e23 h7) (L e35 h11);
let h22:=f1 (L e43 h15) (L e42 h14);
let h0:=f0 (R e1 h22) (R e0 h11);
let h3:=f1 (R e11 h9) (R e12 h11);
B (L e2 h0) (L e13 h3) (L e15 h4)) (fun h1=>let h7:=f0 (L e4 h1) (R e22 h14);
let h10:=f0 (L e5 h1) (R e32 h14);
let h5:=f1 (R e16 h7) (R e18 h18);
let h9:=f1 (R e30 h10) (L e14 h4);
s02 (L e17 h5) (fun h11=>let h3:=f2 (R e12 h11) (R e11 h9);
let h13:=f1 (L e34 h11) (L e19 h6);
let h16:=f1 (L e36 h11) (L e20 h6);
let h17:=f2 (L e33 h10) (L e41 h13);
B (L e37 h11) (L e31 h9) (L e45 h17)) (fun h11=>let h3:=f0 (R e11 h9) (R e12 h11);
let h15:=f1 (L e23 h7) (L e35 h11);
let h20:=f0 (L e31 h9) (L e37 h11);
let h22:=f0 (L e43 h15) (L e42 h14);
let h29:=f1 (L e13 h3) (L e15 h4);
B (R e1 h22) (R e2 h29) (R e0 h11)))))))))) (fun h26=>let h24:=f0 (R e54 h26) (L e50 h21);
let h25:=f2 (L e28 h8) (R e56 h26);
let h27:=f1 (L e55 h24) (L e39 h12);
B (L e27 h8) (R e53 h27) (R e52 h25))
  )
