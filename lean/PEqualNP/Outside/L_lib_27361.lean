import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27361 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 15), (0, 25), (1, 5), (1, 9), (1, 19), (1, 28), (2, 12), (2, 19), (2, 22), (3, 8), (3, 14), (3, 25), (3, 26), (4, 12), (4, 24), (4, 28), (5, 12), (5, 20), (6, 12), (6, 16), (6, 25), (7, 12), (7, 20), (7, 29), (8, 21), (8, 29), (9, 12), (9, 16), (10, 11), (10, 15), (10, 27), (11, 12), (11, 15), (12, 14), (12, 18), (12, 21), (12, 23), (12, 26), (13, 17), (13, 23), (13, 27), (14, 22), (15, 17), (15, 23), (16, 19), (16, 22), (17, 23), (18, 19), (18, 28), (20, 24), (20, 28), (21, 24), (22, 25), (23, 27), (24, 29), (26, 29)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 9) (col 12) (col v)
  have e0 : c 0 ≠ c 8 := perm_ne he27 he0
  have e1 : c 0 ≠ c 15 := perm_ne he27 he1
  have e2 : c 0 ≠ c 25 := perm_ne he27 he2
  have e3 : c 1 ≠ c 5 := perm_ne he27 he3
  have e4 : c 1 ≠ c 9 := perm_ne he27 he4
  have e5 : c 1 ≠ c 19 := perm_ne he27 he5
  have e6 : c 1 ≠ c 28 := perm_ne he27 he6
  have e7 : c 2 ≠ c 12 := perm_ne he27 he7
  have e8 : c 2 ≠ c 19 := perm_ne he27 he8
  have e9 : c 2 ≠ c 22 := perm_ne he27 he9
  have e10 : c 3 ≠ c 8 := perm_ne he27 he10
  have e11 : c 3 ≠ c 14 := perm_ne he27 he11
  have e12 : c 3 ≠ c 25 := perm_ne he27 he12
  have e13 : c 3 ≠ c 26 := perm_ne he27 he13
  have e14 : c 4 ≠ c 12 := perm_ne he27 he14
  have e15 : c 4 ≠ c 24 := perm_ne he27 he15
  have e16 : c 4 ≠ c 28 := perm_ne he27 he16
  have e17 : c 5 ≠ c 12 := perm_ne he27 he17
  have e18 : c 5 ≠ c 20 := perm_ne he27 he18
  have e19 : c 6 ≠ c 12 := perm_ne he27 he19
  have e20 : c 6 ≠ c 16 := perm_ne he27 he20
  have e21 : c 6 ≠ c 25 := perm_ne he27 he21
  have e22 : c 7 ≠ c 12 := perm_ne he27 he22
  have e23 : c 7 ≠ c 20 := perm_ne he27 he23
  have e24 : c 7 ≠ c 29 := perm_ne he27 he24
  have e25 : c 8 ≠ c 21 := perm_ne he27 he25
  have e26 : c 8 ≠ c 29 := perm_ne he27 he26
  have e28 : c 9 ≠ c 16 := perm_ne he27 he28
  have e29 : c 10 ≠ c 11 := perm_ne he27 he29
  have e30 : c 10 ≠ c 15 := perm_ne he27 he30
  have e31 : c 10 ≠ c 27 := perm_ne he27 he31
  have e32 : c 11 ≠ c 12 := perm_ne he27 he32
  have e33 : c 11 ≠ c 15 := perm_ne he27 he33
  have e34 : c 12 ≠ c 14 := perm_ne he27 he34
  have e35 : c 12 ≠ c 18 := perm_ne he27 he35
  have e36 : c 12 ≠ c 21 := perm_ne he27 he36
  have e37 : c 12 ≠ c 23 := perm_ne he27 he37
  have e38 : c 12 ≠ c 26 := perm_ne he27 he38
  have e39 : c 13 ≠ c 17 := perm_ne he27 he39
  have e40 : c 13 ≠ c 23 := perm_ne he27 he40
  have e41 : c 13 ≠ c 27 := perm_ne he27 he41
  have e42 : c 14 ≠ c 22 := perm_ne he27 he42
  have e43 : c 15 ≠ c 17 := perm_ne he27 he43
  have e44 : c 15 ≠ c 23 := perm_ne he27 he44
  have e45 : c 16 ≠ c 19 := perm_ne he27 he45
  have e46 : c 16 ≠ c 22 := perm_ne he27 he46
  have e47 : c 17 ≠ c 23 := perm_ne he27 he47
  have e48 : c 18 ≠ c 19 := perm_ne he27 he48
  have e49 : c 18 ≠ c 28 := perm_ne he27 he49
  have e50 : c 20 ≠ c 24 := perm_ne he27 he50
  have e51 : c 20 ≠ c 28 := perm_ne he27 he51
  have e52 : c 21 ≠ c 24 := perm_ne he27 he52
  have e53 : c 22 ≠ c 25 := perm_ne he27 he53
  have e54 : c 23 ≠ c 27 := perm_ne he27 he54
  have e55 : c 24 ≠ c 29 := perm_ne he27 he55
  have e56 : c 26 ≠ c 29 := perm_ne he27 he56
  have h9 : c 9 = 0 := perm_a _ _
  have h12 : c 12 = 1 := perm_b he27
  exact (
s12 (R e4 h9) (fun h1=>s02 (R e7 h12) (fun h2=>let h19:=f2 (L e8 h2) (L e5 h1);
let h16:=f1 (L e28 h9) (R e45 h19);
let h18:=f0 (L e35 h12) (R e48 h19);
let h22:=f2 (L e9 h2) (L e46 h16);
let h14:=f0 (L e34 h12) (R e42 h22);
let h28:=f2 (L e49 h18) (L e6 h1);
let h4:=f0 (R e14 h12) (R e16 h28);
s02 (L e36 h12) (fun h21=>s12 (R e11 h14) (fun h3=>let h8:=f2 (R e25 h21) (L e10 h3);
let h25:=f0 (L e12 h3) (L e53 h22);
let h0:=f1 (R e2 h25) (R e0 h8);
let h6:=f2 (R e21 h25) (R e19 h12);
s02 (R e32 h12) (fun h11=>let h15:=f2 (L e33 h11) (L e1 h0);
let h10:=f1 (R e29 h11) (R e30 h15);
let h23:=f0 (L e37 h12) (L e44 h15);
let h17:=f1 (R e47 h23) (L e43 h15);
let h13:=f2 (R e40 h23) (R e39 h17);
B (L e54 h23) (L e31 h10) (L e41 h13)) (fun h11=>let h15:=f0 (L e1 h0) (L e33 h11);
let h10:=f1 (R e30 h15) (R e29 h11);
let h23:=f2 (L e44 h15) (L e37 h12);
let h17:=f1 (L e43 h15) (R e47 h23);
let h13:=f0 (R e39 h17) (R e40 h23);
B (L e41 h13) (L e31 h10) (L e54 h23))) (fun h3=>let h8:=f1 (R e25 h21) (L e10 h3);
let h26:=f0 (L e38 h12) (L e13 h3);
let h29:=f2 (L e56 h26) (L e26 h8);
let h7:=f0 (R e22 h12) (R e24 h29);
let h20:=f1 (L e23 h7) (R e51 h28);
B (L e15 h4) (L e50 h20) (R e55 h29))) (fun h21=>let h24:=f1 (L e15 h4) (L e52 h21);
let h20:=f0 (R e50 h24) (R e51 h28);
let h5:=f2 (R e18 h20) (L e3 h1);
let h7:=f2 (R e23 h20) (R e22 h12);
let h29:=f0 (L e55 h24) (L e24 h7);
let h8:=f1 (R e26 h29) (R e25 h21);
let h3:=f2 (R e11 h14) (R e10 h8);
B (R e56 h29) (L e38 h12) (L e13 h3))) (fun h2=>let h19:=f0 (L e5 h1) (L e8 h2);
let h18:=f2 (R e48 h19) (L e35 h12);
let h28:=f0 (L e6 h1) (L e49 h18);
let h4:=f2 (R e16 h28) (R e14 h12);
s02 (L e36 h12) (fun h21=>let h24:=f1 (L e52 h21) (L e15 h4);
let h20:=f2 (R e51 h28) (R e50 h24);
let h5:=f0 (L e3 h1) (R e18 h20);
let h7:=f0 (R e22 h12) (R e23 h20);
let h29:=f2 (L e24 h7) (L e55 h24);
let h8:=f1 (R e25 h21) (R e26 h29);
let h26:=f0 (L e38 h12) (R e56 h29);
let h3:=f2 (R e13 h26) (R e10 h8);
let h14:=f0 (L e34 h12) (L e11 h3);
let h22:=f1 (L e42 h14) (L e9 h2);
let h16:=f2 (L e28 h9) (R e46 h22);
let h6:=f0 (R e19 h12) (R e20 h16);
B (L e21 h6) (L e53 h22) (L e12 h3)) (fun h21=>s02 (R e19 h12) (fun h6=>s12 (L e21 h6) (fun h25=>let h22:=f0 (R e53 h25) (L e9 h2);
let h14:=f2 (R e42 h22) (L e34 h12);
let h3:=f0 (R e12 h25) (R e11 h14);
let h8:=f1 (L e10 h3) (R e25 h21);
let h26:=f2 (L e13 h3) (L e38 h12);
let h29:=f0 (L e26 h8) (L e56 h26);
let h7:=f2 (R e24 h29) (R e22 h12);
let h20:=f1 (R e51 h28) (L e23 h7);
B (R e55 h29) (L e50 h20) (L e15 h4)) (fun h25=>s01 (R e2 h25) (fun h0=>let h8:=f1 (L e0 h0) (R e25 h21);
let h3:=f0 (R e10 h8) (R e12 h25);
let h14:=f2 (L e11 h3) (L e34 h12);
let h26:=f2 (L e13 h3) (L e38 h12);
let h29:=f0 (L e26 h8) (L e56 h26);
let h7:=f2 (R e24 h29) (R e22 h12);
let h20:=f1 (R e51 h28) (L e23 h7);
B (R e55 h29) (L e50 h20) (L e15 h4)) (fun h0=>let h8:=f0 (L e0 h0) (R e25 h21);
let h3:=f1 (R e10 h8) (R e12 h25);
s02 (R e32 h12) (fun h11=>let h15:=f2 (L e33 h11) (L e1 h0);
let h10:=f1 (R e29 h11) (R e30 h15);
let h23:=f0 (L e37 h12) (L e44 h15);
let h17:=f1 (R e47 h23) (L e43 h15);
let h13:=f2 (R e40 h23) (R e39 h17);
B (L e54 h23) (L e31 h10) (L e41 h13)) (fun h11=>let h15:=f0 (L e1 h0) (L e33 h11);
let h10:=f1 (R e30 h15) (R e29 h11);
let h23:=f2 (L e44 h15) (L e37 h12);
let h17:=f1 (L e43 h15) (R e47 h23);
let h13:=f0 (R e39 h17) (R e40 h23);
B (L e41 h13) (L e31 h10) (L e54 h23))))) (fun h6=>let h16:=f1 (L e28 h9) (L e20 h6);
let h22:=f0 (L e46 h16) (L e9 h2);
let h14:=f2 (R e42 h22) (L e34 h12);
let h25:=f1 (L e53 h22) (L e21 h6);
let h3:=f0 (R e12 h25) (R e11 h14);
let h8:=f1 (L e10 h3) (R e25 h21);
let h26:=f2 (L e13 h3) (L e38 h12);
let h29:=f0 (L e26 h8) (L e56 h26);
let h7:=f2 (R e24 h29) (R e22 h12);
let h20:=f1 (R e51 h28) (L e23 h7);
B (R e55 h29) (L e50 h20) (L e15 h4))))) (fun h1=>let h5:=f0 (R e17 h12) (L e3 h1);
s02 (R e19 h12) (fun h6=>s02 (R e22 h12) (fun h7=>s02 (R e14 h12) (fun h4=>let h28:=f1 (L e16 h4) (L e6 h1);
let h20:=f2 (L e18 h5) (R e51 h28);
let h24:=f1 (L e15 h4) (L e50 h20);
let h29:=f2 (L e24 h7) (L e55 h24);
let h26:=f0 (L e38 h12) (R e56 h29);
s12 (R e13 h26) (fun h3=>let h8:=f0 (L e10 h3) (R e26 h29);
let h21:=f2 (L e25 h8) (L e36 h12);
let h25:=f2 (L e21 h6) (L e12 h3);
let h0:=f1 (R e0 h8) (R e2 h25);
s02 (R e32 h12) (fun h11=>let h15:=f2 (L e33 h11) (L e1 h0);
let h10:=f1 (R e29 h11) (R e30 h15);
let h23:=f0 (L e37 h12) (L e44 h15);
let h17:=f1 (R e47 h23) (L e43 h15);
let h13:=f2 (R e40 h23) (R e39 h17);
B (L e54 h23) (L e31 h10) (L e41 h13)) (fun h11=>let h15:=f0 (L e1 h0) (L e33 h11);
let h10:=f1 (R e30 h15) (R e29 h11);
let h23:=f2 (L e44 h15) (L e37 h12);
let h17:=f1 (L e43 h15) (R e47 h23);
let h13:=f0 (R e39 h17) (R e40 h23);
B (L e41 h13) (L e31 h10) (L e54 h23))) (fun h3=>let h14:=f0 (L e34 h12) (L e11 h3);
let h25:=f1 (L e21 h6) (L e12 h3);
let h22:=f2 (L e42 h14) (R e53 h25);
let h2:=f0 (R e7 h12) (R e9 h22);
let h16:=f1 (L e20 h6) (R e46 h22);
B (L e8 h2) (L e45 h16) (L e5 h1))) (fun h4=>s02 (L e36 h12) (fun h21=>let h24:=f1 (L e52 h21) (L e15 h4);
let h20:=f2 (L e18 h5) (R e50 h24);
let h29:=f2 (L e24 h7) (L e55 h24);
let h8:=f1 (R e25 h21) (R e26 h29);
let h26:=f0 (L e38 h12) (R e56 h29);
let h3:=f2 (R e13 h26) (R e10 h8);
let h14:=f0 (L e34 h12) (L e11 h3);
let h25:=f1 (L e21 h6) (L e12 h3);
let h22:=f2 (L e42 h14) (R e53 h25);
let h2:=f0 (R e7 h12) (R e9 h22);
let h16:=f1 (L e20 h6) (R e46 h22);
B (L e8 h2) (L e45 h16) (L e5 h1)) (fun h21=>s01 (R e25 h21) (fun h8=>s12 (R e0 h8) (fun h0=>let h25:=f2 (L e21 h6) (L e2 h0);
let h3:=f1 (R e10 h8) (R e12 h25);
s02 (R e32 h12) (fun h11=>let h15:=f2 (L e33 h11) (L e1 h0);
let h10:=f1 (R e29 h11) (R e30 h15);
let h23:=f0 (L e37 h12) (L e44 h15);
let h17:=f1 (R e47 h23) (L e43 h15);
let h13:=f2 (R e40 h23) (R e39 h17);
B (L e54 h23) (L e31 h10) (L e41 h13)) (fun h11=>let h15:=f0 (L e1 h0) (L e33 h11);
let h10:=f1 (R e30 h15) (R e29 h11);
let h23:=f2 (L e44 h15) (L e37 h12);
let h17:=f1 (L e43 h15) (R e47 h23);
let h13:=f0 (R e39 h17) (R e40 h23);
B (L e41 h13) (L e31 h10) (L e54 h23))) (fun h0=>let h25:=f1 (L e21 h6) (L e2 h0);
let h3:=f2 (R e10 h8) (R e12 h25);
let h14:=f0 (L e34 h12) (L e11 h3);
let h22:=f2 (L e42 h14) (R e53 h25);
let h2:=f0 (R e7 h12) (R e9 h22);
let h16:=f1 (L e20 h6) (R e46 h22);
B (L e8 h2) (L e45 h16) (L e5 h1))) (fun h8=>let h29:=f2 (L e24 h7) (L e26 h8);
let h26:=f0 (L e38 h12) (R e56 h29);
let h3:=f2 (R e13 h26) (R e10 h8);
let h14:=f0 (L e34 h12) (L e11 h3);
let h25:=f1 (L e21 h6) (L e12 h3);
let h22:=f2 (L e42 h14) (R e53 h25);
let h2:=f0 (R e7 h12) (R e9 h22);
let h16:=f1 (L e20 h6) (R e46 h22);
B (L e8 h2) (L e45 h16) (L e5 h1))))) (fun h7=>let h20:=f1 (L e18 h5) (L e23 h7);
let h28:=f0 (L e51 h20) (L e6 h1);
let h4:=f2 (R e16 h28) (R e14 h12);
let h18:=f2 (R e49 h28) (L e35 h12);
let h24:=f0 (L e50 h20) (L e15 h4);
let h21:=f2 (R e52 h24) (L e36 h12);
let h29:=f1 (L e55 h24) (L e24 h7);
let h8:=f0 (R e26 h29) (R e25 h21);
s12 (R e0 h8) (fun h0=>let h25:=f2 (L e21 h6) (L e2 h0);
let h3:=f1 (R e10 h8) (R e12 h25);
s02 (R e32 h12) (fun h11=>let h15:=f2 (L e33 h11) (L e1 h0);
let h10:=f1 (R e29 h11) (R e30 h15);
let h23:=f0 (L e37 h12) (L e44 h15);
let h17:=f1 (R e47 h23) (L e43 h15);
let h13:=f2 (R e40 h23) (R e39 h17);
B (L e54 h23) (L e31 h10) (L e41 h13)) (fun h11=>let h15:=f0 (L e1 h0) (L e33 h11);
let h10:=f1 (R e30 h15) (R e29 h11);
let h23:=f2 (L e44 h15) (L e37 h12);
let h17:=f1 (L e43 h15) (R e47 h23);
let h13:=f0 (R e39 h17) (R e40 h23);
B (L e41 h13) (L e31 h10) (L e54 h23))) (fun h0=>let h25:=f1 (L e21 h6) (L e2 h0);
let h3:=f2 (R e10 h8) (R e12 h25);
let h14:=f0 (L e34 h12) (L e11 h3);
let h22:=f2 (L e42 h14) (R e53 h25);
let h2:=f0 (R e7 h12) (R e9 h22);
let h16:=f1 (L e20 h6) (R e46 h22);
B (L e8 h2) (L e45 h16) (L e5 h1)))) (fun h6=>let h16:=f1 (L e28 h9) (L e20 h6);
let h19:=f0 (L e45 h16) (L e5 h1);
let h2:=f2 (R e8 h19) (R e7 h12);
let h18:=f2 (R e48 h19) (L e35 h12);
let h22:=f0 (L e46 h16) (L e9 h2);
let h14:=f2 (R e42 h22) (L e34 h12);
let h25:=f1 (L e53 h22) (L e21 h6);
let h3:=f0 (R e12 h25) (R e11 h14);
let h26:=f2 (L e13 h3) (L e38 h12);
s02 (R e22 h12) (fun h7=>let h29:=f1 (L e24 h7) (L e56 h26);
let h8:=f2 (L e10 h3) (R e26 h29);
let h0:=f0 (R e2 h25) (R e0 h8);
let h21:=f0 (L e36 h12) (L e25 h8);
let h24:=f2 (L e52 h21) (R e55 h29);
let h4:=f0 (R e14 h12) (R e15 h24);
let h20:=f1 (L e18 h5) (R e50 h24);
B (L e16 h4) (L e51 h20) (L e6 h1)) (fun h7=>let h20:=f1 (L e18 h5) (L e23 h7);
let h28:=f0 (L e51 h20) (L e6 h1);
let h4:=f2 (R e16 h28) (R e14 h12);
let h24:=f0 (L e50 h20) (L e15 h4);
let h21:=f2 (R e52 h24) (L e36 h12);
let h8:=f1 (L e10 h3) (R e25 h21);
B (L e55 h24) (L e26 h8) (L e24 h7))))
  )
