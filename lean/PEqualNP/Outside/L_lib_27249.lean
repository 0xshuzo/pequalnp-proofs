theorem PEqualNP.Outside.L_lib_27249 : (∀ (E : List (Nat × Nat)),
  E = [(0, 5), (0, 8), (0, 16), (0, 20), (1, 3), (1, 4), (1, 5), (1, 8), (2, 13), (2, 15), (2, 18), (2, 19), (3, 15), (3, 16), (3, 18), (4, 12), (4, 14), (4, 18), (5, 11), (5, 14), (6, 7), (6, 11), (6, 14), (6, 15), (6, 22), (7, 12), (7, 13), (7, 18), (8, 15), (9, 13), (9, 15), (9, 17), (10, 12), (10, 14), (10, 16), (10, 22), (11, 12), (11, 16), (12, 17), (13, 21), (13, 22), (14, 20), (15, 20), (16, 17), (17, 20), (17, 22), (18, 21), (19, 21)] →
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
  have ⟨_, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 6) (col 15) (col v)
  have e0 : c 0 ≠ c 5 := perm_ne he23 he0
  have e1 : c 0 ≠ c 8 := perm_ne he23 he1
  have e2 : c 0 ≠ c 16 := perm_ne he23 he2
  have e3 : c 0 ≠ c 20 := perm_ne he23 he3
  have e4 : c 1 ≠ c 3 := perm_ne he23 he4
  have e5 : c 1 ≠ c 4 := perm_ne he23 he5
  have e6 : c 1 ≠ c 5 := perm_ne he23 he6
  have e7 : c 1 ≠ c 8 := perm_ne he23 he7
  have e8 : c 2 ≠ c 13 := perm_ne he23 he8
  have e9 : c 2 ≠ c 15 := perm_ne he23 he9
  have e10 : c 2 ≠ c 18 := perm_ne he23 he10
  have e12 : c 3 ≠ c 15 := perm_ne he23 he12
  have e13 : c 3 ≠ c 16 := perm_ne he23 he13
  have e14 : c 3 ≠ c 18 := perm_ne he23 he14
  have e15 : c 4 ≠ c 12 := perm_ne he23 he15
  have e16 : c 4 ≠ c 14 := perm_ne he23 he16
  have e17 : c 4 ≠ c 18 := perm_ne he23 he17
  have e18 : c 5 ≠ c 11 := perm_ne he23 he18
  have e19 : c 5 ≠ c 14 := perm_ne he23 he19
  have e20 : c 6 ≠ c 7 := perm_ne he23 he20
  have e21 : c 6 ≠ c 11 := perm_ne he23 he21
  have e22 : c 6 ≠ c 14 := perm_ne he23 he22
  have e24 : c 6 ≠ c 22 := perm_ne he23 he24
  have e25 : c 7 ≠ c 12 := perm_ne he23 he25
  have e26 : c 7 ≠ c 13 := perm_ne he23 he26
  have e27 : c 7 ≠ c 18 := perm_ne he23 he27
  have e28 : c 8 ≠ c 15 := perm_ne he23 he28
  have e29 : c 9 ≠ c 13 := perm_ne he23 he29
  have e30 : c 9 ≠ c 15 := perm_ne he23 he30
  have e31 : c 9 ≠ c 17 := perm_ne he23 he31
  have e32 : c 10 ≠ c 12 := perm_ne he23 he32
  have e33 : c 10 ≠ c 14 := perm_ne he23 he33
  have e34 : c 10 ≠ c 16 := perm_ne he23 he34
  have e35 : c 10 ≠ c 22 := perm_ne he23 he35
  have e36 : c 11 ≠ c 12 := perm_ne he23 he36
  have e37 : c 11 ≠ c 16 := perm_ne he23 he37
  have e38 : c 12 ≠ c 17 := perm_ne he23 he38
  have e39 : c 13 ≠ c 21 := perm_ne he23 he39
  have e40 : c 13 ≠ c 22 := perm_ne he23 he40
  have e41 : c 14 ≠ c 20 := perm_ne he23 he41
  have e42 : c 15 ≠ c 20 := perm_ne he23 he42
  have e43 : c 16 ≠ c 17 := perm_ne he23 he43
  have e44 : c 17 ≠ c 20 := perm_ne he23 he44
  have e45 : c 17 ≠ c 22 := perm_ne he23 he45
  have e46 : c 18 ≠ c 21 := perm_ne he23 he46
  have h6 : c 6 = 0 := perm_a _ _
  have h15 : c 15 = 1 := perm_b he23
  exact (
s12 (L e22 h6) (fun h14=>s02 (R e19 h14) (fun h5=>s12 (R e6 h5) (fun h1=>s12 (R e0 h5) (fun h0=>s02 (L e2 h0) (fun h16=>let h3:=f2 (R e13 h16) (L e4 h1);
let h10:=f2 (R e34 h16) (R e33 h14);
let h22:=f1 (L e24 h6) (L e35 h10);
let h17:=f2 (L e43 h16) (R e45 h22);
let h20:=f0 (L e3 h0) (L e44 h17);
let h9:=f0 (R e30 h15) (R e31 h17);
let h13:=f2 (L e29 h9) (R e40 h22);
let h2:=f0 (R e9 h15) (R e8 h13);
let h7:=f1 (L e20 h6) (R e26 h13);
let h12:=f0 (L e25 h7) (L e32 h10);
B (L e10 h2) (L e27 h7) (L e14 h3)) (fun h16=>let h3:=f0 (L e4 h1) (R e13 h16);
let h10:=f0 (R e33 h14) (R e34 h16);
let h11:=f1 (L e18 h5) (R e37 h16);
let h12:=f2 (L e32 h10) (L e36 h11);
let h4:=f0 (L e5 h1) (R e15 h12);
let h7:=f1 (L e20 h6) (R e25 h12);
let h18:=f2 (L e14 h3) (L e27 h7);
let h2:=f0 (R e9 h15) (R e10 h18);
let h13:=f2 (L e8 h2) (L e26 h7);
let h22:=f1 (L e24 h6) (L e40 h13);
let h9:=f0 (R e30 h15) (R e29 h13);
B (L e31 h9) (R e45 h22) (L e38 h12))) (fun h0=>let h8:=f0 (L e7 h1) (L e1 h0);
let h20:=f0 (L e41 h14) (L e3 h0);
s01 (L e2 h0) (fun h16=>let h3:=f2 (R e13 h16) (L e4 h1);
let h10:=f2 (R e34 h16) (R e33 h14);
let h22:=f1 (L e24 h6) (L e35 h10);
let h17:=f2 (L e43 h16) (R e45 h22);
let h9:=f0 (R e30 h15) (R e31 h17);
let h13:=f2 (L e29 h9) (R e40 h22);
let h2:=f0 (R e9 h15) (R e8 h13);
let h7:=f1 (L e20 h6) (R e26 h13);
let h12:=f0 (L e25 h7) (L e32 h10);
B (L e10 h2) (L e27 h7) (L e14 h3)) (fun h16=>let h11:=f2 (L e18 h5) (R e37 h16);
let h17:=f2 (R e44 h20) (L e43 h16);
let h22:=f1 (L e24 h6) (L e45 h17);
let h9:=f0 (R e30 h15) (R e31 h17);
let h13:=f2 (L e29 h9) (R e40 h22);
let h2:=f0 (R e9 h15) (R e8 h13);
let h7:=f1 (L e20 h6) (R e26 h13);
let h12:=f0 (L e25 h7) (L e36 h11);
let h18:=f2 (L e10 h2) (L e27 h7);
let h3:=f0 (L e4 h1) (R e14 h18);
B (R e15 h12) (L e5 h1) (R e17 h18)))) (fun h1=>let h3:=f0 (R e12 h15) (L e4 h1);
let h4:=f0 (R e16 h14) (L e5 h1);
let h8:=f0 (R e28 h15) (L e7 h1);
s12 (L e15 h4) (fun h12=>let h7:=f2 (L e20 h6) (R e25 h12);
let h11:=f2 (L e18 h5) (R e36 h12);
let h16:=f1 (L e13 h3) (L e37 h11);
let h18:=f1 (L e14 h3) (L e27 h7);
let h0:=f2 (R e0 h5) (R e2 h16);
let h20:=f0 (L e41 h14) (L e3 h0);
let h17:=f2 (R e44 h20) (L e38 h12);
let h22:=f1 (L e24 h6) (L e45 h17);
let h9:=f0 (R e30 h15) (R e31 h17);
B (L e29 h9) (R e40 h22) (L e26 h7)) (fun h12=>let h7:=f1 (L e20 h6) (R e25 h12);
let h10:=f0 (R e33 h14) (R e32 h12);
let h11:=f1 (L e18 h5) (R e36 h12);
let h16:=f2 (L e13 h3) (L e37 h11);
let h18:=f2 (L e14 h3) (L e27 h7);
let h0:=f1 (R e0 h5) (R e2 h16);
let h2:=f0 (R e9 h15) (R e10 h18);
let h13:=f2 (L e8 h2) (L e26 h7);
let h22:=f1 (L e24 h6) (L e40 h13);
let h9:=f0 (R e30 h15) (R e29 h13);
B (L e31 h9) (R e45 h22) (L e38 h12)))) (fun h5=>let h11:=f1 (L e21 h6) (L e18 h5);
s02 (L e36 h11) (fun h12=>let h4:=f2 (R e15 h12) (R e16 h14);
let h10:=f2 (R e32 h12) (R e33 h14);
let h16:=f0 (L e37 h11) (L e34 h10);
let h22:=f1 (L e24 h6) (L e35 h10);
let h0:=f1 (R e2 h16) (R e0 h5);
let h3:=f2 (R e13 h16) (R e12 h15);
let h17:=f2 (L e38 h12) (R e45 h22);
let h20:=f0 (L e3 h0) (L e44 h17);
let h9:=f0 (R e30 h15) (R e31 h17);
let h13:=f2 (L e29 h9) (R e40 h22);
let h2:=f0 (R e9 h15) (R e8 h13);
let h7:=f1 (L e20 h6) (R e26 h13);
B (L e10 h2) (L e27 h7) (L e14 h3)) (fun h12=>let h4:=f0 (R e16 h14) (R e15 h12);
let h7:=f1 (L e20 h6) (R e25 h12);
let h10:=f0 (R e33 h14) (R e32 h12);
let h16:=f2 (L e34 h10) (L e37 h11);
let h18:=f2 (L e17 h4) (L e27 h7);
let h1:=f1 (R e5 h4) (R e6 h5);
let h2:=f0 (R e9 h15) (R e10 h18);
let h3:=f0 (L e4 h1) (R e13 h16);
let h13:=f2 (L e8 h2) (L e26 h7);
let h22:=f1 (L e24 h6) (L e40 h13);
let h9:=f0 (R e30 h15) (R e29 h13);
B (L e31 h9) (R e45 h22) (L e38 h12)))) (fun h14=>let h20:=f0 (L e42 h15) (L e41 h14);
s12 (R e44 h20) (fun h17=>let h22:=f2 (L e24 h6) (L e45 h17);
s02 (R e38 h17) (fun h12=>let h4:=f1 (R e15 h12) (R e16 h14);
let h10:=f1 (R e32 h12) (R e33 h14);
s01 (R e40 h22) (fun h13=>let h2:=f2 (R e8 h13) (R e9 h15);
let h9:=f2 (R e29 h13) (R e30 h15);
let h18:=f0 (L e17 h4) (L e10 h2);
let h3:=f2 (R e14 h18) (R e12 h15);
let h16:=f0 (L e34 h10) (L e13 h3);
let h1:=f0 (R e5 h4) (R e4 h3);
let h5:=f1 (L e6 h1) (R e19 h14);
let h8:=f2 (L e7 h1) (R e28 h15);
let h11:=f2 (L e21 h6) (L e18 h5);
B (R e2 h16) (R e0 h5) (R e1 h8)) (fun h13=>let h7:=f2 (L e20 h6) (R e26 h13);
let h18:=f0 (L e17 h4) (L e27 h7);
let h21:=f2 (L e46 h18) (L e39 h13);
let h2:=f2 (R e10 h18) (R e8 h13);
let h3:=f2 (R e14 h18) (R e12 h15);
let h16:=f0 (L e34 h10) (L e13 h3);
let h1:=f0 (R e5 h4) (R e4 h3);
let h5:=f1 (L e6 h1) (R e19 h14);
let h8:=f2 (L e7 h1) (R e28 h15);
let h11:=f2 (L e21 h6) (L e18 h5);
B (R e2 h16) (R e0 h5) (R e1 h8))) (fun h12=>let h7:=f1 (L e20 h6) (R e25 h12);
let h11:=f1 (L e21 h6) (R e36 h12);
let h13:=f0 (L e26 h7) (R e40 h22);
let h2:=f2 (R e8 h13) (R e9 h15);
let h5:=f0 (R e18 h11) (R e19 h14);
let h9:=f2 (R e29 h13) (R e30 h15);
let h18:=f0 (L e27 h7) (L e10 h2);
let h3:=f2 (R e14 h18) (R e12 h15);
let h4:=f1 (R e17 h18) (R e15 h12);
let h16:=f0 (L e37 h11) (L e13 h3);
B (R e6 h5) (R e5 h4) (R e4 h3))) (fun h17=>let h9:=f0 (R e30 h15) (R e31 h17);
let h22:=f1 (L e24 h6) (L e45 h17);
let h10:=f0 (R e35 h22) (R e33 h14);
let h12:=f1 (L e32 h10) (R e38 h17);
let h13:=f2 (L e29 h9) (R e40 h22);
let h16:=f1 (L e34 h10) (R e43 h17);
let h0:=f2 (R e3 h20) (R e2 h16);
let h2:=f0 (R e9 h15) (R e8 h13);
let h4:=f0 (R e15 h12) (R e16 h14);
B (L e20 h6) (R e25 h12) (R e26 h13)))
  )
