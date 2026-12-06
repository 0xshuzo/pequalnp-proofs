theorem PEqualNP.Outside.L_lib_27244 : (∀ (E : List (Nat × Nat)),
  E = [(0, 2), (0, 4), (0, 7), (0, 19), (1, 14), (1, 16), (1, 21), (2, 10), (2, 11), (2, 12), (3, 6), (3, 14), (3, 17), (3, 20), (4, 13), (4, 16), (5, 14), (5, 17), (5, 21), (5, 22), (6, 9), (6, 16), (7, 12), (7, 13), (7, 18), (8, 11), (8, 16), (8, 20), (9, 10), (9, 11), (9, 20), (10, 16), (11, 19), (12, 16), (13, 21), (13, 22), (14, 15), (15, 16), (15, 20), (16, 17), (16, 18), (16, 19), (16, 22), (18, 21)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 16) (col 22) (col v)
  have e0 : c 0 ≠ c 2 := perm_ne he42 he0
  have e1 : c 0 ≠ c 4 := perm_ne he42 he1
  have e2 : c 0 ≠ c 7 := perm_ne he42 he2
  have e3 : c 0 ≠ c 19 := perm_ne he42 he3
  have e4 : c 1 ≠ c 14 := perm_ne he42 he4
  have e5 : c 1 ≠ c 16 := perm_ne he42 he5
  have e6 : c 1 ≠ c 21 := perm_ne he42 he6
  have e7 : c 2 ≠ c 10 := perm_ne he42 he7
  have e8 : c 2 ≠ c 11 := perm_ne he42 he8
  have e9 : c 2 ≠ c 12 := perm_ne he42 he9
  have e10 : c 3 ≠ c 6 := perm_ne he42 he10
  have e11 : c 3 ≠ c 14 := perm_ne he42 he11
  have e12 : c 3 ≠ c 17 := perm_ne he42 he12
  have e13 : c 3 ≠ c 20 := perm_ne he42 he13
  have e14 : c 4 ≠ c 13 := perm_ne he42 he14
  have e15 : c 4 ≠ c 16 := perm_ne he42 he15
  have e16 : c 5 ≠ c 14 := perm_ne he42 he16
  have e17 : c 5 ≠ c 17 := perm_ne he42 he17
  have e18 : c 5 ≠ c 21 := perm_ne he42 he18
  have e19 : c 5 ≠ c 22 := perm_ne he42 he19
  have e20 : c 6 ≠ c 9 := perm_ne he42 he20
  have e21 : c 6 ≠ c 16 := perm_ne he42 he21
  have e22 : c 7 ≠ c 12 := perm_ne he42 he22
  have e23 : c 7 ≠ c 13 := perm_ne he42 he23
  have e24 : c 7 ≠ c 18 := perm_ne he42 he24
  have e25 : c 8 ≠ c 11 := perm_ne he42 he25
  have e26 : c 8 ≠ c 16 := perm_ne he42 he26
  have e27 : c 8 ≠ c 20 := perm_ne he42 he27
  have e28 : c 9 ≠ c 10 := perm_ne he42 he28
  have e29 : c 9 ≠ c 11 := perm_ne he42 he29
  have e30 : c 9 ≠ c 20 := perm_ne he42 he30
  have e31 : c 10 ≠ c 16 := perm_ne he42 he31
  have e32 : c 11 ≠ c 19 := perm_ne he42 he32
  have e33 : c 12 ≠ c 16 := perm_ne he42 he33
  have e34 : c 13 ≠ c 21 := perm_ne he42 he34
  have e35 : c 13 ≠ c 22 := perm_ne he42 he35
  have e36 : c 14 ≠ c 15 := perm_ne he42 he36
  have e37 : c 15 ≠ c 16 := perm_ne he42 he37
  have e38 : c 15 ≠ c 20 := perm_ne he42 he38
  have e39 : c 16 ≠ c 17 := perm_ne he42 he39
  have e40 : c 16 ≠ c 18 := perm_ne he42 he40
  have e41 : c 16 ≠ c 19 := perm_ne he42 he41
  have e43 : c 18 ≠ c 21 := perm_ne he42 he43
  have h16 : c 16 = 0 := perm_a _ _
  have h22 : c 22 = 1 := perm_b he42
  exact (
s02 (R e19 h22) (fun h5=>s12 (L e16 h5) (fun h14=>let h1:=f2 (R e5 h16) (R e4 h14);
let h15:=f2 (R e37 h16) (L e36 h14);
let h21:=f1 (L e18 h5) (L e6 h1);
let h18:=f2 (L e40 h16) (R e43 h21);
s12 (R e26 h16) (fun h8=>let h20:=f0 (L e27 h8) (L e38 h15);
let h3:=f2 (R e13 h20) (R e11 h14);
let h6:=f1 (R e21 h16) (L e10 h3);
let h9:=f2 (R e30 h20) (L e20 h6);
let h10:=f1 (R e31 h16) (L e28 h9);
let h11:=f0 (L e25 h8) (L e29 h9);
let h17:=f1 (L e17 h5) (L e12 h3);
let h2:=f2 (R e8 h11) (R e7 h10);
let h12:=f1 (R e33 h16) (L e9 h2);
let h7:=f0 (R e22 h12) (R e24 h18);
let h13:=f2 (L e23 h7) (R e34 h21);
let h0:=f1 (R e2 h7) (R e0 h2);
B (R e15 h16) (L e1 h0) (R e14 h13)) (fun h8=>s01 (R e24 h18) (fun h7=>let h13:=f2 (L e23 h7) (R e34 h21);
let h4:=f1 (R e15 h16) (R e14 h13);
let h0:=f2 (R e2 h7) (R e1 h4);
let h19:=f1 (L e41 h16) (L e3 h0);
let h11:=f0 (R e32 h19) (L e25 h8);
let h2:=f1 (R e8 h11) (L e0 h0);
let h10:=f2 (R e31 h16) (L e7 h2);
let h12:=f2 (L e22 h7) (L e9 h2);
let h9:=f1 (R e29 h11) (R e28 h10);
let h20:=f0 (L e30 h9) (L e27 h8);
let h3:=f2 (R e13 h20) (R e11 h14);
B (R e21 h16) (R e20 h9) (L e10 h3)) (fun h7=>let h12:=f2 (R e33 h16) (L e22 h7);
s02 (R e2 h7) (fun h0=>let h2:=f1 (L e0 h0) (R e9 h12);
let h10:=f2 (R e31 h16) (L e7 h2);
let h11:=f0 (L e8 h2) (L e25 h8);
let h9:=f1 (R e29 h11) (R e28 h10);
let h20:=f0 (L e30 h9) (L e27 h8);
let h3:=f2 (R e13 h20) (R e11 h14);
B (R e21 h16) (R e20 h9) (L e10 h3)) (fun h0=>let h4:=f1 (R e15 h16) (L e1 h0);
let h19:=f1 (L e41 h16) (L e3 h0);
let h11:=f0 (R e32 h19) (L e25 h8);
let h2:=f1 (R e8 h11) (L e0 h0);
let h10:=f2 (R e31 h16) (L e7 h2);
let h9:=f1 (R e29 h11) (R e28 h10);
let h20:=f0 (L e30 h9) (L e27 h8);
let h3:=f2 (R e13 h20) (R e11 h14);
B (R e21 h16) (R e20 h9) (L e10 h3))))) (fun h14=>let h1:=f1 (R e5 h16) (R e4 h14);
let h15:=f1 (R e37 h16) (L e36 h14);
let h21:=f2 (L e18 h5) (L e6 h1);
let h13:=f0 (R e35 h22) (R e34 h21);
let h18:=f1 (L e40 h16) (R e43 h21);
let h7:=f2 (R e23 h13) (R e24 h18);
let h12:=f1 (R e33 h16) (L e22 h7);
s02 (R e9 h12) (fun h2=>let h0:=f1 (R e0 h2) (R e2 h7);
let h4:=f2 (R e14 h13) (L e1 h0);
let h19:=f2 (L e41 h16) (L e3 h0);
let h11:=f1 (L e8 h2) (R e32 h19);
let h8:=f2 (R e26 h16) (R e25 h11);
let h20:=f0 (L e38 h15) (L e27 h8);
let h3:=f1 (R e13 h20) (R e11 h14);
let h6:=f2 (R e21 h16) (L e10 h3);
B (R e30 h20) (R e29 h11) (L e20 h6)) (fun h2=>let h10:=f1 (R e31 h16) (L e7 h2);
s01 (R e11 h14) (fun h3=>let h20:=f2 (L e13 h3) (L e38 h15);
let h8:=f1 (R e26 h16) (R e27 h20);
let h9:=f0 (R e28 h10) (R e30 h20);
B (L e29 h9) (L e25 h8) (L e8 h2)) (fun h3=>let h6:=f2 (R e21 h16) (L e10 h3);
let h9:=f0 (R e28 h10) (L e20 h6);
let h11:=f1 (L e29 h9) (L e8 h2);
let h17:=f2 (L e17 h5) (L e12 h3);
let h19:=f2 (L e41 h16) (L e32 h11);
let h20:=f2 (L e30 h9) (L e13 h3);
B (R e26 h16) (R e25 h11) (R e27 h20))))) (fun h5=>let h17:=f1 (L e39 h16) (L e17 h5);
s12 (R e15 h16) (fun h4=>s12 (R e21 h16) (fun h6=>s02 (R e10 h6) (fun h3=>let h14:=f1 (L e11 h3) (L e16 h5);
let h15:=f2 (R e37 h16) (L e36 h14);
let h20:=f1 (L e13 h3) (L e38 h15);
let h1:=f2 (R e5 h16) (R e4 h14);
let h8:=f2 (R e26 h16) (R e27 h20);
s01 (L e25 h8) (fun h11=>let h9:=f2 (R e29 h11) (L e20 h6);
let h10:=f1 (R e31 h16) (L e28 h9);
let h2:=f2 (R e8 h11) (R e7 h10);
let h12:=f1 (R e33 h16) (L e9 h2);
let h0:=f0 (R e1 h4) (R e0 h2);
let h7:=f2 (L e2 h0) (R e22 h12);
let h13:=f0 (L e14 h4) (L e23 h7);
let h18:=f1 (L e40 h16) (L e24 h7);
B (L e34 h13) (L e43 h18) (L e6 h1)) (fun h11=>let h19:=f2 (L e41 h16) (L e32 h11);
let h0:=f0 (R e1 h4) (R e3 h19);
let h2:=f2 (L e0 h0) (R e8 h11);
let h10:=f1 (R e31 h16) (L e7 h2);
let h12:=f1 (R e33 h16) (L e9 h2);
let h7:=f2 (L e2 h0) (R e22 h12);
let h13:=f0 (L e14 h4) (L e23 h7);
let h18:=f1 (L e40 h16) (L e24 h7);
B (L e34 h13) (L e43 h18) (L e6 h1))) (fun h3=>s02 (L e20 h6) (fun h9=>let h20:=f1 (L e30 h9) (L e13 h3);
let h8:=f2 (R e26 h16) (R e27 h20);
let h11:=f1 (L e29 h9) (L e25 h8);
let h15:=f2 (R e37 h16) (R e38 h20);
let h19:=f2 (L e41 h16) (L e32 h11);
let h0:=f0 (R e1 h4) (R e3 h19);
let h2:=f2 (L e0 h0) (R e8 h11);
let h10:=f1 (L e28 h9) (L e7 h2);
let h12:=f1 (R e33 h16) (L e9 h2);
let h7:=f2 (L e2 h0) (R e22 h12);
let h13:=f0 (L e14 h4) (L e23 h7);
let h18:=f1 (L e40 h16) (L e24 h7);
B (L e34 h13) (L e43 h18) (L e18 h5)) (fun h9=>let h10:=f1 (R e31 h16) (L e28 h9);
s02 (R e1 h4) (fun h0=>let h2:=f2 (L e0 h0) (R e7 h10);
let h12:=f1 (R e33 h16) (L e9 h2);
let h7:=f2 (L e2 h0) (R e22 h12);
let h13:=f0 (L e14 h4) (L e23 h7);
let h18:=f1 (L e40 h16) (L e24 h7);
B (L e34 h13) (L e43 h18) (L e18 h5)) (fun h0=>let h2:=f0 (R e7 h10) (L e0 h0);
let h11:=f1 (L e8 h2) (L e29 h9);
B (L e41 h16) (L e32 h11) (L e3 h0))))) (fun h6=>let h3:=f0 (R e12 h17) (R e10 h6);
let h14:=f1 (L e11 h3) (L e16 h5);
let h15:=f2 (R e37 h16) (L e36 h14);
let h20:=f1 (L e13 h3) (L e38 h15);
let h1:=f2 (R e5 h16) (R e4 h14);
let h8:=f2 (R e26 h16) (R e27 h20);
let h9:=f0 (R e30 h20) (L e20 h6);
let h11:=f1 (L e29 h9) (L e25 h8);
let h19:=f2 (L e41 h16) (L e32 h11);
let h0:=f0 (R e1 h4) (R e3 h19);
let h2:=f2 (L e0 h0) (R e8 h11);
let h10:=f1 (L e28 h9) (L e7 h2);
let h12:=f1 (R e33 h16) (L e9 h2);
let h7:=f2 (L e2 h0) (R e22 h12);
let h13:=f0 (L e14 h4) (L e23 h7);
let h18:=f1 (L e40 h16) (L e24 h7);
B (L e34 h13) (L e43 h18) (L e6 h1))) (fun h4=>let h13:=f0 (R e35 h22) (L e14 h4);
let h21:=f1 (L e34 h13) (L e18 h5);
let h1:=f2 (R e5 h16) (R e6 h21);
let h18:=f2 (L e40 h16) (R e43 h21);
let h7:=f1 (R e23 h13) (R e24 h18);
let h12:=f2 (R e33 h16) (L e22 h7);
let h0:=f0 (R e2 h7) (R e1 h4);
let h2:=f1 (L e0 h0) (R e9 h12);
let h10:=f2 (R e31 h16) (L e7 h2);
s02 (R e12 h17) (fun h3=>let h14:=f1 (L e11 h3) (L e4 h1);
let h15:=f2 (R e37 h16) (L e36 h14);
let h20:=f1 (L e13 h3) (L e38 h15);
let h8:=f2 (R e26 h16) (R e27 h20);
let h9:=f0 (R e30 h20) (R e28 h10);
B (L e29 h9) (L e8 h2) (L e25 h8)) (fun h3=>let h6:=f1 (R e21 h16) (L e10 h3);
let h9:=f0 (L e20 h6) (R e28 h10);
let h11:=f2 (L e29 h9) (L e8 h2);
let h19:=f1 (L e3 h0) (L e32 h11);
let h20:=f1 (L e30 h9) (L e13 h3);
B (R e26 h16) (R e27 h20) (R e25 h11))))
  )
