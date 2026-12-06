theorem PEqualNP.Outside.L_lib_27226 : (∀ (E : List (Nat × Nat)),
  E = [(0, 5), (0, 7), (0, 9), (0, 10), (1, 14), (1, 15), (1, 16), (2, 3), (2, 5), (2, 9), (2, 18), (3, 16), (3, 21), (4, 5), (4, 6), (4, 7), (4, 8), (4, 20), (5, 12), (6, 10), (6, 12), (6, 14), (7, 11), (7, 13), (8, 13), (8, 16), (9, 20), (9, 21), (10, 13), (10, 20), (11, 15), (11, 20), (11, 21), (12, 17), (12, 18), (13, 14), (13, 15), (14, 17), (15, 19), (16, 17), (16, 18), (16, 19), (19, 21)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 16) (col 19) (col v)
  have e0 : c 0 ≠ c 5 := perm_ne he41 he0
  have e1 : c 0 ≠ c 7 := perm_ne he41 he1
  have e2 : c 0 ≠ c 9 := perm_ne he41 he2
  have e3 : c 0 ≠ c 10 := perm_ne he41 he3
  have e4 : c 1 ≠ c 14 := perm_ne he41 he4
  have e5 : c 1 ≠ c 15 := perm_ne he41 he5
  have e6 : c 1 ≠ c 16 := perm_ne he41 he6
  have e7 : c 2 ≠ c 3 := perm_ne he41 he7
  have e8 : c 2 ≠ c 5 := perm_ne he41 he8
  have e9 : c 2 ≠ c 9 := perm_ne he41 he9
  have e10 : c 2 ≠ c 18 := perm_ne he41 he10
  have e11 : c 3 ≠ c 16 := perm_ne he41 he11
  have e12 : c 3 ≠ c 21 := perm_ne he41 he12
  have e13 : c 4 ≠ c 5 := perm_ne he41 he13
  have e14 : c 4 ≠ c 6 := perm_ne he41 he14
  have e15 : c 4 ≠ c 7 := perm_ne he41 he15
  have e16 : c 4 ≠ c 8 := perm_ne he41 he16
  have e17 : c 4 ≠ c 20 := perm_ne he41 he17
  have e18 : c 5 ≠ c 12 := perm_ne he41 he18
  have e19 : c 6 ≠ c 10 := perm_ne he41 he19
  have e20 : c 6 ≠ c 12 := perm_ne he41 he20
  have e21 : c 6 ≠ c 14 := perm_ne he41 he21
  have e22 : c 7 ≠ c 11 := perm_ne he41 he22
  have e23 : c 7 ≠ c 13 := perm_ne he41 he23
  have e24 : c 8 ≠ c 13 := perm_ne he41 he24
  have e25 : c 8 ≠ c 16 := perm_ne he41 he25
  have e26 : c 9 ≠ c 20 := perm_ne he41 he26
  have e27 : c 9 ≠ c 21 := perm_ne he41 he27
  have e28 : c 10 ≠ c 13 := perm_ne he41 he28
  have e29 : c 10 ≠ c 20 := perm_ne he41 he29
  have e30 : c 11 ≠ c 15 := perm_ne he41 he30
  have e31 : c 11 ≠ c 20 := perm_ne he41 he31
  have e32 : c 11 ≠ c 21 := perm_ne he41 he32
  have e33 : c 12 ≠ c 17 := perm_ne he41 he33
  have e34 : c 12 ≠ c 18 := perm_ne he41 he34
  have e35 : c 13 ≠ c 14 := perm_ne he41 he35
  have e36 : c 13 ≠ c 15 := perm_ne he41 he36
  have e37 : c 14 ≠ c 17 := perm_ne he41 he37
  have e38 : c 15 ≠ c 19 := perm_ne he41 he38
  have e39 : c 16 ≠ c 17 := perm_ne he41 he39
  have e40 : c 16 ≠ c 18 := perm_ne he41 he40
  have e42 : c 19 ≠ c 21 := perm_ne he41 he42
  have h16 : c 16 = 0 := perm_a _ _
  have h19 : c 19 = 1 := perm_b he41
  exact (
s02 (R e38 h19) (fun h15=>s12 (R e36 h15) (fun h13=>let h8:=f2 (R e25 h16) (R e24 h13);
s01 (R e16 h8) (fun h4=>let h7:=f2 (L e15 h4) (R e23 h13);
let h11:=f1 (R e30 h15) (L e22 h7);
let h20:=f2 (L e17 h4) (L e31 h11);
let h10:=f0 (R e28 h13) (R e29 h20);
let h0:=f1 (R e3 h10) (R e1 h7);
let h5:=f2 (L e13 h4) (L e0 h0);
let h9:=f0 (L e2 h0) (R e26 h20);
let h21:=f2 (L e27 h9) (L e32 h11);
let h2:=f1 (R e9 h9) (R e8 h5);
B (R e11 h16) (L e7 h2) (R e12 h21)) (fun h4=>s02 (L e14 h4) (fun h6=>let h10:=f2 (L e19 h6) (R e28 h13);
let h14:=f2 (L e21 h6) (L e35 h13);
let h17:=f1 (L e39 h16) (L e37 h14);
let h20:=f0 (L e17 h4) (L e29 h10);
let h1:=f1 (R e5 h15) (R e4 h14);
let h12:=f2 (L e20 h6) (R e33 h17);
let h18:=f1 (L e40 h16) (L e34 h12);
let h5:=f0 (L e13 h4) (R e18 h12);
let h0:=f1 (R e0 h5) (R e3 h10);
let h2:=f2 (R e8 h5) (R e10 h18);
let h3:=f1 (R e11 h16) (L e7 h2);
B (R e26 h20) (L e2 h0) (L e9 h2)) (fun h6=>let h10:=f0 (R e28 h13) (L e19 h6);
let h14:=f0 (L e35 h13) (L e21 h6);
let h20:=f2 (L e29 h10) (L e17 h4);
let h11:=f1 (R e30 h15) (R e31 h20);
s12 (R e3 h10) (fun h0=>let h9:=f0 (L e2 h0) (R e26 h20);
let h21:=f2 (L e27 h9) (L e32 h11);
let h3:=f1 (R e11 h16) (R e12 h21);
let h2:=f2 (R e9 h9) (R e7 h3);
let h5:=f0 (L e0 h0) (L e8 h2);
let h12:=f1 (L e18 h5) (L e20 h6);
let h17:=f2 (L e37 h14) (L e33 h12);
B (L e40 h16) (L e34 h12) (L e10 h2)) (fun h0=>let h5:=f0 (L e13 h4) (L e0 h0);
let h7:=f0 (L e15 h4) (L e1 h0);
let h12:=f1 (L e18 h5) (L e20 h6);
let h17:=f2 (L e37 h14) (L e33 h12);
let h18:=f2 (L e40 h16) (L e34 h12);
let h2:=f1 (R e8 h5) (R e10 h18);
let h3:=f2 (R e11 h16) (L e7 h2);
let h9:=f0 (L e9 h2) (L e2 h0);
B (L e27 h9) (L e32 h11) (L e12 h3))))) (fun h13=>let h8:=f1 (R e25 h16) (R e24 h13);
s12 (R e30 h15) (fun h11=>let h7:=f0 (R e22 h11) (R e23 h13);
let h4:=f2 (R e15 h7) (R e16 h8);
let h20:=f0 (L e31 h11) (L e17 h4);
let h10:=f1 (R e29 h20) (R e28 h13);
let h0:=f2 (R e1 h7) (R e3 h10);
let h6:=f0 (R e19 h10) (L e14 h4);
let h9:=f1 (R e26 h20) (L e2 h0);
let h14:=f1 (L e21 h6) (L e35 h13);
let h17:=f2 (L e39 h16) (L e37 h14);
let h1:=f2 (R e5 h15) (R e4 h14);
let h12:=f1 (L e20 h6) (R e33 h17);
let h18:=f2 (L e40 h16) (L e34 h12);
let h2:=f0 (R e9 h9) (R e10 h18);
B (L e8 h2) (R e18 h12) (L e0 h0)) (fun h11=>let h21:=f0 (L e42 h19) (L e32 h11);
s01 (R e28 h13) (fun h10=>let h20:=f1 (L e29 h10) (L e31 h11);
let h9:=f2 (R e27 h21) (R e26 h20);
let h0:=f1 (R e3 h10) (R e2 h9);
let h7:=f0 (L e1 h0) (R e22 h11);
let h4:=f2 (R e15 h7) (R e16 h8);
let h5:=f0 (L e0 h0) (L e13 h4);
let h6:=f1 (R e19 h10) (L e14 h4);
let h12:=f2 (L e18 h5) (L e20 h6);
let h14:=f0 (L e21 h6) (L e35 h13);
let h17:=f1 (L e37 h14) (L e33 h12);
let h18:=f1 (L e40 h16) (L e34 h12);
B (R e8 h5) (R e10 h18) (R e9 h9)) (fun h10=>let h20:=f0 (L e29 h10) (L e31 h11);
let h4:=f2 (R e17 h20) (R e16 h8);
let h6:=f0 (R e19 h10) (L e14 h4);
let h14:=f1 (L e21 h6) (L e35 h13);
let h17:=f2 (L e39 h16) (L e37 h14);
let h1:=f2 (R e5 h15) (R e4 h14);
let h12:=f1 (L e20 h6) (R e33 h17);
let h18:=f2 (L e40 h16) (L e34 h12);
let h5:=f0 (R e18 h12) (L e13 h4);
let h0:=f2 (R e0 h5) (R e3 h10);
let h2:=f1 (R e8 h5) (R e10 h18);
let h3:=f2 (R e11 h16) (L e7 h2);
B (R e26 h20) (L e9 h2) (L e2 h0))))) (fun h15=>let h1:=f1 (R e6 h16) (R e5 h15);
s01 (R e36 h15) (fun h13=>let h14:=f2 (L e35 h13) (L e4 h1);
let h17:=f1 (L e39 h16) (L e37 h14);
s01 (R e21 h14) (fun h6=>let h12:=f2 (L e20 h6) (R e33 h17);
let h18:=f1 (L e40 h16) (L e34 h12);
s12 (R e14 h6) (fun h4=>let h5:=f0 (L e13 h4) (R e18 h12);
let h7:=f2 (R e23 h13) (L e15 h4);
let h8:=f2 (R e24 h13) (L e16 h4);
let h0:=f1 (R e0 h5) (R e1 h7);
let h2:=f2 (R e8 h5) (R e10 h18);
let h3:=f1 (R e11 h16) (L e7 h2);
let h9:=f0 (L e2 h0) (L e9 h2);
let h10:=f2 (L e19 h6) (L e3 h0);
B (L e26 h9) (L e17 h4) (L e29 h10)) (fun h4=>let h7:=f1 (R e23 h13) (L e15 h4);
let h8:=f1 (R e24 h13) (L e16 h4);
let h11:=f0 (L e22 h7) (R e30 h15);
let h20:=f1 (L e31 h11) (L e17 h4);
let h21:=f2 (L e32 h11) (L e42 h19);
let h3:=f1 (R e11 h16) (R e12 h21);
let h9:=f0 (R e26 h20) (R e27 h21);
let h10:=f2 (L e19 h6) (R e29 h20);
B (R e2 h9) (R e1 h7) (R e3 h10))) (fun h6=>let h10:=f2 (R e28 h13) (L e19 h6);
s02 (R e14 h6) (fun h4=>let h20:=f1 (L e17 h4) (L e29 h10);
let h11:=f0 (R e31 h20) (R e30 h15);
let h21:=f2 (L e32 h11) (L e42 h19);
let h3:=f1 (R e11 h16) (R e12 h21);
let h9:=f0 (R e26 h20) (R e27 h21);
let h0:=f1 (R e2 h9) (R e3 h10);
let h2:=f2 (R e9 h9) (R e7 h3);
B (L e13 h4) (L e0 h0) (L e8 h2)) (fun h4=>let h7:=f1 (R e23 h13) (L e15 h4);
let h8:=f1 (R e24 h13) (L e16 h4);
let h11:=f0 (L e22 h7) (R e30 h15);
let h20:=f1 (L e31 h11) (L e17 h4);
let h21:=f2 (L e32 h11) (L e42 h19);
let h0:=f0 (R e1 h7) (R e3 h10);
let h3:=f1 (R e11 h16) (R e12 h21);
let h5:=f1 (L e0 h0) (L e13 h4);
B (L e2 h0) (R e26 h20) (R e27 h21)))) (fun h13=>let h8:=f2 (R e25 h16) (R e24 h13);
s01 (R e30 h15) (fun h11=>let h7:=f2 (R e22 h11) (R e23 h13);
let h21:=f2 (L e32 h11) (L e42 h19);
let h3:=f1 (R e11 h16) (R e12 h21);
s01 (R e1 h7) (fun h0=>let h9:=f1 (L e2 h0) (R e27 h21);
let h10:=f2 (L e3 h0) (R e28 h13);
B (L e31 h11) (L e26 h9) (L e29 h10)) (fun h0=>let h9:=f0 (L e2 h0) (R e27 h21);
let h2:=f2 (R e9 h9) (R e7 h3);
let h5:=f0 (L e0 h0) (L e8 h2);
let h18:=f1 (L e40 h16) (L e10 h2);
let h4:=f1 (R e13 h5) (R e15 h7);
let h12:=f2 (L e18 h5) (R e34 h18);
let h17:=f1 (L e39 h16) (L e33 h12);
let h20:=f2 (L e26 h9) (L e17 h4);
let h6:=f0 (L e14 h4) (R e20 h12);
B (L e19 h6) (L e3 h0) (R e29 h20))) (fun h11=>s02 (R e28 h13) (fun h10=>let h20:=f2 (L e29 h10) (L e31 h11);
s12 (R e3 h10) (fun h0=>let h9:=f0 (L e2 h0) (R e26 h20);
let h21:=f2 (L e27 h9) (L e32 h11);
let h3:=f1 (R e11 h16) (R e12 h21);
let h2:=f2 (R e9 h9) (R e7 h3);
let h5:=f0 (L e0 h0) (L e8 h2);
let h18:=f1 (L e40 h16) (L e10 h2);
let h4:=f1 (R e13 h5) (R e16 h8);
let h6:=f2 (R e19 h10) (L e14 h4);
B (L e18 h5) (R e34 h18) (L e20 h6)) (fun h0=>let h7:=f0 (R e22 h11) (L e1 h0);
let h4:=f1 (R e15 h7) (R e16 h8);
let h5:=f0 (L e13 h4) (L e0 h0);
let h6:=f2 (R e19 h10) (L e14 h4);
let h12:=f1 (L e18 h5) (L e20 h6);
let h14:=f0 (L e4 h1) (L e21 h6);
let h17:=f2 (L e37 h14) (L e33 h12);
let h18:=f2 (L e40 h16) (L e34 h12);
let h2:=f1 (R e8 h5) (R e10 h18);
let h3:=f2 (R e11 h16) (L e7 h2);
let h9:=f0 (L e9 h2) (L e2 h0);
B (L e27 h9) (L e32 h11) (L e12 h3))) (fun h10=>let h20:=f0 (L e31 h11) (L e29 h10);
let h4:=f1 (R e17 h20) (R e16 h8);
let h6:=f0 (L e14 h4) (R e19 h10);
let h14:=f2 (L e21 h6) (L e4 h1);
let h17:=f1 (L e39 h16) (L e37 h14);
let h12:=f2 (L e20 h6) (R e33 h17);
let h18:=f1 (L e40 h16) (L e34 h12);
let h5:=f0 (L e13 h4) (R e18 h12);
let h0:=f1 (R e0 h5) (R e3 h10);
let h2:=f2 (R e8 h5) (R e10 h18);
let h3:=f1 (R e11 h16) (L e7 h2);
B (R e26 h20) (L e2 h0) (L e9 h2)))))
  )
