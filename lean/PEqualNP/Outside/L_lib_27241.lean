theorem PEqualNP.Outside.L_lib_27241 : (∀ (E : List (Nat × Nat)),
  E = [(0, 2), (0, 10), (0, 13), (1, 3), (1, 7), (1, 8), (1, 11), (1, 12), (1, 15), (1, 19), (2, 14), (2, 22), (3, 9), (3, 21), (4, 9), (4, 18), (4, 19), (4, 21), (5, 8), (5, 16), (5, 19), (5, 21), (6, 14), (6, 15), (6, 17), (6, 22), (7, 12), (7, 17), (7, 20), (8, 9), (9, 16), (10, 15), (10, 20), (10, 22), (11, 16), (11, 21), (12, 15), (12, 20), (13, 14), (13, 17), (13, 20), (16, 18), (17, 18)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 1) (col 12) (col v)
  have e0 : c 0 ≠ c 2 := perm_ne he7 he0
  have e1 : c 0 ≠ c 10 := perm_ne he7 he1
  have e2 : c 0 ≠ c 13 := perm_ne he7 he2
  have e3 : c 1 ≠ c 3 := perm_ne he7 he3
  have e4 : c 1 ≠ c 7 := perm_ne he7 he4
  have e5 : c 1 ≠ c 8 := perm_ne he7 he5
  have e6 : c 1 ≠ c 11 := perm_ne he7 he6
  have e8 : c 1 ≠ c 15 := perm_ne he7 he8
  have e9 : c 1 ≠ c 19 := perm_ne he7 he9
  have e10 : c 2 ≠ c 14 := perm_ne he7 he10
  have e11 : c 2 ≠ c 22 := perm_ne he7 he11
  have e12 : c 3 ≠ c 9 := perm_ne he7 he12
  have e13 : c 3 ≠ c 21 := perm_ne he7 he13
  have e14 : c 4 ≠ c 9 := perm_ne he7 he14
  have e15 : c 4 ≠ c 18 := perm_ne he7 he15
  have e16 : c 4 ≠ c 19 := perm_ne he7 he16
  have e17 : c 4 ≠ c 21 := perm_ne he7 he17
  have e18 : c 5 ≠ c 8 := perm_ne he7 he18
  have e19 : c 5 ≠ c 16 := perm_ne he7 he19
  have e20 : c 5 ≠ c 19 := perm_ne he7 he20
  have e21 : c 5 ≠ c 21 := perm_ne he7 he21
  have e22 : c 6 ≠ c 14 := perm_ne he7 he22
  have e23 : c 6 ≠ c 15 := perm_ne he7 he23
  have e24 : c 6 ≠ c 17 := perm_ne he7 he24
  have e25 : c 6 ≠ c 22 := perm_ne he7 he25
  have e26 : c 7 ≠ c 12 := perm_ne he7 he26
  have e27 : c 7 ≠ c 17 := perm_ne he7 he27
  have e28 : c 7 ≠ c 20 := perm_ne he7 he28
  have e29 : c 8 ≠ c 9 := perm_ne he7 he29
  have e30 : c 9 ≠ c 16 := perm_ne he7 he30
  have e31 : c 10 ≠ c 15 := perm_ne he7 he31
  have e32 : c 10 ≠ c 20 := perm_ne he7 he32
  have e33 : c 10 ≠ c 22 := perm_ne he7 he33
  have e34 : c 11 ≠ c 16 := perm_ne he7 he34
  have e35 : c 11 ≠ c 21 := perm_ne he7 he35
  have e36 : c 12 ≠ c 15 := perm_ne he7 he36
  have e37 : c 12 ≠ c 20 := perm_ne he7 he37
  have e38 : c 13 ≠ c 14 := perm_ne he7 he38
  have e39 : c 13 ≠ c 17 := perm_ne he7 he39
  have e40 : c 13 ≠ c 20 := perm_ne he7 he40
  have e41 : c 16 ≠ c 18 := perm_ne he7 he41
  have e42 : c 17 ≠ c 18 := perm_ne he7 he42
  have h1 : c 1 = 0 := perm_a _ _
  have h12 : c 12 = 1 := perm_b he7
  exact (
let h7:=f2 (L e4 h1) (R e26 h12);
let h15:=f2 (L e8 h1) (L e36 h12);
let h20:=f0 (L e37 h12) (L e28 h7);
let h10:=f1 (R e32 h20) (R e31 h15);
s01 (R e23 h15) (fun h6=>let h17:=f1 (L e24 h6) (L e27 h7);
let h22:=f2 (L e25 h6) (L e33 h10);
let h13:=f2 (R e40 h20) (R e39 h17);
let h14:=f1 (L e22 h6) (L e38 h13);
let h0:=f0 (R e1 h10) (R e2 h13);
B (L e0 h0) (R e10 h14) (R e11 h22)) (fun h6=>let h17:=f0 (L e24 h6) (L e27 h7);
s12 (R e39 h17) (fun h13=>s02 (R e1 h10) (fun h0=>s12 (L e0 h0) (fun h2=>s12 (L e3 h1) (fun h3=>s02 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h16:=f1 (L e30 h9) (R e41 h18);
let h5:=f0 (R e19 h16) (R e20 h19);
let h11:=f2 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e13 h3) (L e35 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h21:=f0 (L e13 h3) (L e17 h4);
let h5:=f2 (R e21 h21) (R e20 h19);
let h8:=f1 (L e5 h1) (L e18 h5);
B (L e30 h9) (R e41 h18) (L e19 h5))) (fun h9=>let h8:=f1 (L e5 h1) (R e29 h9);
s01 (R e14 h9) (fun h4=>let h21:=f2 (L e17 h4) (L e13 h3);
let h5:=f0 (R e18 h8) (R e21 h21);
let h11:=f1 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e34 h11) (L e30 h9)) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h5:=f0 (R e18 h8) (R e20 h19);
let h16:=f1 (L e19 h5) (L e30 h9);
let h21:=f2 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e34 h16) (R e35 h21)))) (fun h3=>s01 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h21:=f0 (L e17 h4) (L e13 h3);
let h5:=f1 (R e21 h21) (R e20 h19);
let h8:=f2 (L e5 h1) (L e18 h5);
B (L e30 h9) (L e19 h5) (R e41 h18)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h16:=f2 (L e30 h9) (R e41 h18);
let h5:=f0 (R e20 h19) (R e19 h16);
let h11:=f1 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e35 h11) (L e13 h3))) (fun h9=>let h8:=f2 (L e5 h1) (R e29 h9);
s02 (R e14 h9) (fun h4=>let h21:=f1 (L e17 h4) (L e13 h3);
let h5:=f0 (R e21 h21) (R e18 h8);
let h11:=f2 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e30 h9) (L e34 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h5:=f0 (R e20 h19) (R e18 h8);
let h16:=f2 (L e19 h5) (L e30 h9);
let h21:=f1 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e35 h21) (R e34 h16))))) (fun h2=>let h14:=f0 (L e22 h6) (L e10 h2);
let h22:=f0 (L e25 h6) (L e11 h2);
s12 (L e3 h1) (fun h3=>s02 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h16:=f1 (L e30 h9) (R e41 h18);
let h5:=f0 (R e19 h16) (R e20 h19);
let h11:=f2 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e13 h3) (L e35 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h21:=f0 (L e13 h3) (L e17 h4);
let h5:=f2 (R e21 h21) (R e20 h19);
let h8:=f1 (L e5 h1) (L e18 h5);
B (L e30 h9) (R e41 h18) (L e19 h5))) (fun h9=>let h8:=f1 (L e5 h1) (R e29 h9);
s01 (R e14 h9) (fun h4=>let h21:=f2 (L e17 h4) (L e13 h3);
let h5:=f0 (R e18 h8) (R e21 h21);
let h11:=f1 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e34 h11) (L e30 h9)) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h5:=f0 (R e18 h8) (R e20 h19);
let h16:=f1 (L e19 h5) (L e30 h9);
let h21:=f2 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e34 h16) (R e35 h21)))) (fun h3=>s01 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h21:=f0 (L e17 h4) (L e13 h3);
let h5:=f1 (R e21 h21) (R e20 h19);
let h8:=f2 (L e5 h1) (L e18 h5);
B (L e30 h9) (L e19 h5) (R e41 h18)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h16:=f2 (L e30 h9) (R e41 h18);
let h5:=f0 (R e20 h19) (R e19 h16);
let h11:=f1 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e35 h11) (L e13 h3))) (fun h9=>let h8:=f2 (L e5 h1) (R e29 h9);
s02 (R e14 h9) (fun h4=>let h21:=f1 (L e17 h4) (L e13 h3);
let h5:=f0 (R e21 h21) (R e18 h8);
let h11:=f2 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e30 h9) (L e34 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h5:=f0 (R e20 h19) (R e18 h8);
let h16:=f2 (L e19 h5) (L e30 h9);
let h21:=f1 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e35 h21) (R e34 h16)))))) (fun h0=>s01 (L e0 h0) (fun h2=>let h14:=f2 (L e10 h2) (L e22 h6);
let h22:=f2 (L e11 h2) (L e25 h6);
s12 (L e3 h1) (fun h3=>s02 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h16:=f1 (L e30 h9) (R e41 h18);
let h5:=f0 (R e19 h16) (R e20 h19);
let h11:=f2 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e13 h3) (L e35 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h21:=f0 (L e13 h3) (L e17 h4);
let h5:=f2 (R e21 h21) (R e20 h19);
let h8:=f1 (L e5 h1) (L e18 h5);
B (L e30 h9) (R e41 h18) (L e19 h5))) (fun h9=>let h8:=f1 (L e5 h1) (R e29 h9);
s01 (R e14 h9) (fun h4=>let h21:=f2 (L e17 h4) (L e13 h3);
let h5:=f0 (R e18 h8) (R e21 h21);
let h11:=f1 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e34 h11) (L e30 h9)) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h5:=f0 (R e18 h8) (R e20 h19);
let h16:=f1 (L e19 h5) (L e30 h9);
let h21:=f2 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e34 h16) (R e35 h21)))) (fun h3=>s01 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h21:=f0 (L e17 h4) (L e13 h3);
let h5:=f1 (R e21 h21) (R e20 h19);
let h8:=f2 (L e5 h1) (L e18 h5);
B (L e30 h9) (L e19 h5) (R e41 h18)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h16:=f2 (L e30 h9) (R e41 h18);
let h5:=f0 (R e20 h19) (R e19 h16);
let h11:=f1 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e35 h11) (L e13 h3))) (fun h9=>let h8:=f2 (L e5 h1) (R e29 h9);
s02 (R e14 h9) (fun h4=>let h21:=f1 (L e17 h4) (L e13 h3);
let h5:=f0 (R e21 h21) (R e18 h8);
let h11:=f2 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e30 h9) (L e34 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h5:=f0 (R e20 h19) (R e18 h8);
let h16:=f2 (L e19 h5) (L e30 h9);
let h21:=f1 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e35 h21) (R e34 h16))))) (fun h2=>s12 (L e3 h1) (fun h3=>s02 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h16:=f1 (L e30 h9) (R e41 h18);
let h5:=f0 (R e19 h16) (R e20 h19);
let h11:=f2 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e13 h3) (L e35 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h21:=f0 (L e13 h3) (L e17 h4);
let h5:=f2 (R e21 h21) (R e20 h19);
let h8:=f1 (L e5 h1) (L e18 h5);
B (L e30 h9) (R e41 h18) (L e19 h5))) (fun h9=>let h8:=f1 (L e5 h1) (R e29 h9);
s01 (R e14 h9) (fun h4=>let h21:=f2 (L e17 h4) (L e13 h3);
let h5:=f0 (R e18 h8) (R e21 h21);
let h11:=f1 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e34 h11) (L e30 h9)) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h5:=f0 (R e18 h8) (R e20 h19);
let h16:=f1 (L e19 h5) (L e30 h9);
let h21:=f2 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e34 h16) (R e35 h21)))) (fun h3=>s01 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h21:=f0 (L e17 h4) (L e13 h3);
let h5:=f1 (R e21 h21) (R e20 h19);
let h8:=f2 (L e5 h1) (L e18 h5);
B (L e30 h9) (L e19 h5) (R e41 h18)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h16:=f2 (L e30 h9) (R e41 h18);
let h5:=f0 (R e20 h19) (R e19 h16);
let h11:=f1 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e35 h11) (L e13 h3))) (fun h9=>let h8:=f2 (L e5 h1) (R e29 h9);
s02 (R e14 h9) (fun h4=>let h21:=f1 (L e17 h4) (L e13 h3);
let h5:=f0 (R e21 h21) (R e18 h8);
let h11:=f2 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e30 h9) (L e34 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h5:=f0 (R e20 h19) (R e18 h8);
let h16:=f2 (L e19 h5) (L e30 h9);
let h21:=f1 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e35 h21) (R e34 h16))))))) (fun h13=>let h0:=f0 (R e1 h10) (R e2 h13);
let h14:=f0 (L e22 h6) (L e38 h13);
s12 (L e0 h0) (fun h2=>s12 (L e3 h1) (fun h3=>s02 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h16:=f1 (L e30 h9) (R e41 h18);
let h5:=f0 (R e19 h16) (R e20 h19);
let h11:=f2 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e13 h3) (L e35 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h21:=f0 (L e13 h3) (L e17 h4);
let h5:=f2 (R e21 h21) (R e20 h19);
let h8:=f1 (L e5 h1) (L e18 h5);
B (L e30 h9) (R e41 h18) (L e19 h5))) (fun h9=>let h8:=f1 (L e5 h1) (R e29 h9);
s01 (R e14 h9) (fun h4=>let h21:=f2 (L e17 h4) (L e13 h3);
let h5:=f0 (R e18 h8) (R e21 h21);
let h11:=f1 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e34 h11) (L e30 h9)) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h5:=f0 (R e18 h8) (R e20 h19);
let h16:=f1 (L e19 h5) (L e30 h9);
let h21:=f2 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e34 h16) (R e35 h21)))) (fun h3=>s01 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h21:=f0 (L e17 h4) (L e13 h3);
let h5:=f1 (R e21 h21) (R e20 h19);
let h8:=f2 (L e5 h1) (L e18 h5);
B (L e30 h9) (L e19 h5) (R e41 h18)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h16:=f2 (L e30 h9) (R e41 h18);
let h5:=f0 (R e20 h19) (R e19 h16);
let h11:=f1 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e35 h11) (L e13 h3))) (fun h9=>let h8:=f2 (L e5 h1) (R e29 h9);
s02 (R e14 h9) (fun h4=>let h21:=f1 (L e17 h4) (L e13 h3);
let h5:=f0 (R e21 h21) (R e18 h8);
let h11:=f2 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e30 h9) (L e34 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h5:=f0 (R e20 h19) (R e18 h8);
let h16:=f2 (L e19 h5) (L e30 h9);
let h21:=f1 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e35 h21) (R e34 h16))))) (fun h2=>let h22:=f0 (L e25 h6) (L e11 h2);
s12 (L e3 h1) (fun h3=>s02 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h16:=f1 (L e30 h9) (R e41 h18);
let h5:=f0 (R e19 h16) (R e20 h19);
let h11:=f2 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e13 h3) (L e35 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h21:=f0 (L e13 h3) (L e17 h4);
let h5:=f2 (R e21 h21) (R e20 h19);
let h8:=f1 (L e5 h1) (L e18 h5);
B (L e30 h9) (R e41 h18) (L e19 h5))) (fun h9=>let h8:=f1 (L e5 h1) (R e29 h9);
s01 (R e14 h9) (fun h4=>let h21:=f2 (L e17 h4) (L e13 h3);
let h5:=f0 (R e18 h8) (R e21 h21);
let h11:=f1 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e34 h11) (L e30 h9)) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h5:=f0 (R e18 h8) (R e20 h19);
let h16:=f1 (L e19 h5) (L e30 h9);
let h21:=f2 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e34 h16) (R e35 h21)))) (fun h3=>s01 (L e12 h3) (fun h9=>s12 (R e14 h9) (fun h4=>let h18:=f2 (L e42 h17) (L e15 h4);
let h19:=f2 (L e9 h1) (L e16 h4);
let h21:=f0 (L e17 h4) (L e13 h3);
let h5:=f1 (R e21 h21) (R e20 h19);
let h8:=f2 (L e5 h1) (L e18 h5);
B (L e30 h9) (L e19 h5) (R e41 h18)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h16:=f2 (L e30 h9) (R e41 h18);
let h5:=f0 (R e20 h19) (R e19 h16);
let h11:=f1 (L e6 h1) (R e34 h16);
B (L e21 h5) (L e35 h11) (L e13 h3))) (fun h9=>let h8:=f2 (L e5 h1) (R e29 h9);
s02 (R e14 h9) (fun h4=>let h21:=f1 (L e17 h4) (L e13 h3);
let h5:=f0 (R e21 h21) (R e18 h8);
let h11:=f2 (L e6 h1) (R e35 h21);
B (L e19 h5) (L e30 h9) (L e34 h11)) (fun h4=>let h18:=f1 (L e42 h17) (L e15 h4);
let h19:=f1 (L e9 h1) (L e16 h4);
let h5:=f0 (R e20 h19) (R e18 h8);
let h16:=f2 (L e19 h5) (L e30 h9);
let h21:=f1 (L e21 h5) (L e13 h3);
B (L e6 h1) (R e35 h21) (R e34 h16)))))))
  )
