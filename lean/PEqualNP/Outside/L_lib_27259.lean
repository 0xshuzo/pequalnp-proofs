theorem PEqualNP.Outside.L_lib_27259 : (∀ (E : List (Nat × Nat)),
  E = [(0, 2), (0, 8), (0, 9), (0, 18), (1, 11), (1, 15), (1, 17), (2, 6), (2, 8), (2, 22), (3, 5), (3, 16), (3, 17), (3, 20), (4, 11), (4, 15), (4, 21), (5, 21), (5, 22), (5, 23), (6, 9), (6, 12), (7, 9), (7, 12), (7, 19), (8, 18), (8, 19), (9, 18), (10, 11), (10, 13), (10, 21), (10, 22), (11, 14), (12, 15), (13, 14), (13, 15), (14, 17), (14, 20), (15, 16), (15, 20), (15, 23), (16, 21), (17, 23), (18, 19), (19, 22)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 8) (col 18) (col v)
  have e0 : c 0 ≠ c 2 := perm_ne he25 he0
  have e1 : c 0 ≠ c 8 := perm_ne he25 he1
  have e2 : c 0 ≠ c 9 := perm_ne he25 he2
  have e3 : c 0 ≠ c 18 := perm_ne he25 he3
  have e4 : c 1 ≠ c 11 := perm_ne he25 he4
  have e5 : c 1 ≠ c 15 := perm_ne he25 he5
  have e6 : c 1 ≠ c 17 := perm_ne he25 he6
  have e7 : c 2 ≠ c 6 := perm_ne he25 he7
  have e8 : c 2 ≠ c 8 := perm_ne he25 he8
  have e9 : c 2 ≠ c 22 := perm_ne he25 he9
  have e10 : c 3 ≠ c 5 := perm_ne he25 he10
  have e11 : c 3 ≠ c 16 := perm_ne he25 he11
  have e12 : c 3 ≠ c 17 := perm_ne he25 he12
  have e13 : c 3 ≠ c 20 := perm_ne he25 he13
  have e14 : c 4 ≠ c 11 := perm_ne he25 he14
  have e15 : c 4 ≠ c 15 := perm_ne he25 he15
  have e16 : c 4 ≠ c 21 := perm_ne he25 he16
  have e17 : c 5 ≠ c 21 := perm_ne he25 he17
  have e18 : c 5 ≠ c 22 := perm_ne he25 he18
  have e19 : c 5 ≠ c 23 := perm_ne he25 he19
  have e20 : c 6 ≠ c 9 := perm_ne he25 he20
  have e21 : c 6 ≠ c 12 := perm_ne he25 he21
  have e22 : c 7 ≠ c 9 := perm_ne he25 he22
  have e23 : c 7 ≠ c 12 := perm_ne he25 he23
  have e24 : c 7 ≠ c 19 := perm_ne he25 he24
  have e26 : c 8 ≠ c 19 := perm_ne he25 he26
  have e27 : c 9 ≠ c 18 := perm_ne he25 he27
  have e28 : c 10 ≠ c 11 := perm_ne he25 he28
  have e29 : c 10 ≠ c 13 := perm_ne he25 he29
  have e30 : c 10 ≠ c 21 := perm_ne he25 he30
  have e31 : c 10 ≠ c 22 := perm_ne he25 he31
  have e32 : c 11 ≠ c 14 := perm_ne he25 he32
  have e33 : c 12 ≠ c 15 := perm_ne he25 he33
  have e34 : c 13 ≠ c 14 := perm_ne he25 he34
  have e35 : c 13 ≠ c 15 := perm_ne he25 he35
  have e36 : c 14 ≠ c 17 := perm_ne he25 he36
  have e37 : c 14 ≠ c 20 := perm_ne he25 he37
  have e38 : c 15 ≠ c 16 := perm_ne he25 he38
  have e39 : c 15 ≠ c 20 := perm_ne he25 he39
  have e40 : c 15 ≠ c 23 := perm_ne he25 he40
  have e41 : c 16 ≠ c 21 := perm_ne he25 he41
  have e42 : c 17 ≠ c 23 := perm_ne he25 he42
  have e43 : c 18 ≠ c 19 := perm_ne he25 he43
  have e44 : c 19 ≠ c 22 := perm_ne he25 he44
  have h8 : c 8 = 0 := perm_a _ _
  have h18 : c 18 = 1 := perm_b he25
  exact (
let h0:=f2 (R e1 h8) (R e3 h18);
let h2:=f1 (R e8 h8) (L e0 h0);
let h9:=f0 (R e27 h18) (L e2 h0);
let h19:=f2 (L e26 h8) (L e43 h18);
let h22:=f0 (L e9 h2) (L e44 h19);
let h6:=f2 (R e20 h9) (L e7 h2);
let h7:=f1 (R e22 h9) (R e24 h19);
let h12:=f0 (L e23 h7) (L e21 h6);
s12 (L e33 h12) (fun h15=>s12 (R e18 h22) (fun h5=>s02 (R e10 h5) (fun h3=>let h16:=f2 (L e11 h3) (L e38 h15);
let h20:=f2 (L e13 h3) (L e39 h15);
let h21:=f0 (L e17 h5) (L e41 h16);
let h4:=f2 (R e16 h21) (R e15 h15);
s12 (R e30 h21) (fun h10=>let h11:=f0 (L e28 h10) (L e14 h4);
let h14:=f1 (L e32 h11) (R e37 h20);
let h17:=f2 (L e12 h3) (L e36 h14);
let h23:=f0 (L e19 h5) (L e42 h17);
B (R e4 h11) (R e5 h15) (R e6 h17)) (fun h10=>let h13:=f0 (R e35 h15) (L e29 h10);
let h14:=f1 (L e34 h13) (R e37 h20);
let h17:=f2 (L e12 h3) (L e36 h14);
let h23:=f0 (L e19 h5) (L e42 h17);
let h1:=f0 (R e5 h15) (R e6 h17);
B (L e4 h1) (R e32 h14) (L e14 h4))) (fun h3=>let h16:=f0 (L e38 h15) (L e11 h3);
let h20:=f0 (L e39 h15) (L e13 h3);
let h21:=f2 (L e41 h16) (L e17 h5);
let h4:=f0 (R e15 h15) (R e16 h21);
let h10:=f1 (R e31 h22) (R e30 h21);
let h11:=f2 (L e14 h4) (L e28 h10);
let h14:=f1 (R e37 h20) (L e32 h11);
let h17:=f0 (L e36 h14) (L e12 h3);
let h23:=f2 (L e42 h17) (L e19 h5);
B (R e6 h17) (R e5 h15) (R e4 h11))) (fun h5=>let h23:=f0 (L e40 h15) (L e19 h5);
s12 (R e31 h22) (fun h10=>let h21:=f0 (L e30 h10) (L e17 h5);
let h4:=f2 (R e16 h21) (R e15 h15);
let h11:=f0 (L e28 h10) (L e14 h4);
let h16:=f2 (R e41 h21) (L e38 h15);
let h1:=f2 (R e4 h11) (R e5 h15);
let h17:=f1 (R e42 h23) (L e6 h1);
let h3:=f0 (R e12 h17) (R e10 h5);
let h14:=f2 (L e32 h11) (R e36 h17);
B (L e13 h3) (L e39 h15) (L e37 h14)) (fun h10=>let h13:=f0 (R e35 h15) (L e29 h10);
s01 (R e10 h5) (fun h3=>let h16:=f2 (L e11 h3) (L e38 h15);
let h20:=f2 (L e13 h3) (L e39 h15);
let h14:=f1 (L e34 h13) (R e37 h20);
let h17:=f2 (L e12 h3) (L e36 h14);
let h1:=f0 (R e5 h15) (R e6 h17);
B (L e4 h1) (R e32 h14) (L e28 h10)) (fun h3=>let h17:=f2 (R e42 h23) (L e12 h3);
let h1:=f0 (R e5 h15) (R e6 h17);
let h11:=f1 (L e4 h1) (L e28 h10);
B (L e34 h13) (L e32 h11) (R e36 h17))))) (fun h15=>s12 (R e18 h22) (fun h5=>let h23:=f0 (L e19 h5) (L e40 h15);
s12 (R e31 h22) (fun h10=>let h13:=f0 (L e29 h10) (R e35 h15);
s02 (R e10 h5) (fun h3=>let h16:=f1 (L e11 h3) (L e38 h15);
let h20:=f1 (L e13 h3) (L e39 h15);
let h14:=f2 (L e34 h13) (R e37 h20);
let h17:=f1 (L e12 h3) (L e36 h14);
let h1:=f0 (R e6 h17) (R e5 h15);
B (L e4 h1) (L e28 h10) (R e32 h14)) (fun h3=>let h17:=f1 (R e42 h23) (L e12 h3);
let h1:=f0 (R e6 h17) (R e5 h15);
let h11:=f2 (L e4 h1) (L e28 h10);
B (L e34 h13) (R e36 h17) (L e32 h11))) (fun h10=>let h21:=f0 (L e17 h5) (L e30 h10);
let h4:=f1 (R e16 h21) (R e15 h15);
let h11:=f0 (L e14 h4) (L e28 h10);
let h16:=f1 (R e41 h21) (L e38 h15);
let h1:=f1 (R e4 h11) (R e5 h15);
let h17:=f2 (R e42 h23) (L e6 h1);
let h3:=f0 (R e10 h5) (R e12 h17);
let h14:=f1 (L e32 h11) (R e36 h17);
B (L e13 h3) (L e37 h14) (L e39 h15))) (fun h5=>s01 (R e10 h5) (fun h3=>let h16:=f1 (L e11 h3) (L e38 h15);
let h20:=f1 (L e13 h3) (L e39 h15);
let h21:=f0 (L e41 h16) (L e17 h5);
let h4:=f1 (R e16 h21) (R e15 h15);
s12 (R e30 h21) (fun h10=>let h13:=f0 (L e29 h10) (R e35 h15);
let h14:=f2 (L e34 h13) (R e37 h20);
let h17:=f1 (L e12 h3) (L e36 h14);
let h23:=f0 (L e42 h17) (L e19 h5);
let h1:=f0 (R e6 h17) (R e5 h15);
B (L e4 h1) (L e14 h4) (R e32 h14)) (fun h10=>let h11:=f0 (L e14 h4) (L e28 h10);
let h14:=f2 (L e32 h11) (R e37 h20);
let h17:=f1 (L e12 h3) (L e36 h14);
let h23:=f0 (L e42 h17) (L e19 h5);
B (R e4 h11) (R e6 h17) (R e5 h15))) (fun h3=>let h16:=f0 (L e11 h3) (L e38 h15);
let h20:=f0 (L e13 h3) (L e39 h15);
let h21:=f1 (L e41 h16) (L e17 h5);
let h4:=f0 (R e16 h21) (R e15 h15);
let h10:=f2 (R e31 h22) (R e30 h21);
let h11:=f1 (L e14 h4) (L e28 h10);
let h14:=f2 (R e37 h20) (L e32 h11);
let h17:=f0 (L e12 h3) (L e36 h14);
let h23:=f1 (L e42 h17) (L e19 h5);
B (R e6 h17) (R e4 h11) (R e5 h15))))
  )
