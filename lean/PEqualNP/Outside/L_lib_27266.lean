theorem PEqualNP.Outside.L_lib_27266 : (∀ (E : List (Nat × Nat)),
  E = [(0, 4), (0, 11), (0, 15), (0, 18), (1, 3), (1, 8), (1, 17), (1, 19), (1, 21), (2, 7), (2, 14), (2, 17), (3, 12), (3, 13), (3, 17), (4, 18), (4, 19), (4, 22), (5, 7), (5, 8), (5, 10), (5, 14), (6, 11), (6, 15), (6, 17), (6, 18), (6, 20), (7, 16), (7, 23), (8, 12), (8, 16), (9, 10), (9, 12), (9, 13), (9, 17), (9, 20), (10, 12), (10, 13), (10, 21), (11, 22), (13, 16), (13, 23), (14, 17), (14, 19), (14, 20), (14, 21), (16, 21), (17, 18), (17, 22), (17, 23)] →
  ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have mem_step : ∀ {a : Nat × Nat} {l : List (Nat × Nat)},
      (∀ x ∈ a :: l, col x.1 ≠ col x.2) → (col a.1 ≠ col a.2) ∧ (∀ x ∈ l, col x.1 ≠ col x.2) :=
    fun h => ⟨h _ (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩
  have ⟨he0, h⟩ := mem_step h
  have ⟨he1, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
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
  have ⟨_, h⟩ := mem_step h
  have ⟨he14, h⟩ := mem_step h
  have ⟨he15, h⟩ := mem_step h
  have ⟨he16, h⟩ := mem_step h
  have ⟨he17, h⟩ := mem_step h
  have ⟨he18, h⟩ := mem_step h
  have ⟨he19, h⟩ := mem_step h
  have ⟨he20, h⟩ := mem_step h
  have ⟨he21, h⟩ := mem_step h
  have ⟨he22, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 9) (col 10) (col v)
  have e0 : c 0 ≠ c 4 := perm_ne he31 he0
  have e1 : c 0 ≠ c 11 := perm_ne he31 he1
  have e3 : c 0 ≠ c 18 := perm_ne he31 he3
  have e4 : c 1 ≠ c 3 := perm_ne he31 he4
  have e5 : c 1 ≠ c 8 := perm_ne he31 he5
  have e6 : c 1 ≠ c 17 := perm_ne he31 he6
  have e7 : c 1 ≠ c 19 := perm_ne he31 he7
  have e8 : c 1 ≠ c 21 := perm_ne he31 he8
  have e9 : c 2 ≠ c 7 := perm_ne he31 he9
  have e10 : c 2 ≠ c 14 := perm_ne he31 he10
  have e11 : c 2 ≠ c 17 := perm_ne he31 he11
  have e12 : c 3 ≠ c 12 := perm_ne he31 he12
  have e14 : c 3 ≠ c 17 := perm_ne he31 he14
  have e15 : c 4 ≠ c 18 := perm_ne he31 he15
  have e16 : c 4 ≠ c 19 := perm_ne he31 he16
  have e17 : c 4 ≠ c 22 := perm_ne he31 he17
  have e18 : c 5 ≠ c 7 := perm_ne he31 he18
  have e19 : c 5 ≠ c 8 := perm_ne he31 he19
  have e20 : c 5 ≠ c 10 := perm_ne he31 he20
  have e21 : c 5 ≠ c 14 := perm_ne he31 he21
  have e22 : c 6 ≠ c 11 := perm_ne he31 he22
  have e24 : c 6 ≠ c 17 := perm_ne he31 he24
  have e25 : c 6 ≠ c 18 := perm_ne he31 he25
  have e26 : c 6 ≠ c 20 := perm_ne he31 he26
  have e27 : c 7 ≠ c 16 := perm_ne he31 he27
  have e28 : c 7 ≠ c 23 := perm_ne he31 he28
  have e29 : c 8 ≠ c 12 := perm_ne he31 he29
  have e30 : c 8 ≠ c 16 := perm_ne he31 he30
  have e32 : c 9 ≠ c 12 := perm_ne he31 he32
  have e33 : c 9 ≠ c 13 := perm_ne he31 he33
  have e34 : c 9 ≠ c 17 := perm_ne he31 he34
  have e35 : c 9 ≠ c 20 := perm_ne he31 he35
  have e36 : c 10 ≠ c 12 := perm_ne he31 he36
  have e37 : c 10 ≠ c 13 := perm_ne he31 he37
  have e38 : c 10 ≠ c 21 := perm_ne he31 he38
  have e39 : c 11 ≠ c 22 := perm_ne he31 he39
  have e40 : c 13 ≠ c 16 := perm_ne he31 he40
  have e41 : c 13 ≠ c 23 := perm_ne he31 he41
  have e42 : c 14 ≠ c 17 := perm_ne he31 he42
  have e43 : c 14 ≠ c 19 := perm_ne he31 he43
  have e44 : c 14 ≠ c 20 := perm_ne he31 he44
  have e45 : c 14 ≠ c 21 := perm_ne he31 he45
  have e46 : c 16 ≠ c 21 := perm_ne he31 he46
  have e47 : c 17 ≠ c 18 := perm_ne he31 he47
  have e48 : c 17 ≠ c 22 := perm_ne he31 he48
  have e49 : c 17 ≠ c 23 := perm_ne he31 he49
  have h9 : c 9 = 0 := perm_a _ _
  have h10 : c 10 = 1 := perm_b he31
  exact (
let h12:=f2 (L e32 h9) (L e36 h10);
let h13:=f2 (L e33 h9) (L e37 h10);
s12 (L e34 h9) (fun h17=>let h3:=f0 (R e14 h17) (R e12 h12);
let h23:=f0 (L e49 h17) (L e41 h13);
let h1:=f2 (R e4 h3) (R e6 h17);
let h21:=f0 (L e38 h10) (L e8 h1);
let h14:=f2 (R e45 h21) (R e42 h17);
let h16:=f1 (R e46 h21) (L e40 h13);
let h20:=f1 (L e35 h9) (L e44 h14);
let h2:=f0 (R e11 h17) (R e10 h14);
let h5:=f0 (R e20 h10) (R e21 h14);
let h7:=f2 (L e9 h2) (R e27 h16);
B (L e19 h5) (R e30 h16) (L e5 h1)) (fun h17=>s01 (R e6 h17) (fun h1=>let h3:=f1 (L e4 h1) (R e12 h12);
let h8:=f1 (L e5 h1) (R e29 h12);
let h16:=f0 (L e30 h8) (L e40 h13);
let h21:=f2 (L e8 h1) (L e38 h10);
s01 (R e42 h17) (fun h14=>let h2:=f1 (R e10 h14) (R e11 h17);
let h5:=f2 (R e21 h14) (R e19 h8);
B (R e27 h16) (L e9 h2) (L e18 h5)) (fun h14=>let h2:=f0 (R e10 h14) (R e11 h17);
let h19:=f2 (L e7 h1) (L e43 h14);
let h20:=f2 (L e35 h9) (L e44 h14);
s01 (R e24 h17) (fun h6=>let h18:=f1 (L e25 h6) (L e47 h17);
let h4:=f0 (R e15 h18) (R e16 h19);
let h22:=f1 (L e17 h4) (L e48 h17);
let h0:=f2 (R e0 h4) (R e3 h18);
B (L e22 h6) (R e39 h22) (L e1 h0)) (fun h6=>let h18:=f0 (L e25 h6) (L e47 h17);
let h4:=f1 (R e15 h18) (R e16 h19);
let h22:=f0 (L e17 h4) (L e48 h17);
let h0:=f2 (R e3 h18) (R e0 h4);
B (R e39 h22) (L e22 h6) (L e1 h0)))) (fun h1=>let h3:=f0 (L e4 h1) (R e12 h12);
let h8:=f0 (L e5 h1) (R e29 h12);
let h16:=f1 (L e30 h8) (L e40 h13);
let h5:=f2 (R e19 h8) (R e20 h10);
let h7:=f0 (R e27 h16) (L e18 h5);
let h23:=f1 (L e28 h7) (L e41 h13);
let h2:=f1 (R e9 h7) (R e11 h17);
let h14:=f0 (L e10 h2) (L e21 h5);
let h19:=f2 (L e43 h14) (L e7 h1);
let h21:=f2 (L e45 h14) (L e8 h1);
s01 (R e24 h17) (fun h6=>let h18:=f1 (L e25 h6) (L e47 h17);
let h4:=f0 (R e15 h18) (R e16 h19);
let h22:=f1 (L e17 h4) (L e48 h17);
let h0:=f2 (R e0 h4) (R e3 h18);
B (L e22 h6) (R e39 h22) (L e1 h0)) (fun h6=>let h18:=f0 (L e25 h6) (L e47 h17);
let h20:=f2 (L e35 h9) (L e26 h6);
let h4:=f1 (R e15 h18) (R e16 h19);
let h22:=f0 (L e17 h4) (L e48 h17);
let h0:=f2 (R e3 h18) (R e0 h4);
B (R e39 h22) (L e22 h6) (L e1 h0))))
  )
