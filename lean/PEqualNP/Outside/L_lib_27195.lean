theorem PEqualNP.Outside.L_lib_27195 : (∀ (E : List (Nat × Nat)),
  E = [(0, 6), (0, 9), (0, 19), (1, 6), (1, 10), (1, 15), (1, 17), (2, 8), (2, 11), (2, 16), (2, 19), (3, 7), (3, 11), (3, 19), (4, 7), (4, 11), (4, 13), (4, 14), (5, 6), (5, 8), (5, 15), (5, 19), (6, 16), (7, 12), (7, 18), (8, 10), (9, 11), (9, 14), (9, 16), (10, 16), (10, 19), (12, 13), (12, 15), (12, 17), (13, 19), (14, 19), (15, 18), (17, 19), (18, 19)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 10) (col 19) (col v)
  have e0 : c 0 ≠ c 6 := perm_ne he30 he0
  have e1 : c 0 ≠ c 9 := perm_ne he30 he1
  have e2 : c 0 ≠ c 19 := perm_ne he30 he2
  have e3 : c 1 ≠ c 6 := perm_ne he30 he3
  have e4 : c 1 ≠ c 10 := perm_ne he30 he4
  have e5 : c 1 ≠ c 15 := perm_ne he30 he5
  have e6 : c 1 ≠ c 17 := perm_ne he30 he6
  have e7 : c 2 ≠ c 8 := perm_ne he30 he7
  have e8 : c 2 ≠ c 11 := perm_ne he30 he8
  have e9 : c 2 ≠ c 16 := perm_ne he30 he9
  have e10 : c 2 ≠ c 19 := perm_ne he30 he10
  have e11 : c 3 ≠ c 7 := perm_ne he30 he11
  have e12 : c 3 ≠ c 11 := perm_ne he30 he12
  have e13 : c 3 ≠ c 19 := perm_ne he30 he13
  have e14 : c 4 ≠ c 7 := perm_ne he30 he14
  have e15 : c 4 ≠ c 11 := perm_ne he30 he15
  have e16 : c 4 ≠ c 13 := perm_ne he30 he16
  have e17 : c 4 ≠ c 14 := perm_ne he30 he17
  have e18 : c 5 ≠ c 6 := perm_ne he30 he18
  have e19 : c 5 ≠ c 8 := perm_ne he30 he19
  have e20 : c 5 ≠ c 15 := perm_ne he30 he20
  have e21 : c 5 ≠ c 19 := perm_ne he30 he21
  have e22 : c 6 ≠ c 16 := perm_ne he30 he22
  have e23 : c 7 ≠ c 12 := perm_ne he30 he23
  have e24 : c 7 ≠ c 18 := perm_ne he30 he24
  have e25 : c 8 ≠ c 10 := perm_ne he30 he25
  have e26 : c 9 ≠ c 11 := perm_ne he30 he26
  have e27 : c 9 ≠ c 14 := perm_ne he30 he27
  have e28 : c 9 ≠ c 16 := perm_ne he30 he28
  have e29 : c 10 ≠ c 16 := perm_ne he30 he29
  have e31 : c 12 ≠ c 13 := perm_ne he30 he31
  have e32 : c 12 ≠ c 15 := perm_ne he30 he32
  have e33 : c 12 ≠ c 17 := perm_ne he30 he33
  have e34 : c 13 ≠ c 19 := perm_ne he30 he34
  have e35 : c 14 ≠ c 19 := perm_ne he30 he35
  have e36 : c 15 ≠ c 18 := perm_ne he30 he36
  have e37 : c 17 ≠ c 19 := perm_ne he30 he37
  have e38 : c 18 ≠ c 19 := perm_ne he30 he38
  have h10 : c 10 = 0 := perm_a _ _
  have h19 : c 19 = 1 := perm_b he30
  exact (
s02 (R e10 h19) (fun h2=>s12 (R e4 h10) (fun h1=>s02 (R e21 h19) (fun h5=>let h6:=f2 (L e18 h5) (L e3 h1);
let h15:=f2 (L e20 h5) (L e5 h1);
let h16:=f1 (L e9 h2) (L e22 h6);
let h18:=f0 (R e38 h19) (L e36 h15);
let h0:=f0 (R e2 h19) (R e0 h6);
let h9:=f2 (L e1 h0) (R e28 h16);
let h11:=f1 (L e8 h2) (L e26 h9);
let h14:=f0 (R e35 h19) (L e27 h9);
let h4:=f2 (R e17 h14) (R e15 h11);
let h7:=f1 (R e24 h18) (L e14 h4);
let h12:=f0 (L e23 h7) (R e32 h15);
B (L e31 h12) (R e34 h19) (L e16 h4)) (fun h5=>let h6:=f0 (L e3 h1) (L e18 h5);
let h8:=f1 (L e7 h2) (L e19 h5);
let h15:=f0 (L e5 h1) (L e20 h5);
let h18:=f2 (L e36 h15) (R e38 h19);
let h0:=f2 (R e0 h6) (R e2 h19);
s01 (R e24 h18) (fun h7=>let h3:=f2 (R e11 h7) (R e13 h19);
let h11:=f1 (L e8 h2) (L e12 h3);
let h4:=f2 (R e14 h7) (R e15 h11);
let h9:=f0 (R e26 h11) (L e1 h0);
let h13:=f0 (R e34 h19) (L e16 h4);
B (L e27 h9) (R e35 h19) (L e17 h4)) (fun h7=>let h12:=f2 (R e32 h15) (L e23 h7);
let h13:=f0 (R e34 h19) (L e31 h12);
let h17:=f0 (L e6 h1) (L e33 h12);
let h4:=f2 (R e16 h13) (R e14 h7);
let h11:=f1 (L e8 h2) (L e15 h4);
let h14:=f0 (R e35 h19) (L e17 h4);
B (R e27 h14) (R e26 h11) (L e1 h0)))) (fun h1=>let h17:=f0 (R e37 h19) (L e6 h1);
s12 (R e33 h17) (fun h12=>let h15:=f0 (L e32 h12) (L e5 h1);
let h18:=f2 (L e36 h15) (R e38 h19);
let h5:=f2 (R e20 h15) (R e21 h19);
let h7:=f0 (R e23 h12) (R e24 h18);
let h8:=f1 (L e7 h2) (L e19 h5);
let h3:=f2 (R e11 h7) (R e13 h19);
let h11:=f1 (L e8 h2) (L e12 h3);
let h4:=f2 (R e14 h7) (R e15 h11);
let h13:=f0 (L e31 h12) (L e16 h4);
let h14:=f0 (R e35 h19) (L e17 h4);
let h9:=f2 (R e27 h14) (R e26 h11);
let h16:=f1 (L e9 h2) (L e28 h9);
let h0:=f0 (R e2 h19) (R e1 h9);
B (L e0 h0) (R e22 h16) (L e3 h1)) (fun h12=>let h13:=f0 (R e34 h19) (L e31 h12);
s12 (R e16 h13) (fun h4=>let h7:=f0 (L e14 h4) (R e23 h12);
let h11:=f2 (L e8 h2) (L e15 h4);
let h18:=f2 (L e24 h7) (R e38 h19);
B (R e11 h7) (R e13 h19) (R e12 h11)) (fun h4=>let h11:=f1 (L e8 h2) (L e15 h4);
let h14:=f0 (R e35 h19) (L e17 h4);
let h9:=f2 (R e27 h14) (R e26 h11);
let h16:=f1 (L e9 h2) (L e28 h9);
let h0:=f0 (R e2 h19) (R e1 h9);
B (L e0 h0) (R e22 h16) (L e3 h1))))) (fun h2=>let h8:=f1 (R e25 h10) (L e7 h2);
let h16:=f1 (L e29 h10) (L e9 h2);
s12 (R e4 h10) (fun h1=>s02 (R e19 h8) (fun h5=>let h6:=f2 (L e18 h5) (L e3 h1);
let h15:=f2 (L e20 h5) (L e5 h1);
let h18:=f0 (R e38 h19) (L e36 h15);
let h0:=f0 (R e2 h19) (R e0 h6);
let h9:=f2 (L e1 h0) (R e28 h16);
let h14:=f0 (R e35 h19) (L e27 h9);
s12 (R e17 h14) (fun h4=>let h7:=f2 (R e24 h18) (L e14 h4);
let h11:=f0 (L e15 h4) (L e8 h2);
B (R e12 h11) (R e13 h19) (R e11 h7)) (fun h4=>let h7:=f1 (R e24 h18) (L e14 h4);
let h12:=f0 (L e23 h7) (R e32 h15);
B (L e31 h12) (R e34 h19) (L e16 h4))) (fun h5=>let h6:=f0 (L e3 h1) (L e18 h5);
let h15:=f0 (L e5 h1) (L e20 h5);
let h18:=f2 (L e36 h15) (R e38 h19);
let h0:=f2 (R e0 h6) (R e2 h19);
let h9:=f0 (R e28 h16) (L e1 h0);
let h11:=f1 (L e26 h9) (L e8 h2);
let h14:=f2 (L e27 h9) (R e35 h19);
let h4:=f0 (R e15 h11) (R e17 h14);
let h7:=f1 (L e14 h4) (R e24 h18);
let h12:=f2 (R e32 h15) (L e23 h7);
B (L e16 h4) (R e34 h19) (L e31 h12))) (fun h1=>let h6:=f0 (R e22 h16) (L e3 h1);
let h17:=f0 (R e37 h19) (L e6 h1);
let h0:=f2 (R e0 h6) (R e2 h19);
let h5:=f2 (R e18 h6) (R e19 h8);
let h9:=f0 (R e28 h16) (L e1 h0);
let h11:=f1 (L e26 h9) (L e8 h2);
let h14:=f2 (L e27 h9) (R e35 h19);
let h4:=f0 (R e15 h11) (R e17 h14);
let h13:=f2 (L e16 h4) (R e34 h19);
let h12:=f1 (R e33 h17) (R e31 h13);
let h15:=f0 (L e32 h12) (L e5 h1);
let h18:=f2 (L e36 h15) (R e38 h19);
B (L e14 h4) (R e23 h12) (R e24 h18)))
  )
