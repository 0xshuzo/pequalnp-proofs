theorem PEqualNP.Outside.L_lib_27162 : (∀ (E : List (Nat × Nat)),
  E = [(0, 4), (0, 5), (0, 8), (0, 13), (0, 17), (1, 2), (1, 5), (1, 13), (1, 15), (2, 6), (2, 7), (2, 16), (3, 5), (3, 6), (3, 15), (3, 16), (4, 8), (5, 12), (6, 11), (6, 13), (7, 10), (7, 14), (7, 15), (9, 11), (9, 13), (9, 17), (10, 16), (10, 17), (11, 14), (11, 15), (12, 16), (12, 17), (14, 17)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 0) (col 8) (col v)
  have e0 : c 0 ≠ c 4 := perm_ne he2 he0
  have e1 : c 0 ≠ c 5 := perm_ne he2 he1
  have e3 : c 0 ≠ c 13 := perm_ne he2 he3
  have e4 : c 0 ≠ c 17 := perm_ne he2 he4
  have e5 : c 1 ≠ c 2 := perm_ne he2 he5
  have e6 : c 1 ≠ c 5 := perm_ne he2 he6
  have e7 : c 1 ≠ c 13 := perm_ne he2 he7
  have e8 : c 1 ≠ c 15 := perm_ne he2 he8
  have e9 : c 2 ≠ c 6 := perm_ne he2 he9
  have e10 : c 2 ≠ c 7 := perm_ne he2 he10
  have e11 : c 2 ≠ c 16 := perm_ne he2 he11
  have e12 : c 3 ≠ c 5 := perm_ne he2 he12
  have e13 : c 3 ≠ c 6 := perm_ne he2 he13
  have e14 : c 3 ≠ c 15 := perm_ne he2 he14
  have e15 : c 3 ≠ c 16 := perm_ne he2 he15
  have e16 : c 4 ≠ c 8 := perm_ne he2 he16
  have e17 : c 5 ≠ c 12 := perm_ne he2 he17
  have e18 : c 6 ≠ c 11 := perm_ne he2 he18
  have e19 : c 6 ≠ c 13 := perm_ne he2 he19
  have e20 : c 7 ≠ c 10 := perm_ne he2 he20
  have e21 : c 7 ≠ c 14 := perm_ne he2 he21
  have e22 : c 7 ≠ c 15 := perm_ne he2 he22
  have e23 : c 9 ≠ c 11 := perm_ne he2 he23
  have e24 : c 9 ≠ c 13 := perm_ne he2 he24
  have e25 : c 9 ≠ c 17 := perm_ne he2 he25
  have e26 : c 10 ≠ c 16 := perm_ne he2 he26
  have e27 : c 10 ≠ c 17 := perm_ne he2 he27
  have e28 : c 11 ≠ c 14 := perm_ne he2 he28
  have e29 : c 11 ≠ c 15 := perm_ne he2 he29
  have e30 : c 12 ≠ c 16 := perm_ne he2 he30
  have e31 : c 12 ≠ c 17 := perm_ne he2 he31
  have e32 : c 14 ≠ c 17 := perm_ne he2 he32
  have h0 : c 0 = 0 := perm_a _ _
  have h8 : c 8 = 1 := perm_b he2
  exact (
let h4:=f2 (L e0 h0) (R e16 h8);
s12 (L e4 h0) (fun h17=>s12 (L e1 h0) (fun h5=>s12 (L e3 h0) (fun h13=>s02 (R e12 h5) (fun h3=>let h6:=f2 (L e13 h3) (R e19 h13);
s02 (R e6 h5) (fun h1=>let h2:=f1 (L e5 h1) (R e9 h6);
let h16:=f2 (L e15 h3) (L e11 h2);
let h10:=f0 (R e27 h17) (R e26 h16);
let h12:=f0 (L e17 h5) (R e30 h16);
let h7:=f2 (R e20 h10) (L e10 h2);
let h14:=f0 (R e32 h17) (L e21 h7);
let h15:=f1 (L e8 h1) (L e22 h7);
B (R e28 h14) (R e29 h15) (L e18 h6)) (fun h1=>let h15:=f1 (L e14 h3) (L e8 h1);
let h11:=f0 (R e29 h15) (L e18 h6);
let h14:=f2 (L e28 h11) (R e32 h17);
let h7:=f0 (R e22 h15) (R e21 h14);
let h9:=f2 (R e23 h11) (R e24 h13);
let h10:=f2 (L e20 h7) (R e27 h17);
let h16:=f1 (L e15 h3) (L e26 h10);
B (R e10 h7) (R e11 h16) (L e5 h1))) (fun h3=>let h6:=f0 (R e19 h13) (L e13 h3);
s02 (R e6 h5) (fun h1=>let h15:=f1 (L e8 h1) (L e14 h3);
let h11:=f2 (L e18 h6) (R e29 h15);
let h14:=f0 (R e32 h17) (L e28 h11);
let h7:=f2 (R e21 h14) (R e22 h15);
let h9:=f0 (R e24 h13) (R e23 h11);
let h10:=f0 (R e27 h17) (L e20 h7);
let h16:=f1 (L e26 h10) (L e15 h3);
B (L e5 h1) (R e11 h16) (R e10 h7)) (fun h1=>let h2:=f1 (R e9 h6) (L e5 h1);
let h16:=f0 (L e11 h2) (L e15 h3);
let h10:=f2 (R e26 h16) (R e27 h17);
let h12:=f2 (R e30 h16) (L e17 h5);
let h7:=f0 (L e10 h2) (R e20 h10);
let h14:=f2 (L e21 h7) (R e32 h17);
let h15:=f1 (L e22 h7) (L e8 h1);
B (L e18 h6) (R e29 h15) (R e28 h14)))) (fun h13=>let h1:=f0 (R e6 h5) (R e7 h13);
let h9:=f0 (R e25 h17) (R e24 h13);
s02 (R e12 h5) (fun h3=>let h6:=f1 (L e13 h3) (R e19 h13);
let h11:=f2 (L e23 h9) (L e18 h6);
let h14:=f0 (R e32 h17) (L e28 h11);
let h15:=f1 (L e8 h1) (L e29 h11);
let h2:=f2 (L e5 h1) (R e9 h6);
B (R e21 h14) (R e22 h15) (L e10 h2)) (fun h3=>let h15:=f1 (L e8 h1) (L e14 h3);
let h11:=f2 (L e23 h9) (R e29 h15);
let h14:=f0 (R e32 h17) (L e28 h11);
let h7:=f2 (R e21 h14) (R e22 h15);
let h10:=f0 (R e27 h17) (L e20 h7);
let h16:=f1 (L e26 h10) (L e15 h3);
B (L e5 h1) (R e11 h16) (R e10 h7)))) (fun h5=>let h12:=f0 (R e31 h17) (L e17 h5);
s01 (R e6 h5) (fun h1=>s12 (L e5 h1) (fun h2=>let h16:=f2 (L e30 h12) (L e11 h2);
let h10:=f0 (R e27 h17) (R e26 h16);
let h7:=f2 (R e20 h10) (L e10 h2);
let h14:=f0 (R e32 h17) (L e21 h7);
let h15:=f1 (L e8 h1) (L e22 h7);
let h3:=f0 (R e14 h15) (R e12 h5);
let h6:=f2 (L e13 h3) (L e9 h2);
B (R e28 h14) (R e29 h15) (L e18 h6)) (fun h2=>let h16:=f1 (L e30 h12) (L e11 h2);
let h3:=f0 (R e15 h16) (R e12 h5);
let h6:=f1 (L e13 h3) (L e9 h2);
let h13:=f2 (L e3 h0) (L e19 h6);
let h9:=f0 (R e25 h17) (R e24 h13);
let h11:=f2 (L e23 h9) (L e18 h6);
let h14:=f0 (R e32 h17) (L e28 h11);
let h15:=f1 (L e8 h1) (L e29 h11);
B (R e21 h14) (R e22 h15) (L e10 h2))) (fun h1=>let h13:=f2 (L e3 h0) (L e7 h1);
let h9:=f0 (R e25 h17) (R e24 h13);
s02 (L e5 h1) (fun h2=>let h6:=f1 (L e9 h2) (R e19 h13);
let h11:=f2 (L e23 h9) (L e18 h6);
let h14:=f0 (R e32 h17) (L e28 h11);
let h15:=f0 (L e8 h1) (L e29 h11);
B (R e14 h15) (R e13 h6) (R e12 h5)) (fun h2=>let h16:=f1 (L e30 h12) (L e11 h2);
let h3:=f0 (R e15 h16) (R e12 h5);
let h6:=f1 (L e13 h3) (L e9 h2);
let h11:=f2 (L e23 h9) (L e18 h6);
let h14:=f0 (R e32 h17) (L e28 h11);
B (L e14 h3) (L e8 h1) (L e29 h11))))) (fun h17=>s12 (L e1 h0) (fun h5=>let h12:=f0 (L e17 h5) (R e31 h17);
s02 (R e6 h5) (fun h1=>s12 (L e5 h1) (fun h2=>let h16:=f2 (L e30 h12) (L e11 h2);
let h3:=f0 (R e12 h5) (R e15 h16);
let h6:=f2 (L e13 h3) (L e9 h2);
let h13:=f1 (L e3 h0) (L e19 h6);
let h9:=f0 (R e24 h13) (R e25 h17);
let h11:=f1 (L e23 h9) (L e18 h6);
let h14:=f0 (L e28 h11) (R e32 h17);
let h15:=f2 (L e8 h1) (L e29 h11);
B (R e21 h14) (L e10 h2) (R e22 h15)) (fun h2=>let h16:=f1 (L e30 h12) (L e11 h2);
let h10:=f0 (R e26 h16) (R e27 h17);
let h7:=f1 (R e20 h10) (L e10 h2);
let h14:=f0 (L e21 h7) (R e32 h17);
let h15:=f2 (L e8 h1) (L e22 h7);
let h3:=f0 (R e12 h5) (R e14 h15);
let h6:=f1 (L e13 h3) (L e9 h2);
B (R e28 h14) (L e18 h6) (R e29 h15))) (fun h1=>let h13:=f1 (L e3 h0) (L e7 h1);
let h9:=f0 (R e24 h13) (R e25 h17);
s01 (L e5 h1) (fun h2=>let h6:=f2 (L e9 h2) (R e19 h13);
let h11:=f1 (L e23 h9) (L e18 h6);
let h14:=f0 (L e28 h11) (R e32 h17);
let h15:=f0 (L e29 h11) (L e8 h1);
B (R e14 h15) (R e12 h5) (R e13 h6)) (fun h2=>let h16:=f2 (L e30 h12) (L e11 h2);
let h3:=f0 (R e12 h5) (R e15 h16);
let h6:=f2 (L e13 h3) (L e9 h2);
let h11:=f1 (L e23 h9) (L e18 h6);
let h14:=f0 (L e28 h11) (R e32 h17);
B (L e14 h3) (L e29 h11) (L e8 h1)))) (fun h5=>s12 (L e3 h0) (fun h13=>let h1:=f0 (R e7 h13) (R e6 h5);
let h9:=f0 (R e24 h13) (R e25 h17);
s01 (R e12 h5) (fun h3=>let h6:=f2 (L e13 h3) (R e19 h13);
let h11:=f1 (L e23 h9) (L e18 h6);
let h14:=f0 (L e28 h11) (R e32 h17);
let h15:=f2 (L e8 h1) (L e29 h11);
let h2:=f1 (L e5 h1) (R e9 h6);
B (R e21 h14) (L e10 h2) (R e22 h15)) (fun h3=>let h15:=f2 (L e8 h1) (L e14 h3);
let h11:=f1 (L e23 h9) (R e29 h15);
let h14:=f0 (L e28 h11) (R e32 h17);
let h7:=f1 (R e21 h14) (R e22 h15);
let h10:=f0 (L e20 h7) (R e27 h17);
let h16:=f2 (L e26 h10) (L e15 h3);
B (L e5 h1) (R e10 h7) (R e11 h16))) (fun h13=>s01 (R e12 h5) (fun h3=>let h6:=f1 (L e13 h3) (R e19 h13);
s01 (R e6 h5) (fun h1=>let h2:=f2 (L e5 h1) (R e9 h6);
let h16:=f1 (L e15 h3) (L e11 h2);
let h10:=f0 (R e26 h16) (R e27 h17);
let h12:=f0 (R e30 h16) (L e17 h5);
let h7:=f1 (R e20 h10) (L e10 h2);
let h14:=f0 (L e21 h7) (R e32 h17);
let h15:=f2 (L e8 h1) (L e22 h7);
B (R e28 h14) (L e18 h6) (R e29 h15)) (fun h1=>let h15:=f2 (L e14 h3) (L e8 h1);
let h11:=f0 (L e18 h6) (R e29 h15);
let h14:=f1 (L e28 h11) (R e32 h17);
let h7:=f0 (R e21 h14) (R e22 h15);
let h9:=f1 (R e23 h11) (R e24 h13);
let h10:=f1 (L e20 h7) (R e27 h17);
let h16:=f2 (L e15 h3) (L e26 h10);
B (R e10 h7) (L e5 h1) (R e11 h16))) (fun h3=>let h6:=f0 (L e13 h3) (R e19 h13);
s01 (R e6 h5) (fun h1=>let h15:=f2 (L e8 h1) (L e14 h3);
let h11:=f1 (L e18 h6) (R e29 h15);
let h14:=f0 (L e28 h11) (R e32 h17);
let h7:=f1 (R e21 h14) (R e22 h15);
let h9:=f0 (R e23 h11) (R e24 h13);
let h10:=f0 (L e20 h7) (R e27 h17);
let h16:=f2 (L e26 h10) (L e15 h3);
B (L e5 h1) (R e10 h7) (R e11 h16)) (fun h1=>let h2:=f2 (R e9 h6) (L e5 h1);
let h16:=f0 (L e15 h3) (L e11 h2);
let h10:=f1 (R e26 h16) (R e27 h17);
let h12:=f1 (R e30 h16) (L e17 h5);
let h7:=f0 (R e20 h10) (L e10 h2);
let h14:=f1 (L e21 h7) (R e32 h17);
let h15:=f2 (L e22 h7) (L e8 h1);
B (L e18 h6) (R e28 h14) (R e29 h15))))))
  )
