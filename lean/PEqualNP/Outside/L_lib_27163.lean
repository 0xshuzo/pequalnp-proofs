theorem PEqualNP.Outside.L_lib_27163 : (∀ (E : List (Nat × Nat)),
  E = [(0, 10), (0, 12), (0, 17), (1, 5), (1, 10), (1, 14), (2, 7), (2, 12), (2, 16), (2, 17), (3, 6), (3, 8), (4, 5), (4, 9), (4, 10), (5, 7), (5, 16), (6, 7), (6, 8), (6, 14), (6, 15), (6, 17), (7, 9), (9, 13), (9, 15), (10, 11), (10, 13), (11, 14), (11, 17), (12, 13), (12, 15), (14, 16), (15, 16)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 6) (col 8) (col v)
  have e0 : c 0 ≠ c 10 := perm_ne he18 he0
  have e1 : c 0 ≠ c 12 := perm_ne he18 he1
  have e2 : c 0 ≠ c 17 := perm_ne he18 he2
  have e3 : c 1 ≠ c 5 := perm_ne he18 he3
  have e4 : c 1 ≠ c 10 := perm_ne he18 he4
  have e5 : c 1 ≠ c 14 := perm_ne he18 he5
  have e6 : c 2 ≠ c 7 := perm_ne he18 he6
  have e7 : c 2 ≠ c 12 := perm_ne he18 he7
  have e8 : c 2 ≠ c 16 := perm_ne he18 he8
  have e9 : c 2 ≠ c 17 := perm_ne he18 he9
  have e10 : c 3 ≠ c 6 := perm_ne he18 he10
  have e11 : c 3 ≠ c 8 := perm_ne he18 he11
  have e12 : c 4 ≠ c 5 := perm_ne he18 he12
  have e13 : c 4 ≠ c 9 := perm_ne he18 he13
  have e14 : c 4 ≠ c 10 := perm_ne he18 he14
  have e15 : c 5 ≠ c 7 := perm_ne he18 he15
  have e16 : c 5 ≠ c 16 := perm_ne he18 he16
  have e17 : c 6 ≠ c 7 := perm_ne he18 he17
  have e19 : c 6 ≠ c 14 := perm_ne he18 he19
  have e20 : c 6 ≠ c 15 := perm_ne he18 he20
  have e21 : c 6 ≠ c 17 := perm_ne he18 he21
  have e22 : c 7 ≠ c 9 := perm_ne he18 he22
  have e23 : c 9 ≠ c 13 := perm_ne he18 he23
  have e24 : c 9 ≠ c 15 := perm_ne he18 he24
  have e25 : c 10 ≠ c 11 := perm_ne he18 he25
  have e26 : c 10 ≠ c 13 := perm_ne he18 he26
  have e27 : c 11 ≠ c 14 := perm_ne he18 he27
  have e28 : c 11 ≠ c 17 := perm_ne he18 he28
  have e29 : c 12 ≠ c 13 := perm_ne he18 he29
  have e30 : c 12 ≠ c 15 := perm_ne he18 he30
  have e31 : c 14 ≠ c 16 := perm_ne he18 he31
  have e32 : c 15 ≠ c 16 := perm_ne he18 he32
  have h6 : c 6 = 0 := perm_a _ _
  have h8 : c 8 = 1 := perm_b he18
  exact (
let h3:=f2 (R e10 h6) (R e11 h8);
s12 (L e17 h6) (fun h7=>s02 (R e6 h7) (fun h2=>s02 (R e15 h7) (fun h5=>s12 (L e7 h2) (fun h12=>let h15:=f2 (L e20 h6) (L e30 h12);
let h16:=f1 (L e8 h2) (L e32 h15);
let h9:=f0 (L e22 h7) (R e24 h15);
let h13:=f2 (L e23 h9) (L e29 h12);
let h14:=f2 (L e19 h6) (R e31 h16);
let h1:=f1 (R e3 h5) (R e5 h14);
let h10:=f0 (L e4 h1) (R e26 h13);
let h11:=f1 (L e25 h10) (R e27 h14);
let h17:=f2 (L e9 h2) (L e28 h11);
B (R e0 h10) (R e1 h12) (R e2 h17)) (fun h12=>let h15:=f1 (L e20 h6) (L e30 h12);
let h16:=f2 (L e8 h2) (L e32 h15);
let h14:=f1 (L e19 h6) (R e31 h16);
let h1:=f2 (R e3 h5) (R e5 h14);
s01 (L e4 h1) (fun h10=>let h0:=f1 (R e0 h10) (R e1 h12);
let h11:=f2 (L e25 h10) (R e27 h14);
let h13:=f1 (L e26 h10) (L e29 h12);
B (L e9 h2) (L e2 h0) (L e28 h11)) (fun h10=>let h0:=f0 (R e0 h10) (R e1 h12);
let h4:=f2 (R e12 h5) (R e14 h10);
let h9:=f0 (L e22 h7) (L e13 h4);
B (L e23 h9) (L e26 h10) (L e29 h12)))) (fun h5=>let h16:=f1 (L e8 h2) (L e16 h5);
let h14:=f2 (L e19 h6) (R e31 h16);
let h15:=f2 (L e20 h6) (R e32 h16);
let h9:=f0 (L e22 h7) (R e24 h15);
let h12:=f1 (L e7 h2) (R e30 h15);
let h13:=f2 (L e23 h9) (L e29 h12);
let h4:=f1 (R e13 h9) (R e12 h5);
let h10:=f0 (L e14 h4) (R e26 h13);
let h11:=f1 (L e25 h10) (R e27 h14);
let h17:=f2 (L e9 h2) (L e28 h11);
B (R e0 h10) (R e1 h12) (R e2 h17))) (fun h2=>let h17:=f1 (L e21 h6) (L e9 h2);
s02 (R e15 h7) (fun h5=>let h16:=f1 (L e16 h5) (L e8 h2);
let h14:=f2 (L e19 h6) (R e31 h16);
let h15:=f2 (L e20 h6) (R e32 h16);
let h1:=f1 (R e3 h5) (R e5 h14);
let h9:=f0 (L e22 h7) (R e24 h15);
let h11:=f0 (R e28 h17) (R e27 h14);
let h10:=f2 (R e25 h11) (L e4 h1);
let h13:=f1 (L e23 h9) (L e26 h10);
let h0:=f0 (R e2 h17) (R e0 h10);
let h4:=f1 (R e12 h5) (R e14 h10);
B (L e1 h0) (R e29 h13) (L e7 h2)) (fun h5=>s02 (L e22 h7) (fun h9=>let h4:=f1 (R e13 h9) (R e12 h5);
s02 (L e14 h4) (fun h10=>let h0:=f2 (R e0 h10) (R e2 h17);
let h1:=f1 (R e4 h10) (R e3 h5);
let h11:=f2 (L e25 h10) (R e28 h17);
B (L e19 h6) (L e5 h1) (L e27 h11)) (fun h10=>let h0:=f0 (R e2 h17) (R e0 h10);
let h11:=f0 (R e28 h17) (L e25 h10);
let h12:=f1 (L e1 h0) (L e7 h2);
B (L e23 h9) (L e29 h12) (L e26 h10))) (fun h9=>let h15:=f1 (L e20 h6) (L e24 h9);
let h16:=f0 (L e32 h15) (L e8 h2);
let h12:=f0 (R e30 h15) (L e7 h2);
let h13:=f1 (L e29 h12) (L e23 h9);
let h0:=f2 (R e1 h12) (R e2 h17);
let h10:=f0 (R e26 h13) (L e0 h0);
let h11:=f2 (L e25 h10) (R e28 h17);
let h14:=f1 (L e19 h6) (L e27 h11);
B (R e4 h10) (R e5 h14) (R e3 h5))))) (fun h7=>s01 (R e6 h7) (fun h2=>s01 (R e15 h7) (fun h5=>s12 (L e7 h2) (fun h12=>let h15:=f2 (L e20 h6) (L e30 h12);
let h16:=f1 (L e8 h2) (L e32 h15);
let h14:=f2 (L e19 h6) (R e31 h16);
let h1:=f1 (R e3 h5) (R e5 h14);
s02 (L e4 h1) (fun h10=>let h0:=f2 (R e0 h10) (R e1 h12);
let h11:=f1 (L e25 h10) (R e27 h14);
let h13:=f2 (L e26 h10) (L e29 h12);
B (L e9 h2) (L e28 h11) (L e2 h0)) (fun h10=>let h0:=f0 (R e1 h12) (R e0 h10);
let h4:=f1 (R e12 h5) (R e14 h10);
let h9:=f0 (L e13 h4) (L e22 h7);
B (L e23 h9) (L e29 h12) (L e26 h10))) (fun h12=>let h15:=f1 (L e20 h6) (L e30 h12);
let h16:=f2 (L e8 h2) (L e32 h15);
let h9:=f0 (R e24 h15) (L e22 h7);
let h13:=f1 (L e23 h9) (L e29 h12);
let h14:=f1 (L e19 h6) (R e31 h16);
let h1:=f2 (R e3 h5) (R e5 h14);
let h10:=f0 (R e26 h13) (L e4 h1);
let h11:=f2 (L e25 h10) (R e27 h14);
let h17:=f1 (L e9 h2) (L e28 h11);
B (R e0 h10) (R e2 h17) (R e1 h12))) (fun h5=>let h16:=f2 (L e8 h2) (L e16 h5);
let h14:=f1 (L e19 h6) (R e31 h16);
let h15:=f1 (L e20 h6) (R e32 h16);
let h9:=f0 (R e24 h15) (L e22 h7);
let h12:=f2 (L e7 h2) (R e30 h15);
let h13:=f1 (L e23 h9) (L e29 h12);
let h4:=f2 (R e13 h9) (R e12 h5);
let h10:=f0 (R e26 h13) (L e14 h4);
let h11:=f2 (L e25 h10) (R e27 h14);
let h17:=f1 (L e9 h2) (L e28 h11);
B (R e0 h10) (R e2 h17) (R e1 h12))) (fun h2=>let h17:=f2 (L e21 h6) (L e9 h2);
s01 (R e15 h7) (fun h5=>let h16:=f2 (L e16 h5) (L e8 h2);
let h14:=f1 (L e19 h6) (R e31 h16);
let h15:=f1 (L e20 h6) (R e32 h16);
let h1:=f2 (R e3 h5) (R e5 h14);
let h9:=f0 (R e24 h15) (L e22 h7);
let h11:=f0 (R e27 h14) (R e28 h17);
let h10:=f1 (R e25 h11) (L e4 h1);
let h13:=f2 (L e23 h9) (L e26 h10);
let h0:=f0 (R e0 h10) (R e2 h17);
let h4:=f2 (R e12 h5) (R e14 h10);
B (L e1 h0) (L e7 h2) (R e29 h13)) (fun h5=>s01 (L e22 h7) (fun h9=>let h4:=f2 (R e13 h9) (R e12 h5);
s01 (L e14 h4) (fun h10=>let h0:=f1 (R e0 h10) (R e2 h17);
let h1:=f2 (R e4 h10) (R e3 h5);
let h11:=f1 (L e25 h10) (R e28 h17);
B (L e19 h6) (L e27 h11) (L e5 h1)) (fun h10=>let h0:=f0 (R e0 h10) (R e2 h17);
let h11:=f0 (L e25 h10) (R e28 h17);
let h12:=f2 (L e1 h0) (L e7 h2);
B (L e23 h9) (L e26 h10) (L e29 h12))) (fun h9=>let h15:=f2 (L e20 h6) (L e24 h9);
let h16:=f0 (L e8 h2) (L e32 h15);
let h12:=f0 (L e7 h2) (R e30 h15);
let h13:=f2 (L e29 h12) (L e23 h9);
let h0:=f1 (R e1 h12) (R e2 h17);
let h10:=f0 (L e0 h0) (R e26 h13);
let h11:=f1 (L e25 h10) (R e28 h17);
let h14:=f2 (L e19 h6) (L e27 h11);
B (R e4 h10) (R e3 h5) (R e5 h14)))))
  )
