theorem PEqualNP.Outside.L_lib_27173 : (∀ (E : List (Nat × Nat)),
  E = [(0, 6), (0, 7), (0, 16), (0, 18), (1, 3), (1, 5), (1, 6), (1, 17), (2, 6), (2, 9), (2, 18), (3, 5), (3, 15), (4, 12), (4, 13), (4, 15), (5, 6), (5, 17), (6, 9), (7, 10), (7, 12), (7, 14), (8, 10), (8, 11), (8, 14), (8, 16), (9, 15), (10, 11), (10, 14), (11, 12), (11, 13), (13, 16), (14, 16), (17, 18)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 1) (col 5) (col v)
  have e0 : c 0 ≠ c 6 := perm_ne he5 he0
  have e1 : c 0 ≠ c 7 := perm_ne he5 he1
  have e2 : c 0 ≠ c 16 := perm_ne he5 he2
  have e3 : c 0 ≠ c 18 := perm_ne he5 he3
  have e4 : c 1 ≠ c 3 := perm_ne he5 he4
  have e6 : c 1 ≠ c 6 := perm_ne he5 he6
  have e7 : c 1 ≠ c 17 := perm_ne he5 he7
  have e8 : c 2 ≠ c 6 := perm_ne he5 he8
  have e9 : c 2 ≠ c 9 := perm_ne he5 he9
  have e10 : c 2 ≠ c 18 := perm_ne he5 he10
  have e11 : c 3 ≠ c 5 := perm_ne he5 he11
  have e12 : c 3 ≠ c 15 := perm_ne he5 he12
  have e13 : c 4 ≠ c 12 := perm_ne he5 he13
  have e14 : c 4 ≠ c 13 := perm_ne he5 he14
  have e15 : c 4 ≠ c 15 := perm_ne he5 he15
  have e16 : c 5 ≠ c 6 := perm_ne he5 he16
  have e17 : c 5 ≠ c 17 := perm_ne he5 he17
  have e18 : c 6 ≠ c 9 := perm_ne he5 he18
  have e19 : c 7 ≠ c 10 := perm_ne he5 he19
  have e20 : c 7 ≠ c 12 := perm_ne he5 he20
  have e21 : c 7 ≠ c 14 := perm_ne he5 he21
  have e22 : c 8 ≠ c 10 := perm_ne he5 he22
  have e23 : c 8 ≠ c 11 := perm_ne he5 he23
  have e24 : c 8 ≠ c 14 := perm_ne he5 he24
  have e25 : c 8 ≠ c 16 := perm_ne he5 he25
  have e26 : c 9 ≠ c 15 := perm_ne he5 he26
  have e27 : c 10 ≠ c 11 := perm_ne he5 he27
  have e28 : c 10 ≠ c 14 := perm_ne he5 he28
  have e29 : c 11 ≠ c 12 := perm_ne he5 he29
  have e30 : c 11 ≠ c 13 := perm_ne he5 he30
  have e31 : c 13 ≠ c 16 := perm_ne he5 he31
  have e32 : c 14 ≠ c 16 := perm_ne he5 he32
  have e33 : c 17 ≠ c 18 := perm_ne he5 he33
  have h1 : c 1 = 0 := perm_a _ _
  have h5 : c 5 = 1 := perm_b he5
  exact (
let h3:=f2 (L e4 h1) (R e11 h5);
let h6:=f2 (L e6 h1) (L e16 h5);
let h17:=f2 (L e7 h1) (L e17 h5);
s01 (R e0 h6) (fun h0=>let h18:=f1 (L e3 h0) (L e33 h17);
let h2:=f0 (R e10 h18) (R e8 h6);
let h9:=f1 (L e9 h2) (L e18 h6);
let h15:=f0 (L e26 h9) (L e12 h3);
s12 (L e1 h0) (fun h7=>s02 (L e19 h7) (fun h10=>let h14:=f2 (L e28 h10) (L e21 h7);
let h16:=f1 (L e2 h0) (L e32 h14);
B (R e22 h10) (R e25 h16) (R e24 h14)) (fun h10=>let h14:=f0 (L e21 h7) (L e28 h10);
let h8:=f1 (R e24 h14) (R e22 h10);
let h11:=f0 (L e23 h8) (L e27 h10);
let h12:=f2 (L e29 h11) (L e20 h7);
let h16:=f2 (L e2 h0) (L e25 h8);
let h4:=f1 (R e15 h15) (R e13 h12);
B (L e30 h11) (L e14 h4) (R e31 h16))) (fun h7=>s01 (L e19 h7) (fun h10=>let h14:=f1 (L e28 h10) (L e21 h7);
let h16:=f2 (L e2 h0) (L e32 h14);
B (R e22 h10) (R e24 h14) (R e25 h16)) (fun h10=>let h14:=f0 (L e28 h10) (L e21 h7);
let h8:=f2 (R e24 h14) (R e22 h10);
let h11:=f0 (L e27 h10) (L e23 h8);
let h12:=f1 (L e29 h11) (L e20 h7);
let h16:=f1 (L e2 h0) (L e25 h8);
let h4:=f2 (R e15 h15) (R e13 h12);
B (L e30 h11) (R e31 h16) (L e14 h4)))) (fun h0=>let h18:=f0 (L e3 h0) (L e33 h17);
let h2:=f1 (R e10 h18) (R e8 h6);
let h9:=f0 (L e9 h2) (L e18 h6);
let h15:=f1 (L e26 h9) (L e12 h3);
s02 (L e1 h0) (fun h7=>s12 (L e19 h7) (fun h10=>let h14:=f2 (L e21 h7) (L e28 h10);
let h16:=f0 (L e2 h0) (L e32 h14);
B (R e25 h16) (R e22 h10) (R e24 h14)) (fun h10=>let h14:=f1 (L e21 h7) (L e28 h10);
let h8:=f0 (R e24 h14) (R e22 h10);
let h11:=f1 (L e23 h8) (L e27 h10);
let h12:=f2 (L e20 h7) (L e29 h11);
let h16:=f2 (L e25 h8) (L e2 h0);
let h4:=f0 (R e15 h15) (R e13 h12);
B (L e14 h4) (L e30 h11) (R e31 h16))) (fun h7=>s01 (L e19 h7) (fun h10=>let h14:=f1 (L e28 h10) (L e21 h7);
let h8:=f2 (R e22 h10) (R e24 h14);
let h11:=f1 (L e27 h10) (L e23 h8);
let h12:=f0 (L e29 h11) (L e20 h7);
let h16:=f0 (L e2 h0) (L e25 h8);
let h4:=f2 (R e13 h12) (R e15 h15);
B (R e31 h16) (L e30 h11) (L e14 h4)) (fun h10=>let h14:=f0 (L e28 h10) (L e21 h7);
let h16:=f2 (L e32 h14) (L e2 h0);
B (R e24 h14) (R e22 h10) (R e25 h16))))
  )
