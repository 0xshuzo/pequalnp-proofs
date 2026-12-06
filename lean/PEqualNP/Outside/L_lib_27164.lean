theorem PEqualNP.Outside.L_lib_27164 : (∀ (E : List (Nat × Nat)),
  E = [(0, 4), (0, 7), (0, 15), (1, 8), (1, 15), (1, 16), (2, 7), (2, 15), (2, 16), (3, 11), (3, 15), (3, 17), (4, 8), (4, 9), (4, 16), (5, 8), (5, 14), (5, 15), (6, 9), (6, 11), (6, 13), (7, 8), (7, 14), (9, 14), (10, 11), (10, 12), (10, 13), (11, 13), (12, 13), (12, 15), (12, 17), (13, 17), (14, 16)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 12) (col 13) (col v)
  have e0 : c 0 ≠ c 4 := perm_ne he28 he0
  have e1 : c 0 ≠ c 7 := perm_ne he28 he1
  have e2 : c 0 ≠ c 15 := perm_ne he28 he2
  have e3 : c 1 ≠ c 8 := perm_ne he28 he3
  have e4 : c 1 ≠ c 15 := perm_ne he28 he4
  have e5 : c 1 ≠ c 16 := perm_ne he28 he5
  have e6 : c 2 ≠ c 7 := perm_ne he28 he6
  have e7 : c 2 ≠ c 15 := perm_ne he28 he7
  have e8 : c 2 ≠ c 16 := perm_ne he28 he8
  have e9 : c 3 ≠ c 11 := perm_ne he28 he9
  have e10 : c 3 ≠ c 15 := perm_ne he28 he10
  have e11 : c 3 ≠ c 17 := perm_ne he28 he11
  have e12 : c 4 ≠ c 8 := perm_ne he28 he12
  have e13 : c 4 ≠ c 9 := perm_ne he28 he13
  have e14 : c 4 ≠ c 16 := perm_ne he28 he14
  have e15 : c 5 ≠ c 8 := perm_ne he28 he15
  have e16 : c 5 ≠ c 14 := perm_ne he28 he16
  have e17 : c 5 ≠ c 15 := perm_ne he28 he17
  have e18 : c 6 ≠ c 9 := perm_ne he28 he18
  have e19 : c 6 ≠ c 11 := perm_ne he28 he19
  have e20 : c 6 ≠ c 13 := perm_ne he28 he20
  have e21 : c 7 ≠ c 8 := perm_ne he28 he21
  have e22 : c 7 ≠ c 14 := perm_ne he28 he22
  have e23 : c 9 ≠ c 14 := perm_ne he28 he23
  have e24 : c 10 ≠ c 11 := perm_ne he28 he24
  have e25 : c 10 ≠ c 12 := perm_ne he28 he25
  have e26 : c 10 ≠ c 13 := perm_ne he28 he26
  have e27 : c 11 ≠ c 13 := perm_ne he28 he27
  have e29 : c 12 ≠ c 15 := perm_ne he28 he29
  have e30 : c 12 ≠ c 17 := perm_ne he28 he30
  have e31 : c 13 ≠ c 17 := perm_ne he28 he31
  have e32 : c 14 ≠ c 16 := perm_ne he28 he32
  have h12 : c 12 = 0 := perm_a _ _
  have h13 : c 13 = 1 := perm_b he28
  exact (
let h10:=f2 (R e25 h12) (R e26 h13);
let h11:=f0 (R e27 h13) (L e24 h10);
let h17:=f2 (L e30 h12) (L e31 h13);
let h3:=f1 (R e9 h11) (R e11 h17);
let h6:=f2 (R e19 h11) (R e20 h13);
let h15:=f2 (L e29 h12) (L e10 h3);
s01 (R e2 h15) (fun h0=>s12 (L e0 h0) (fun h4=>let h9:=f0 (L e13 h4) (L e18 h6);
s12 (L e1 h0) (fun h7=>let h2:=f0 (R e6 h7) (R e7 h15);
let h14:=f2 (L e23 h9) (L e22 h7);
B (L e8 h2) (L e14 h4) (L e32 h14)) (fun h7=>let h8:=f0 (L e12 h4) (L e21 h7);
let h14:=f1 (L e23 h9) (L e22 h7);
let h1:=f1 (R e3 h8) (R e4 h15);
B (R e15 h8) (R e16 h14) (R e17 h15))) (fun h4=>s01 (L e12 h4) (fun h8=>let h1:=f1 (R e3 h8) (R e4 h15);
let h5:=f1 (R e15 h8) (R e17 h15);
let h16:=f0 (L e5 h1) (L e14 h4);
let h2:=f1 (R e8 h16) (R e7 h15);
let h7:=f2 (L e1 h0) (L e6 h2);
B (R e32 h16) (L e16 h5) (L e22 h7)) (fun h8=>let h1:=f0 (R e3 h8) (R e4 h15);
let h5:=f0 (R e15 h8) (R e17 h15);
let h7:=f2 (L e1 h0) (R e21 h8);
let h14:=f1 (L e16 h5) (L e22 h7);
B (L e5 h1) (L e32 h14) (L e14 h4)))) (fun h0=>s02 (L e0 h0) (fun h4=>let h9:=f1 (L e13 h4) (L e18 h6);
s02 (L e1 h0) (fun h7=>let h2:=f1 (R e6 h7) (R e7 h15);
let h14:=f2 (L e22 h7) (L e23 h9);
B (L e14 h4) (L e8 h2) (L e32 h14)) (fun h7=>let h8:=f1 (L e12 h4) (L e21 h7);
let h14:=f0 (L e23 h9) (L e22 h7);
let h1:=f0 (R e3 h8) (R e4 h15);
B (R e16 h14) (R e15 h8) (R e17 h15))) (fun h4=>s01 (L e12 h4) (fun h8=>let h1:=f1 (R e3 h8) (R e4 h15);
let h5:=f1 (R e15 h8) (R e17 h15);
let h7:=f2 (R e21 h8) (L e1 h0);
let h14:=f0 (L e16 h5) (L e22 h7);
B (L e32 h14) (L e5 h1) (L e14 h4)) (fun h8=>let h1:=f0 (R e3 h8) (R e4 h15);
let h5:=f0 (R e15 h8) (R e17 h15);
let h16:=f1 (L e5 h1) (L e14 h4);
let h2:=f0 (R e8 h16) (R e7 h15);
let h7:=f2 (L e6 h2) (L e1 h0);
B (L e16 h5) (R e32 h16) (L e22 h7))))
  )
