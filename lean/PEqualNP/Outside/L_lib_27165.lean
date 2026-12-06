theorem PEqualNP.Outside.L_lib_27165 : (∀ (E : List (Nat × Nat)),
  E = [(0, 3), (0, 8), (0, 11), (0, 13), (1, 6), (1, 9), (1, 16), (2, 4), (2, 5), (2, 7), (2, 8), (3, 8), (3, 11), (3, 15), (3, 17), (4, 10), (4, 13), (5, 6), (5, 16), (6, 12), (6, 17), (7, 10), (7, 11), (8, 13), (9, 12), (9, 15), (10, 14), (11, 14), (12, 15), (12, 17), (13, 14), (15, 16), (15, 17)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 15) (col 17) (col v)
  have e0 : c 0 ≠ c 3 := perm_ne he32 he0
  have e1 : c 0 ≠ c 8 := perm_ne he32 he1
  have e2 : c 0 ≠ c 11 := perm_ne he32 he2
  have e3 : c 0 ≠ c 13 := perm_ne he32 he3
  have e4 : c 1 ≠ c 6 := perm_ne he32 he4
  have e5 : c 1 ≠ c 9 := perm_ne he32 he5
  have e6 : c 1 ≠ c 16 := perm_ne he32 he6
  have e7 : c 2 ≠ c 4 := perm_ne he32 he7
  have e8 : c 2 ≠ c 5 := perm_ne he32 he8
  have e9 : c 2 ≠ c 7 := perm_ne he32 he9
  have e10 : c 2 ≠ c 8 := perm_ne he32 he10
  have e11 : c 3 ≠ c 8 := perm_ne he32 he11
  have e12 : c 3 ≠ c 11 := perm_ne he32 he12
  have e13 : c 3 ≠ c 15 := perm_ne he32 he13
  have e14 : c 3 ≠ c 17 := perm_ne he32 he14
  have e15 : c 4 ≠ c 10 := perm_ne he32 he15
  have e16 : c 4 ≠ c 13 := perm_ne he32 he16
  have e17 : c 5 ≠ c 6 := perm_ne he32 he17
  have e18 : c 5 ≠ c 16 := perm_ne he32 he18
  have e19 : c 6 ≠ c 12 := perm_ne he32 he19
  have e20 : c 6 ≠ c 17 := perm_ne he32 he20
  have e21 : c 7 ≠ c 10 := perm_ne he32 he21
  have e22 : c 7 ≠ c 11 := perm_ne he32 he22
  have e23 : c 8 ≠ c 13 := perm_ne he32 he23
  have e24 : c 9 ≠ c 12 := perm_ne he32 he24
  have e25 : c 9 ≠ c 15 := perm_ne he32 he25
  have e26 : c 10 ≠ c 14 := perm_ne he32 he26
  have e27 : c 11 ≠ c 14 := perm_ne he32 he27
  have e28 : c 12 ≠ c 15 := perm_ne he32 he28
  have e29 : c 12 ≠ c 17 := perm_ne he32 he29
  have e30 : c 13 ≠ c 14 := perm_ne he32 he30
  have e31 : c 15 ≠ c 16 := perm_ne he32 he31
  have h15 : c 15 = 0 := perm_a _ _
  have h17 : c 17 = 1 := perm_b he32
  exact (
let h3:=f2 (R e13 h15) (R e14 h17);
let h12:=f2 (R e28 h15) (R e29 h17);
let h6:=f0 (R e20 h17) (R e19 h12);
let h9:=f1 (R e25 h15) (R e24 h12);
let h1:=f2 (R e4 h6) (R e5 h9);
let h16:=f1 (L e31 h15) (L e6 h1);
let h5:=f2 (R e17 h6) (R e18 h16);
s01 (R e0 h3) (fun h0=>let h8:=f1 (L e1 h0) (L e11 h3);
let h11:=f1 (L e2 h0) (L e12 h3);
let h13:=f2 (L e3 h0) (L e23 h8);
let h14:=f0 (L e27 h11) (L e30 h13);
let h2:=f0 (R e10 h8) (R e8 h5);
let h4:=f1 (L e7 h2) (R e16 h13);
let h7:=f2 (L e9 h2) (R e22 h11);
B (R e26 h14) (L e15 h4) (L e21 h7)) (fun h0=>let h8:=f0 (L e1 h0) (L e11 h3);
let h11:=f0 (L e2 h0) (L e12 h3);
let h13:=f2 (L e23 h8) (L e3 h0);
let h14:=f1 (L e27 h11) (L e30 h13);
let h2:=f1 (R e10 h8) (R e8 h5);
let h4:=f0 (L e7 h2) (R e16 h13);
let h7:=f2 (R e22 h11) (L e9 h2);
B (L e15 h4) (R e26 h14) (L e21 h7))
  )
