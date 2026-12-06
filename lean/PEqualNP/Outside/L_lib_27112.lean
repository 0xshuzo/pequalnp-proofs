theorem PEqualNP.Outside.L_lib_27112 : (∀ (E : List (Nat × Nat)),
  E = [(0, 5), (0, 11), (0, 12), (1, 4), (1, 7), (1, 13), (2, 4), (2, 8), (2, 9), (2, 11), (3, 4), (3, 6), (3, 7), (3, 9), (4, 6), (4, 9), (5, 6), (5, 7), (5, 13), (6, 11), (7, 8), (7, 9), (8, 10), (8, 13), (10, 11), (10, 12), (12, 13)] →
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
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 4) (col 9) (col v)
  have e0 : c 0 ≠ c 5 := perm_ne he15 he0
  have e1 : c 0 ≠ c 11 := perm_ne he15 he1
  have e2 : c 0 ≠ c 12 := perm_ne he15 he2
  have e6 : c 2 ≠ c 4 := perm_ne he15 he6
  have e7 : c 2 ≠ c 8 := perm_ne he15 he7
  have e8 : c 2 ≠ c 9 := perm_ne he15 he8
  have e9 : c 2 ≠ c 11 := perm_ne he15 he9
  have e10 : c 3 ≠ c 4 := perm_ne he15 he10
  have e11 : c 3 ≠ c 6 := perm_ne he15 he11
  have e12 : c 3 ≠ c 7 := perm_ne he15 he12
  have e13 : c 3 ≠ c 9 := perm_ne he15 he13
  have e14 : c 4 ≠ c 6 := perm_ne he15 he14
  have e16 : c 5 ≠ c 6 := perm_ne he15 he16
  have e17 : c 5 ≠ c 7 := perm_ne he15 he17
  have e18 : c 5 ≠ c 13 := perm_ne he15 he18
  have e19 : c 6 ≠ c 11 := perm_ne he15 he19
  have e20 : c 7 ≠ c 8 := perm_ne he15 he20
  have e21 : c 7 ≠ c 9 := perm_ne he15 he21
  have e22 : c 8 ≠ c 10 := perm_ne he15 he22
  have e23 : c 8 ≠ c 13 := perm_ne he15 he23
  have e24 : c 10 ≠ c 11 := perm_ne he15 he24
  have e25 : c 10 ≠ c 12 := perm_ne he15 he25
  have e26 : c 12 ≠ c 13 := perm_ne he15 he26
  have h4 : c 4 = 0 := perm_a _ _
  have h9 : c 9 = 1 := perm_b he15
  exact (
let h2:=f2 (R e6 h4) (R e8 h9);
let h3:=f2 (R e10 h4) (R e13 h9);
let h6:=f1 (L e14 h4) (L e11 h3);
let h7:=f0 (R e21 h9) (L e12 h3);
let h8:=f1 (L e20 h7) (L e7 h2);
let h11:=f0 (L e19 h6) (L e9 h2);
let h5:=f2 (R e17 h7) (R e16 h6);
let h10:=f2 (R e24 h11) (L e22 h8);
let h13:=f0 (L e23 h8) (L e18 h5);
let h0:=f1 (R e1 h11) (R e0 h5);
B (R e26 h13) (L e2 h0) (L e25 h10)
  )
