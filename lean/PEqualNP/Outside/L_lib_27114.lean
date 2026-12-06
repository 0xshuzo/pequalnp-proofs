theorem PEqualNP.Outside.L_lib_27114 : (∀ (E : List (Nat × Nat)),
  E = [(0, 4), (0, 5), (0, 9), (0, 11), (1, 2), (1, 4), (1, 9), (1, 10), (1, 13), (2, 3), (2, 5), (2, 9), (3, 6), (3, 9), (3, 11), (4, 6), (4, 12), (5, 8), (6, 10), (6, 13), (7, 9), (7, 12), (7, 13), (8, 9), (8, 10), (9, 10), (9, 12), (10, 12), (11, 12), (11, 13)] →
  ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have mem_step : ∀ {a : Nat × Nat} {l : List (Nat × Nat)},
      (∀ x ∈ a :: l, col x.1 ≠ col x.2) → (col a.1 ≠ col a.2) ∧ (∀ x ∈ l, col x.1 ≠ col x.2) :=
    fun h => ⟨h _ (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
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
  have ⟨_, h⟩ := mem_step h
  have ⟨he15, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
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
  have e4 : c 1 ≠ c 2 := perm_ne he25 he4
  have e5 : c 1 ≠ c 4 := perm_ne he25 he5
  have e6 : c 1 ≠ c 9 := perm_ne he25 he6
  have e7 : c 1 ≠ c 10 := perm_ne he25 he7
  have e8 : c 1 ≠ c 13 := perm_ne he25 he8
  have e9 : c 2 ≠ c 3 := perm_ne he25 he9
  have e10 : c 2 ≠ c 5 := perm_ne he25 he10
  have e11 : c 2 ≠ c 9 := perm_ne he25 he11
  have e12 : c 3 ≠ c 6 := perm_ne he25 he12
  have e13 : c 3 ≠ c 9 := perm_ne he25 he13
  have e15 : c 4 ≠ c 6 := perm_ne he25 he15
  have e17 : c 5 ≠ c 8 := perm_ne he25 he17
  have e18 : c 6 ≠ c 10 := perm_ne he25 he18
  have e19 : c 6 ≠ c 13 := perm_ne he25 he19
  have e20 : c 7 ≠ c 9 := perm_ne he25 he20
  have e21 : c 7 ≠ c 12 := perm_ne he25 he21
  have e22 : c 7 ≠ c 13 := perm_ne he25 he22
  have e23 : c 8 ≠ c 9 := perm_ne he25 he23
  have e24 : c 8 ≠ c 10 := perm_ne he25 he24
  have e26 : c 9 ≠ c 12 := perm_ne he25 he26
  have e27 : c 10 ≠ c 12 := perm_ne he25 he27
  have h9 : c 9 = 0 := perm_a _ _
  have h10 : c 10 = 1 := perm_b he25
  exact (
let h1:=f2 (R e6 h9) (R e7 h10);
let h2:=f1 (R e11 h9) (L e4 h1);
let h3:=f2 (R e13 h9) (L e9 h2);
let h6:=f0 (R e18 h10) (L e12 h3);
let h8:=f2 (R e23 h9) (R e24 h10);
let h12:=f2 (L e26 h9) (L e27 h10);
let h13:=f1 (L e19 h6) (L e8 h1);
let h4:=f1 (R e15 h6) (L e5 h1);
let h5:=f0 (L e10 h2) (R e17 h8);
B (R e20 h9) (R e22 h13) (R e21 h12)
  )
