theorem PEqualNP.Outside.L_lib_27115 : (∀ (E : List (Nat × Nat)),
  E = [(0, 1), (0, 6), (0, 8), (0, 9), (1, 6), (1, 10), (1, 11), (1, 12), (2, 6), (2, 7), (2, 8), (2, 10), (3, 6), (3, 8), (3, 10), (3, 11), (3, 13), (4, 7), (4, 8), (4, 11), (4, 13), (5, 7), (5, 10), (5, 13), (6, 8), (6, 9), (7, 9), (7, 10), (8, 9), (8, 10), (9, 11), (9, 12), (10, 12)] →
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
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he8, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he10, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he12, h⟩ := mem_step h
  have ⟨he13, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he24, h⟩ := mem_step h
  have ⟨he25, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he28, h⟩ := mem_step h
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
  have e0 : c 0 ≠ c 1 := perm_ne he24 he0
  have e1 : c 0 ≠ c 6 := perm_ne he24 he1
  have e2 : c 0 ≠ c 8 := perm_ne he24 he2
  have e3 : c 0 ≠ c 9 := perm_ne he24 he3
  have e4 : c 1 ≠ c 6 := perm_ne he24 he4
  have e8 : c 2 ≠ c 6 := perm_ne he24 he8
  have e10 : c 2 ≠ c 8 := perm_ne he24 he10
  have e12 : c 3 ≠ c 6 := perm_ne he24 he12
  have e13 : c 3 ≠ c 8 := perm_ne he24 he13
  have e25 : c 6 ≠ c 9 := perm_ne he24 he25
  have e28 : c 8 ≠ c 9 := perm_ne he24 he28
  have h6 : c 6 = 0 := perm_a _ _
  have h8 : c 8 = 1 := perm_b he24
  exact (
let h0:=f2 (R e1 h6) (R e2 h8);
let h1:=f1 (R e4 h6) (L e0 h0);
let h2:=f2 (R e8 h6) (R e10 h8);
let h3:=f2 (R e12 h6) (R e13 h8);
B (L e25 h6) (L e28 h8) (L e3 h0)
  )
