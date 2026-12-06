theorem PEqualNP.Outside.L_lib_27108 : (∀ (E : List (Nat × Nat)),
  E = [(0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (0, 12), (1, 12), (1, 13), (2, 7), (2, 10), (2, 11), (3, 5), (3, 10), (3, 11), (4, 7), (4, 10), (4, 12), (5, 9), (5, 12), (6, 8), (7, 9), (9, 11), (9, 12), (12, 13)] →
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
  have ⟨he5, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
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
  have ⟨_, h⟩ := mem_step h
  have ⟨he20, h⟩ := mem_step h
  have ⟨he21, h⟩ := mem_step h
  have ⟨he22, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 0) (col 12) (col v)
  have e0 : c 0 ≠ c 3 := perm_ne he5 he0
  have e1 : c 0 ≠ c 4 := perm_ne he5 he1
  have e2 : c 0 ≠ c 5 := perm_ne he5 he2
  have e8 : c 2 ≠ c 7 := perm_ne he5 he8
  have e9 : c 2 ≠ c 10 := perm_ne he5 he9
  have e10 : c 2 ≠ c 11 := perm_ne he5 he10
  have e11 : c 3 ≠ c 5 := perm_ne he5 he11
  have e12 : c 3 ≠ c 10 := perm_ne he5 he12
  have e13 : c 3 ≠ c 11 := perm_ne he5 he13
  have e14 : c 4 ≠ c 7 := perm_ne he5 he14
  have e15 : c 4 ≠ c 10 := perm_ne he5 he15
  have e16 : c 4 ≠ c 12 := perm_ne he5 he16
  have e17 : c 5 ≠ c 9 := perm_ne he5 he17
  have e18 : c 5 ≠ c 12 := perm_ne he5 he18
  have e20 : c 7 ≠ c 9 := perm_ne he5 he20
  have e21 : c 9 ≠ c 11 := perm_ne he5 he21
  have e22 : c 9 ≠ c 12 := perm_ne he5 he22
  have h0 : c 0 = 0 := perm_a _ _
  have h12 : c 12 = 1 := perm_b he5
  exact (
let h4:=f2 (L e1 h0) (R e16 h12);
let h5:=f2 (L e2 h0) (R e18 h12);
let h9:=f0 (R e22 h12) (L e17 h5);
let h3:=f1 (L e0 h0) (R e11 h5);
let h7:=f1 (R e20 h9) (L e14 h4);
let h10:=f0 (L e12 h3) (L e15 h4);
let h11:=f2 (L e21 h9) (L e13 h3);
B (R e9 h10) (R e8 h7) (R e10 h11)
  )
