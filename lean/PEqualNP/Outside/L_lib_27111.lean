theorem PEqualNP.Outside.L_lib_27111 : (∀ (E : List (Nat × Nat)),
  E = [(0, 4), (0, 7), (0, 12), (1, 5), (1, 9), (1, 12), (2, 3), (2, 4), (2, 12), (3, 11), (3, 12), (4, 12), (5, 8), (5, 12), (6, 8), (6, 11), (6, 12), (7, 12), (7, 13), (8, 12), (9, 10), (9, 12), (10, 12), (10, 13), (11, 12), (12, 13)] →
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
  have e0 : c 0 ≠ c 4 := perm_ne he25 he0
  have e1 : c 0 ≠ c 7 := perm_ne he25 he1
  have e2 : c 0 ≠ c 12 := perm_ne he25 he2
  have e3 : c 1 ≠ c 5 := perm_ne he25 he3
  have e4 : c 1 ≠ c 9 := perm_ne he25 he4
  have e5 : c 1 ≠ c 12 := perm_ne he25 he5
  have e6 : c 2 ≠ c 3 := perm_ne he25 he6
  have e7 : c 2 ≠ c 4 := perm_ne he25 he7
  have e8 : c 2 ≠ c 12 := perm_ne he25 he8
  have e9 : c 3 ≠ c 11 := perm_ne he25 he9
  have e10 : c 3 ≠ c 12 := perm_ne he25 he10
  have e11 : c 4 ≠ c 12 := perm_ne he25 he11
  have e12 : c 5 ≠ c 8 := perm_ne he25 he12
  have e13 : c 5 ≠ c 12 := perm_ne he25 he13
  have e14 : c 6 ≠ c 8 := perm_ne he25 he14
  have e15 : c 6 ≠ c 11 := perm_ne he25 he15
  have e16 : c 6 ≠ c 12 := perm_ne he25 he16
  have e17 : c 7 ≠ c 12 := perm_ne he25 he17
  have e18 : c 7 ≠ c 13 := perm_ne he25 he18
  have e19 : c 8 ≠ c 12 := perm_ne he25 he19
  have e20 : c 9 ≠ c 10 := perm_ne he25 he20
  have e21 : c 9 ≠ c 12 := perm_ne he25 he21
  have e22 : c 10 ≠ c 12 := perm_ne he25 he22
  have e23 : c 10 ≠ c 13 := perm_ne he25 he23
  have e24 : c 11 ≠ c 12 := perm_ne he25 he24
  have h12 : c 12 = 0 := perm_a _ _
  have h13 : c 13 = 1 := perm_b he25
  exact (
let h7:=f2 (R e17 h12) (R e18 h13);
let h10:=f2 (R e22 h12) (R e23 h13);
let h0:=f1 (R e2 h12) (R e1 h7);
let h4:=f2 (R e11 h12) (L e0 h0);
let h9:=f1 (R e21 h12) (R e20 h10);
let h1:=f2 (R e5 h12) (R e4 h9);
let h2:=f1 (R e8 h12) (R e7 h4);
let h3:=f2 (R e10 h12) (L e6 h2);
let h5:=f1 (R e13 h12) (L e3 h1);
let h8:=f2 (R e19 h12) (L e12 h5);
let h11:=f1 (R e24 h12) (L e9 h3);
B (R e16 h12) (R e15 h11) (R e14 h8)
  )
