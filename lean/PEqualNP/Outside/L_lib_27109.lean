theorem PEqualNP.Outside.L_lib_27109 : (∀ (E : List (Nat × Nat)),
  E = [(0, 1), (0, 5), (0, 8), (1, 7), (1, 11), (2, 4), (2, 6), (2, 7), (3, 7), (3, 9), (3, 13), (4, 5), (4, 12), (4, 13), (5, 8), (5, 12), (6, 7), (6, 10), (7, 9), (7, 10), (7, 13), (8, 11), (8, 12), (9, 10), (11, 12)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 7) (col 10) (col v)
  have e0 : c 0 ≠ c 1 := perm_ne he19 he0
  have e1 : c 0 ≠ c 5 := perm_ne he19 he1
  have e2 : c 0 ≠ c 8 := perm_ne he19 he2
  have e3 : c 1 ≠ c 7 := perm_ne he19 he3
  have e4 : c 1 ≠ c 11 := perm_ne he19 he4
  have e5 : c 2 ≠ c 4 := perm_ne he19 he5
  have e6 : c 2 ≠ c 6 := perm_ne he19 he6
  have e7 : c 2 ≠ c 7 := perm_ne he19 he7
  have e8 : c 3 ≠ c 7 := perm_ne he19 he8
  have e9 : c 3 ≠ c 9 := perm_ne he19 he9
  have e10 : c 3 ≠ c 13 := perm_ne he19 he10
  have e11 : c 4 ≠ c 5 := perm_ne he19 he11
  have e12 : c 4 ≠ c 12 := perm_ne he19 he12
  have e13 : c 4 ≠ c 13 := perm_ne he19 he13
  have e14 : c 5 ≠ c 8 := perm_ne he19 he14
  have e15 : c 5 ≠ c 12 := perm_ne he19 he15
  have e16 : c 6 ≠ c 7 := perm_ne he19 he16
  have e17 : c 6 ≠ c 10 := perm_ne he19 he17
  have e18 : c 7 ≠ c 9 := perm_ne he19 he18
  have e20 : c 7 ≠ c 13 := perm_ne he19 he20
  have e21 : c 8 ≠ c 11 := perm_ne he19 he21
  have e22 : c 8 ≠ c 12 := perm_ne he19 he22
  have e23 : c 9 ≠ c 10 := perm_ne he19 he23
  have e24 : c 11 ≠ c 12 := perm_ne he19 he24
  have h7 : c 7 = 0 := perm_a _ _
  have h10 : c 10 = 1 := perm_b he19
  exact (
let h6:=f2 (R e16 h7) (R e17 h10);
let h9:=f2 (L e18 h7) (R e23 h10);
let h2:=f1 (R e7 h7) (R e6 h6);
let h3:=f1 (R e8 h7) (R e9 h9);
let h13:=f2 (L e20 h7) (L e10 h3);
let h4:=f0 (L e5 h2) (R e13 h13);
s12 (L e11 h4) (fun h5=>let h12:=f2 (L e12 h4) (L e15 h5);
let h8:=f0 (L e14 h5) (R e22 h12);
let h11:=f1 (L e21 h8) (R e24 h12);
let h0:=f2 (R e2 h8) (R e1 h5);
B (R e3 h7) (R e4 h11) (L e0 h0)) (fun h5=>let h12:=f1 (L e12 h4) (L e15 h5);
let h8:=f0 (R e22 h12) (L e14 h5);
let h11:=f2 (L e21 h8) (R e24 h12);
let h0:=f1 (R e2 h8) (R e1 h5);
B (R e3 h7) (L e0 h0) (R e4 h11))
  )
