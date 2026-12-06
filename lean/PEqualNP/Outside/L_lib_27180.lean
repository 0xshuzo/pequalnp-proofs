theorem PEqualNP.Outside.L_lib_27180 : (∀ (E : List (Nat × Nat)),
  E = [(0, 10), (0, 14), (0, 15), (0, 17), (1, 4), (1, 5), (1, 6), (1, 11), (2, 6), (2, 11), (2, 12), (2, 18), (3, 4), (3, 5), (3, 12), (3, 18), (4, 6), (4, 18), (5, 15), (5, 17), (6, 18), (7, 9), (7, 10), (7, 14), (8, 9), (8, 14), (8, 15), (8, 16), (9, 13), (10, 13), (11, 16), (11, 17), (12, 15), (12, 16), (13, 16), (13, 17)] →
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
  have ⟨he34, h⟩ := mem_step h
  have ⟨he35, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 6) (col 18) (col v)
  have e0 : c 0 ≠ c 10 := perm_ne he20 he0
  have e1 : c 0 ≠ c 14 := perm_ne he20 he1
  have e2 : c 0 ≠ c 15 := perm_ne he20 he2
  have e3 : c 0 ≠ c 17 := perm_ne he20 he3
  have e4 : c 1 ≠ c 4 := perm_ne he20 he4
  have e5 : c 1 ≠ c 5 := perm_ne he20 he5
  have e6 : c 1 ≠ c 6 := perm_ne he20 he6
  have e7 : c 1 ≠ c 11 := perm_ne he20 he7
  have e8 : c 2 ≠ c 6 := perm_ne he20 he8
  have e9 : c 2 ≠ c 11 := perm_ne he20 he9
  have e10 : c 2 ≠ c 12 := perm_ne he20 he10
  have e11 : c 2 ≠ c 18 := perm_ne he20 he11
  have e12 : c 3 ≠ c 4 := perm_ne he20 he12
  have e13 : c 3 ≠ c 5 := perm_ne he20 he13
  have e14 : c 3 ≠ c 12 := perm_ne he20 he14
  have e15 : c 3 ≠ c 18 := perm_ne he20 he15
  have e16 : c 4 ≠ c 6 := perm_ne he20 he16
  have e17 : c 4 ≠ c 18 := perm_ne he20 he17
  have e18 : c 5 ≠ c 15 := perm_ne he20 he18
  have e19 : c 5 ≠ c 17 := perm_ne he20 he19
  have e21 : c 7 ≠ c 9 := perm_ne he20 he21
  have e22 : c 7 ≠ c 10 := perm_ne he20 he22
  have e23 : c 7 ≠ c 14 := perm_ne he20 he23
  have e24 : c 8 ≠ c 9 := perm_ne he20 he24
  have e25 : c 8 ≠ c 14 := perm_ne he20 he25
  have e26 : c 8 ≠ c 15 := perm_ne he20 he26
  have e27 : c 8 ≠ c 16 := perm_ne he20 he27
  have e28 : c 9 ≠ c 13 := perm_ne he20 he28
  have e29 : c 10 ≠ c 13 := perm_ne he20 he29
  have e30 : c 11 ≠ c 16 := perm_ne he20 he30
  have e31 : c 11 ≠ c 17 := perm_ne he20 he31
  have e32 : c 12 ≠ c 15 := perm_ne he20 he32
  have e33 : c 12 ≠ c 16 := perm_ne he20 he33
  have e34 : c 13 ≠ c 16 := perm_ne he20 he34
  have e35 : c 13 ≠ c 17 := perm_ne he20 he35
  have h6 : c 6 = 0 := perm_a _ _
  have h18 : c 18 = 1 := perm_b he20
  exact (
let h2:=f2 (R e8 h6) (R e11 h18);
let h4:=f2 (R e16 h6) (R e17 h18);
let h1:=f1 (R e6 h6) (R e4 h4);
let h3:=f0 (R e15 h18) (R e12 h4);
let h5:=f2 (L e13 h3) (L e5 h1);
let h11:=f0 (L e7 h1) (L e9 h2);
let h12:=f1 (L e14 h3) (L e10 h2);
let h15:=f0 (L e32 h12) (L e18 h5);
let h16:=f2 (L e30 h11) (L e33 h12);
let h17:=f1 (L e31 h11) (L e19 h5);
let h0:=f2 (R e2 h15) (R e3 h17);
let h8:=f1 (R e26 h15) (R e27 h16);
let h13:=f0 (R e35 h17) (R e34 h16);
let h14:=f0 (L e25 h8) (L e1 h0);
let h9:=f2 (R e28 h13) (L e24 h8);
let h10:=f1 (R e29 h13) (L e0 h0);
B (R e23 h14) (R e22 h10) (R e21 h9)
  )
