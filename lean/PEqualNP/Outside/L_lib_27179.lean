theorem PEqualNP.Outside.L_lib_27179 : (∀ (E : List (Nat × Nat)),
  E = [(0, 4), (0, 5), (0, 6), (0, 14), (0, 17), (1, 3), (1, 11), (1, 12), (1, 15), (2, 3), (2, 7), (2, 11), (3, 10), (4, 5), (4, 9), (4, 12), (4, 13), (4, 15), (5, 8), (5, 14), (5, 18), (6, 10), (6, 16), (7, 10), (7, 13), (8, 9), (8, 16), (9, 17), (10, 12), (11, 13), (12, 15), (13, 15), (14, 18), (16, 17), (16, 18)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 4) (col 15) (col v)
  have e0 : c 0 ≠ c 4 := perm_ne he17 he0
  have e1 : c 0 ≠ c 5 := perm_ne he17 he1
  have e2 : c 0 ≠ c 6 := perm_ne he17 he2
  have e3 : c 0 ≠ c 14 := perm_ne he17 he3
  have e4 : c 0 ≠ c 17 := perm_ne he17 he4
  have e5 : c 1 ≠ c 3 := perm_ne he17 he5
  have e6 : c 1 ≠ c 11 := perm_ne he17 he6
  have e7 : c 1 ≠ c 12 := perm_ne he17 he7
  have e8 : c 1 ≠ c 15 := perm_ne he17 he8
  have e9 : c 2 ≠ c 3 := perm_ne he17 he9
  have e10 : c 2 ≠ c 7 := perm_ne he17 he10
  have e11 : c 2 ≠ c 11 := perm_ne he17 he11
  have e12 : c 3 ≠ c 10 := perm_ne he17 he12
  have e13 : c 4 ≠ c 5 := perm_ne he17 he13
  have e14 : c 4 ≠ c 9 := perm_ne he17 he14
  have e15 : c 4 ≠ c 12 := perm_ne he17 he15
  have e16 : c 4 ≠ c 13 := perm_ne he17 he16
  have e18 : c 5 ≠ c 8 := perm_ne he17 he18
  have e19 : c 5 ≠ c 14 := perm_ne he17 he19
  have e20 : c 5 ≠ c 18 := perm_ne he17 he20
  have e21 : c 6 ≠ c 10 := perm_ne he17 he21
  have e22 : c 6 ≠ c 16 := perm_ne he17 he22
  have e23 : c 7 ≠ c 10 := perm_ne he17 he23
  have e24 : c 7 ≠ c 13 := perm_ne he17 he24
  have e25 : c 8 ≠ c 9 := perm_ne he17 he25
  have e26 : c 8 ≠ c 16 := perm_ne he17 he26
  have e27 : c 9 ≠ c 17 := perm_ne he17 he27
  have e28 : c 10 ≠ c 12 := perm_ne he17 he28
  have e29 : c 11 ≠ c 13 := perm_ne he17 he29
  have e30 : c 12 ≠ c 15 := perm_ne he17 he30
  have e31 : c 13 ≠ c 15 := perm_ne he17 he31
  have e32 : c 14 ≠ c 18 := perm_ne he17 he32
  have e33 : c 16 ≠ c 17 := perm_ne he17 he33
  have e34 : c 16 ≠ c 18 := perm_ne he17 he34
  have h4 : c 4 = 0 := perm_a _ _
  have h15 : c 15 = 1 := perm_b he17
  exact (
let h12:=f2 (L e15 h4) (R e30 h15);
let h13:=f2 (L e16 h4) (R e31 h15);
let h1:=f0 (R e8 h15) (R e7 h12);
let h11:=f1 (L e6 h1) (R e29 h13);
s01 (R e28 h12) (fun h10=>let h7:=f1 (R e23 h10) (R e24 h13);
s12 (R e0 h4) (fun h0=>let h5:=f2 (L e13 h4) (L e1 h0);
let h6:=f2 (R e21 h10) (L e2 h0);
let h14:=f0 (L e3 h0) (L e19 h5);
let h18:=f1 (L e32 h14) (L e20 h5);
let h16:=f0 (R e34 h18) (L e22 h6);
let h17:=f2 (L e33 h16) (L e4 h0);
let h8:=f1 (R e26 h16) (L e18 h5);
B (L e14 h4) (L e25 h8) (R e27 h17)) (fun h0=>let h5:=f1 (L e13 h4) (L e1 h0);
let h6:=f1 (R e21 h10) (L e2 h0);
let h14:=f0 (L e19 h5) (L e3 h0);
let h18:=f2 (L e32 h14) (L e20 h5);
let h16:=f0 (L e22 h6) (R e34 h18);
let h17:=f1 (L e33 h16) (L e4 h0);
let h8:=f2 (R e26 h16) (L e18 h5);
B (L e14 h4) (R e27 h17) (L e25 h8))) (fun h10=>let h3:=f2 (L e5 h1) (R e12 h10);
let h7:=f0 (R e23 h10) (R e24 h13);
B (R e10 h7) (R e11 h11) (R e9 h3))
  )
