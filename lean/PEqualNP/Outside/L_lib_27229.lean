theorem PEqualNP.Outside.L_lib_27229 : (∀ (E : List (Nat × Nat)),
  E = [(0, 1), (0, 3), (0, 16), (0, 17), (0, 18), (1, 2), (1, 3), (1, 8), (2, 9), (2, 10), (2, 11), (2, 16), (3, 9), (3, 20), (4, 5), (4, 6), (4, 10), (4, 15), (5, 19), (5, 21), (6, 10), (6, 20), (7, 9), (7, 10), (7, 13), (7, 19), (8, 14), (8, 18), (8, 20), (9, 14), (9, 18), (10, 13), (10, 21), (11, 12), (11, 13), (11, 20), (12, 13), (12, 15), (12, 19), (13, 19), (14, 16), (14, 17), (15, 21), (17, 19), (17, 20), (20, 21)] →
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
  have ⟨he14, h⟩ := mem_step h
  have ⟨he15, h⟩ := mem_step h
  have ⟨he16, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he18, h⟩ := mem_step h
  have ⟨he19, h⟩ := mem_step h
  have ⟨he20, h⟩ := mem_step h
  have ⟨he21, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he23, h⟩ := mem_step h
  have ⟨he24, h⟩ := mem_step h
  have ⟨he25, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he31, h⟩ := mem_step h
  have ⟨he32, h⟩ := mem_step h
  have ⟨he33, h⟩ := mem_step h
  have ⟨he34, h⟩ := mem_step h
  have ⟨he35, h⟩ := mem_step h
  have ⟨he36, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he38, h⟩ := mem_step h
  have ⟨he39, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨_, h⟩ := mem_step h
  have ⟨he43, h⟩ := mem_step h
  have ⟨he44, h⟩ := mem_step h
  have ⟨he45, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 13) (col 19) (col v)
  have e14 : c 4 ≠ c 5 := perm_ne he39 he14
  have e15 : c 4 ≠ c 6 := perm_ne he39 he15
  have e16 : c 4 ≠ c 10 := perm_ne he39 he16
  have e18 : c 5 ≠ c 19 := perm_ne he39 he18
  have e19 : c 5 ≠ c 21 := perm_ne he39 he19
  have e20 : c 6 ≠ c 10 := perm_ne he39 he20
  have e21 : c 6 ≠ c 20 := perm_ne he39 he21
  have e23 : c 7 ≠ c 10 := perm_ne he39 he23
  have e24 : c 7 ≠ c 13 := perm_ne he39 he24
  have e25 : c 7 ≠ c 19 := perm_ne he39 he25
  have e31 : c 10 ≠ c 13 := perm_ne he39 he31
  have e32 : c 10 ≠ c 21 := perm_ne he39 he32
  have e33 : c 11 ≠ c 12 := perm_ne he39 he33
  have e34 : c 11 ≠ c 13 := perm_ne he39 he34
  have e35 : c 11 ≠ c 20 := perm_ne he39 he35
  have e36 : c 12 ≠ c 13 := perm_ne he39 he36
  have e38 : c 12 ≠ c 19 := perm_ne he39 he38
  have e43 : c 17 ≠ c 19 := perm_ne he39 he43
  have e44 : c 17 ≠ c 20 := perm_ne he39 he44
  have e45 : c 20 ≠ c 21 := perm_ne he39 he45
  have h13 : c 13 = 0 := perm_a _ _
  have h19 : c 19 = 1 := perm_b he39
  exact (
let h7:=f2 (R e24 h13) (R e25 h19);
let h10:=f1 (R e31 h13) (L e23 h7);
let h12:=f2 (R e36 h13) (R e38 h19);
let h11:=f1 (R e34 h13) (R e33 h12);
s02 (L e35 h11) (fun h20=>let h6:=f2 (R e21 h20) (R e20 h10);
let h17:=f2 (R e44 h20) (R e43 h19);
let h21:=f2 (L e45 h20) (L e32 h10);
let h4:=f0 (R e16 h10) (R e15 h6);
B (L e14 h4) (R e18 h19) (R e19 h21)) (fun h20=>let h6:=f0 (R e20 h10) (R e21 h20);
let h17:=f0 (R e43 h19) (R e44 h20);
let h21:=f0 (L e32 h10) (L e45 h20);
let h4:=f2 (R e15 h6) (R e16 h10);
B (R e19 h21) (R e18 h19) (L e14 h4))
  )
