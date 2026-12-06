theorem PEqualNP.Outside.L_lib_27170 : (∀ (E : List (Nat × Nat)),
  E = [(0, 7), (0, 10), (0, 14), (0, 17), (1, 4), (1, 8), (1, 9), (1, 12), (1, 16), (2, 4), (2, 6), (2, 12), (2, 14), (2, 15), (3, 7), (3, 14), (3, 15), (4, 5), (4, 11), (5, 9), (5, 14), (5, 17), (6, 7), (6, 11), (6, 17), (7, 9), (7, 12), (7, 16), (8, 10), (8, 13), (8, 14), (9, 13), (10, 11), (10, 15), (10, 16), (11, 13), (11, 14), (13, 15), (13, 17)] →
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
  have ⟨he36, h⟩ := mem_step h
  have ⟨he37, h⟩ := mem_step h
  have ⟨he38, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 11) (col 14) (col v)
  have e0 : c 0 ≠ c 7 := perm_ne he36 he0
  have e1 : c 0 ≠ c 10 := perm_ne he36 he1
  have e2 : c 0 ≠ c 14 := perm_ne he36 he2
  have e3 : c 0 ≠ c 17 := perm_ne he36 he3
  have e4 : c 1 ≠ c 4 := perm_ne he36 he4
  have e5 : c 1 ≠ c 8 := perm_ne he36 he5
  have e6 : c 1 ≠ c 9 := perm_ne he36 he6
  have e7 : c 1 ≠ c 12 := perm_ne he36 he7
  have e8 : c 1 ≠ c 16 := perm_ne he36 he8
  have e9 : c 2 ≠ c 4 := perm_ne he36 he9
  have e10 : c 2 ≠ c 6 := perm_ne he36 he10
  have e11 : c 2 ≠ c 12 := perm_ne he36 he11
  have e12 : c 2 ≠ c 14 := perm_ne he36 he12
  have e13 : c 2 ≠ c 15 := perm_ne he36 he13
  have e14 : c 3 ≠ c 7 := perm_ne he36 he14
  have e15 : c 3 ≠ c 14 := perm_ne he36 he15
  have e16 : c 3 ≠ c 15 := perm_ne he36 he16
  have e17 : c 4 ≠ c 5 := perm_ne he36 he17
  have e18 : c 4 ≠ c 11 := perm_ne he36 he18
  have e19 : c 5 ≠ c 9 := perm_ne he36 he19
  have e20 : c 5 ≠ c 14 := perm_ne he36 he20
  have e21 : c 5 ≠ c 17 := perm_ne he36 he21
  have e22 : c 6 ≠ c 7 := perm_ne he36 he22
  have e23 : c 6 ≠ c 11 := perm_ne he36 he23
  have e24 : c 6 ≠ c 17 := perm_ne he36 he24
  have e25 : c 7 ≠ c 9 := perm_ne he36 he25
  have e26 : c 7 ≠ c 12 := perm_ne he36 he26
  have e27 : c 7 ≠ c 16 := perm_ne he36 he27
  have e28 : c 8 ≠ c 10 := perm_ne he36 he28
  have e29 : c 8 ≠ c 13 := perm_ne he36 he29
  have e30 : c 8 ≠ c 14 := perm_ne he36 he30
  have e31 : c 9 ≠ c 13 := perm_ne he36 he31
  have e32 : c 10 ≠ c 11 := perm_ne he36 he32
  have e33 : c 10 ≠ c 15 := perm_ne he36 he33
  have e34 : c 10 ≠ c 16 := perm_ne he36 he34
  have e35 : c 11 ≠ c 13 := perm_ne he36 he35
  have e37 : c 13 ≠ c 15 := perm_ne he36 he37
  have e38 : c 13 ≠ c 17 := perm_ne he36 he38
  have h11 : c 11 = 0 := perm_a _ _
  have h14 : c 14 = 1 := perm_b he36
  exact (
s02 (R e12 h14) (fun h2=>s12 (R e32 h11) (fun h10=>let h15:=f2 (L e13 h2) (L e33 h10);
let h3:=f0 (R e15 h14) (R e16 h15);
let h13:=f1 (L e35 h11) (R e37 h15);
s12 (L e14 h3) (fun h7=>let h6:=f2 (L e10 h2) (R e22 h7);
let h12:=f2 (L e11 h2) (L e26 h7);
let h17:=f0 (L e38 h13) (L e24 h6);
let h0:=f2 (R e3 h17) (R e0 h7);
let h5:=f2 (R e21 h17) (R e20 h14);
let h9:=f0 (L e25 h7) (L e19 h5);
let h1:=f1 (R e6 h9) (R e7 h12);
B (L e9 h2) (L e4 h1) (R e17 h5)) (fun h7=>let h0:=f0 (R e1 h10) (R e0 h7);
let h6:=f1 (L e10 h2) (R e22 h7);
let h9:=f0 (R e31 h13) (L e25 h7);
let h12:=f1 (L e11 h2) (L e26 h7);
let h16:=f0 (L e34 h10) (L e27 h7);
let h17:=f2 (L e3 h0) (L e24 h6);
let h1:=f2 (R e6 h9) (R e7 h12);
let h4:=f1 (L e9 h2) (L e4 h1);
B (R e19 h9) (L e17 h4) (R e21 h17))) (fun h10=>let h0:=f0 (R e2 h14) (R e1 h10);
let h8:=f0 (R e30 h14) (R e28 h10);
let h15:=f1 (L e13 h2) (L e33 h10);
let h13:=f2 (L e29 h8) (R e37 h15);
let h17:=f1 (L e3 h0) (L e38 h13);
let h6:=f2 (L e10 h2) (R e24 h17);
let h7:=f1 (L e0 h0) (L e22 h6);
let h9:=f0 (L e25 h7) (R e31 h13);
let h12:=f2 (L e11 h2) (L e26 h7);
let h16:=f0 (L e27 h7) (L e34 h10);
let h1:=f1 (R e5 h8) (R e7 h12);
let h4:=f2 (L e9 h2) (L e4 h1);
B (R e19 h9) (R e20 h14) (L e17 h4))) (fun h2=>let h4:=f1 (R e18 h11) (L e9 h2);
let h6:=f1 (R e23 h11) (L e10 h2);
s02 (L e22 h6) (fun h7=>let h0:=f2 (R e0 h7) (R e2 h14);
let h3:=f2 (R e14 h7) (R e15 h14);
let h10:=f1 (R e32 h11) (L e1 h0);
let h12:=f1 (L e26 h7) (L e11 h2);
let h15:=f0 (L e33 h10) (L e13 h2);
let h16:=f2 (L e27 h7) (L e34 h10);
let h17:=f0 (L e24 h6) (L e3 h0);
let h1:=f0 (R e4 h4) (R e8 h16);
let h5:=f2 (R e21 h17) (L e17 h4);
let h8:=f2 (L e5 h1) (R e28 h10);
let h9:=f1 (L e6 h1) (L e19 h5);
B (L e35 h11) (L e31 h9) (L e29 h8)) (fun h7=>let h0:=f0 (R e2 h14) (R e0 h7);
let h3:=f0 (R e15 h14) (R e14 h7);
let h15:=f1 (L e16 h3) (L e13 h2);
let h17:=f2 (L e3 h0) (L e24 h6);
let h5:=f0 (L e17 h4) (R e21 h17);
let h9:=f1 (L e19 h5) (L e25 h7);
let h10:=f2 (L e1 h0) (R e33 h15);
B (L e35 h11) (L e31 h9) (R e38 h17)))
  )
