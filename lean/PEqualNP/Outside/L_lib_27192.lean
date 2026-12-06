theorem PEqualNP.Outside.L_lib_27192 : (∀ (E : List (Nat × Nat)),
  E = [(0, 9), (0, 16), (0, 18), (1, 3), (1, 8), (1, 10), (1, 15), (2, 4), (2, 5), (2, 8), (2, 10), (3, 4), (3, 5), (3, 13), (4, 12), (5, 11), (5, 16), (6, 7), (6, 14), (6, 17), (6, 19), (7, 9), (7, 18), (8, 11), (8, 13), (9, 14), (9, 15), (10, 12), (11, 12), (12, 13), (12, 16), (14, 15), (14, 19), (15, 19), (16, 17), (16, 19), (17, 18)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 14) (col 19) (col v)
  have e0 : c 0 ≠ c 9 := perm_ne he32 he0
  have e1 : c 0 ≠ c 16 := perm_ne he32 he1
  have e2 : c 0 ≠ c 18 := perm_ne he32 he2
  have e3 : c 1 ≠ c 3 := perm_ne he32 he3
  have e4 : c 1 ≠ c 8 := perm_ne he32 he4
  have e5 : c 1 ≠ c 10 := perm_ne he32 he5
  have e6 : c 1 ≠ c 15 := perm_ne he32 he6
  have e7 : c 2 ≠ c 4 := perm_ne he32 he7
  have e8 : c 2 ≠ c 5 := perm_ne he32 he8
  have e9 : c 2 ≠ c 8 := perm_ne he32 he9
  have e10 : c 2 ≠ c 10 := perm_ne he32 he10
  have e11 : c 3 ≠ c 4 := perm_ne he32 he11
  have e12 : c 3 ≠ c 5 := perm_ne he32 he12
  have e13 : c 3 ≠ c 13 := perm_ne he32 he13
  have e14 : c 4 ≠ c 12 := perm_ne he32 he14
  have e15 : c 5 ≠ c 11 := perm_ne he32 he15
  have e16 : c 5 ≠ c 16 := perm_ne he32 he16
  have e17 : c 6 ≠ c 7 := perm_ne he32 he17
  have e18 : c 6 ≠ c 14 := perm_ne he32 he18
  have e19 : c 6 ≠ c 17 := perm_ne he32 he19
  have e20 : c 6 ≠ c 19 := perm_ne he32 he20
  have e21 : c 7 ≠ c 9 := perm_ne he32 he21
  have e22 : c 7 ≠ c 18 := perm_ne he32 he22
  have e23 : c 8 ≠ c 11 := perm_ne he32 he23
  have e24 : c 8 ≠ c 13 := perm_ne he32 he24
  have e25 : c 9 ≠ c 14 := perm_ne he32 he25
  have e26 : c 9 ≠ c 15 := perm_ne he32 he26
  have e27 : c 10 ≠ c 12 := perm_ne he32 he27
  have e28 : c 11 ≠ c 12 := perm_ne he32 he28
  have e29 : c 12 ≠ c 13 := perm_ne he32 he29
  have e30 : c 12 ≠ c 16 := perm_ne he32 he30
  have e31 : c 14 ≠ c 15 := perm_ne he32 he31
  have e33 : c 15 ≠ c 19 := perm_ne he32 he33
  have e34 : c 16 ≠ c 17 := perm_ne he32 he34
  have e35 : c 16 ≠ c 19 := perm_ne he32 he35
  have e36 : c 17 ≠ c 18 := perm_ne he32 he36
  have h14 : c 14 = 0 := perm_a _ _
  have h19 : c 19 = 1 := perm_b he32
  exact (
let h6:=f2 (R e18 h14) (R e20 h19);
let h15:=f2 (L e31 h14) (R e33 h19);
let h9:=f1 (R e25 h14) (R e26 h15);
let h7:=f0 (R e21 h9) (L e17 h6);
s02 (R e35 h19) (fun h16=>let h0:=f2 (R e1 h16) (R e0 h9);
let h17:=f1 (L e34 h16) (L e19 h6);
B (L e22 h7) (L e36 h17) (L e2 h0)) (fun h16=>let h0:=f0 (R e0 h9) (R e1 h16);
s01 (L e19 h6) (fun h17=>s01 (R e30 h16) (fun h12=>s01 (R e6 h15) (fun h1=>s12 (L e3 h1) (fun h3=>let h4:=f2 (R e14 h12) (L e11 h3);
let h5:=f0 (L e12 h3) (R e16 h16);
let h13:=f2 (L e29 h12) (L e13 h3);
let h2:=f1 (R e8 h5) (R e7 h4);
B (L e4 h1) (L e9 h2) (R e24 h13)) (fun h3=>let h4:=f1 (R e14 h12) (L e11 h3);
let h13:=f1 (L e29 h12) (L e13 h3);
let h8:=f2 (L e4 h1) (R e24 h13);
let h11:=f1 (R e28 h12) (L e23 h8);
let h2:=f0 (R e7 h4) (R e9 h8);
B (L e8 h2) (R e15 h11) (L e12 h3))) (fun h1=>let h10:=f2 (R e27 h12) (L e5 h1);
s01 (R e10 h10) (fun h2=>let h5:=f1 (L e8 h2) (R e16 h16);
let h8:=f2 (L e9 h2) (L e4 h1);
B (R e28 h12) (L e15 h5) (L e23 h8)) (fun h2=>let h4:=f2 (R e14 h12) (L e7 h2);
let h5:=f0 (L e8 h2) (R e16 h16);
B (R e12 h5) (L e3 h1) (R e11 h4)))) (fun h12=>s01 (R e6 h15) (fun h1=>let h10:=f2 (L e5 h1) (R e27 h12);
s01 (R e10 h10) (fun h2=>let h4:=f2 (L e7 h2) (R e14 h12);
let h5:=f1 (L e8 h2) (R e16 h16);
B (L e3 h1) (R e12 h5) (R e11 h4)) (fun h2=>let h5:=f0 (L e8 h2) (R e16 h16);
let h8:=f2 (L e4 h1) (L e9 h2);
B (L e15 h5) (R e28 h12) (L e23 h8))) (fun h1=>s02 (L e3 h1) (fun h3=>let h4:=f2 (L e11 h3) (R e14 h12);
let h5:=f1 (L e12 h3) (R e16 h16);
let h13:=f2 (L e13 h3) (L e29 h12);
let h2:=f0 (R e8 h5) (R e7 h4);
B (L e9 h2) (L e4 h1) (R e24 h13)) (fun h3=>let h4:=f0 (R e14 h12) (L e11 h3);
let h13:=f0 (L e29 h12) (L e13 h3);
let h8:=f2 (R e24 h13) (L e4 h1);
let h11:=f0 (R e28 h12) (L e23 h8);
let h2:=f1 (R e7 h4) (R e9 h8);
B (R e15 h11) (L e8 h2) (L e12 h3))))) (fun h17=>let h18:=f2 (L e2 h0) (L e36 h17);
s01 (R e30 h16) (fun h12=>s01 (R e6 h15) (fun h1=>s12 (L e3 h1) (fun h3=>let h4:=f2 (R e14 h12) (L e11 h3);
let h5:=f0 (L e12 h3) (R e16 h16);
let h13:=f2 (L e29 h12) (L e13 h3);
let h2:=f1 (R e8 h5) (R e7 h4);
B (L e4 h1) (L e9 h2) (R e24 h13)) (fun h3=>let h4:=f1 (R e14 h12) (L e11 h3);
let h13:=f1 (L e29 h12) (L e13 h3);
let h8:=f2 (L e4 h1) (R e24 h13);
let h11:=f1 (R e28 h12) (L e23 h8);
let h2:=f0 (R e7 h4) (R e9 h8);
B (L e8 h2) (R e15 h11) (L e12 h3))) (fun h1=>let h10:=f2 (R e27 h12) (L e5 h1);
s01 (R e10 h10) (fun h2=>let h5:=f1 (L e8 h2) (R e16 h16);
let h8:=f2 (L e9 h2) (L e4 h1);
B (R e28 h12) (L e15 h5) (L e23 h8)) (fun h2=>let h4:=f2 (R e14 h12) (L e7 h2);
let h5:=f0 (L e8 h2) (R e16 h16);
B (R e12 h5) (L e3 h1) (R e11 h4)))) (fun h12=>s01 (R e6 h15) (fun h1=>let h10:=f2 (L e5 h1) (R e27 h12);
s01 (R e10 h10) (fun h2=>let h4:=f2 (L e7 h2) (R e14 h12);
let h5:=f1 (L e8 h2) (R e16 h16);
B (L e3 h1) (R e12 h5) (R e11 h4)) (fun h2=>let h5:=f0 (L e8 h2) (R e16 h16);
let h8:=f2 (L e4 h1) (L e9 h2);
B (L e15 h5) (R e28 h12) (L e23 h8))) (fun h1=>s02 (L e3 h1) (fun h3=>let h4:=f2 (L e11 h3) (R e14 h12);
let h5:=f1 (L e12 h3) (R e16 h16);
let h13:=f2 (L e13 h3) (L e29 h12);
let h2:=f0 (R e8 h5) (R e7 h4);
B (L e9 h2) (L e4 h1) (R e24 h13)) (fun h3=>let h4:=f0 (R e14 h12) (L e11 h3);
let h13:=f0 (L e29 h12) (L e13 h3);
let h8:=f2 (R e24 h13) (L e4 h1);
let h11:=f0 (R e28 h12) (L e23 h8);
let h2:=f1 (R e7 h4) (R e9 h8);
B (R e15 h11) (L e8 h2) (L e12 h3))))))
  )
