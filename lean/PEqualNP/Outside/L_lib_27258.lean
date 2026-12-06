theorem PEqualNP.Outside.L_lib_27258 : (∀ (E : List (Nat × Nat)),
  E = [(0, 7), (0, 14), (0, 15), (0, 20), (1, 7), (1, 9), (1, 11), (1, 14), (1, 16), (1, 18), (2, 7), (2, 12), (2, 20), (2, 23), (3, 6), (3, 13), (3, 14), (3, 15), (4, 5), (4, 9), (4, 16), (5, 9), (5, 19), (6, 8), (6, 12), (6, 23), (7, 10), (8, 14), (8, 21), (9, 11), (9, 16), (9, 17), (10, 21), (10, 23), (11, 18), (12, 21), (13, 21), (13, 23), (15, 21), (17, 19), (17, 22), (18, 19), (18, 22), (20, 21), (21, 22)] →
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
  have ⟨he39, h⟩ := mem_step h
  have ⟨he40, h⟩ := mem_step h
  have ⟨he41, h⟩ := mem_step h
  have ⟨he42, h⟩ := mem_step h
  have ⟨he43, h⟩ := mem_step h
  have ⟨he44, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 1) (col 9) (col v)
  have e0 : c 0 ≠ c 7 := perm_ne he5 he0
  have e1 : c 0 ≠ c 14 := perm_ne he5 he1
  have e2 : c 0 ≠ c 15 := perm_ne he5 he2
  have e3 : c 0 ≠ c 20 := perm_ne he5 he3
  have e4 : c 1 ≠ c 7 := perm_ne he5 he4
  have e6 : c 1 ≠ c 11 := perm_ne he5 he6
  have e7 : c 1 ≠ c 14 := perm_ne he5 he7
  have e8 : c 1 ≠ c 16 := perm_ne he5 he8
  have e9 : c 1 ≠ c 18 := perm_ne he5 he9
  have e10 : c 2 ≠ c 7 := perm_ne he5 he10
  have e11 : c 2 ≠ c 12 := perm_ne he5 he11
  have e12 : c 2 ≠ c 20 := perm_ne he5 he12
  have e13 : c 2 ≠ c 23 := perm_ne he5 he13
  have e14 : c 3 ≠ c 6 := perm_ne he5 he14
  have e15 : c 3 ≠ c 13 := perm_ne he5 he15
  have e16 : c 3 ≠ c 14 := perm_ne he5 he16
  have e17 : c 3 ≠ c 15 := perm_ne he5 he17
  have e18 : c 4 ≠ c 5 := perm_ne he5 he18
  have e19 : c 4 ≠ c 9 := perm_ne he5 he19
  have e20 : c 4 ≠ c 16 := perm_ne he5 he20
  have e21 : c 5 ≠ c 9 := perm_ne he5 he21
  have e22 : c 5 ≠ c 19 := perm_ne he5 he22
  have e23 : c 6 ≠ c 8 := perm_ne he5 he23
  have e24 : c 6 ≠ c 12 := perm_ne he5 he24
  have e25 : c 6 ≠ c 23 := perm_ne he5 he25
  have e26 : c 7 ≠ c 10 := perm_ne he5 he26
  have e27 : c 8 ≠ c 14 := perm_ne he5 he27
  have e28 : c 8 ≠ c 21 := perm_ne he5 he28
  have e29 : c 9 ≠ c 11 := perm_ne he5 he29
  have e30 : c 9 ≠ c 16 := perm_ne he5 he30
  have e31 : c 9 ≠ c 17 := perm_ne he5 he31
  have e32 : c 10 ≠ c 21 := perm_ne he5 he32
  have e33 : c 10 ≠ c 23 := perm_ne he5 he33
  have e34 : c 11 ≠ c 18 := perm_ne he5 he34
  have e35 : c 12 ≠ c 21 := perm_ne he5 he35
  have e36 : c 13 ≠ c 21 := perm_ne he5 he36
  have e37 : c 13 ≠ c 23 := perm_ne he5 he37
  have e38 : c 15 ≠ c 21 := perm_ne he5 he38
  have e39 : c 17 ≠ c 19 := perm_ne he5 he39
  have e40 : c 17 ≠ c 22 := perm_ne he5 he40
  have e41 : c 18 ≠ c 19 := perm_ne he5 he41
  have e42 : c 18 ≠ c 22 := perm_ne he5 he42
  have e43 : c 20 ≠ c 21 := perm_ne he5 he43
  have e44 : c 21 ≠ c 22 := perm_ne he5 he44
  have h1 : c 1 = 0 := perm_a _ _
  have h9 : c 9 = 1 := perm_b he5
  exact (
let h11:=f2 (L e6 h1) (L e29 h9);
let h16:=f2 (L e8 h1) (L e30 h9);
let h18:=f1 (L e9 h1) (L e34 h11);
let h4:=f0 (R e19 h9) (R e20 h16);
let h5:=f2 (L e18 h4) (R e21 h9);
let h19:=f0 (L e41 h18) (L e22 h5);
let h17:=f2 (R e39 h19) (L e31 h9);
let h22:=f0 (L e42 h18) (L e40 h17);
s12 (R e44 h22) (fun h21=>s12 (L e4 h1) (fun h7=>s02 (R e0 h7) (fun h0=>let h15:=f2 (L e2 h0) (R e38 h21);
let h20:=f2 (L e3 h0) (R e43 h21);
let h2:=f0 (R e10 h7) (R e12 h20);
let h12:=f2 (L e11 h2) (R e35 h21);
s01 (R e17 h15) (fun h3=>let h6:=f1 (L e14 h3) (R e24 h12);
let h13:=f2 (L e15 h3) (R e36 h21);
B (L e13 h2) (L e25 h6) (L e37 h13)) (fun h3=>let h6:=f0 (L e14 h3) (R e24 h12);
let h8:=f2 (L e23 h6) (R e28 h21);
B (L e1 h0) (L e16 h3) (L e27 h8))) (fun h0=>let h14:=f1 (L e7 h1) (L e1 h0);
let h15:=f0 (R e38 h21) (L e2 h0);
let h20:=f0 (R e43 h21) (L e3 h0);
let h2:=f2 (R e12 h20) (R e10 h7);
let h3:=f2 (R e17 h15) (R e16 h14);
let h12:=f0 (R e35 h21) (L e11 h2);
let h13:=f0 (R e36 h21) (L e15 h3);
let h23:=f1 (L e37 h13) (L e13 h2);
B (R e24 h12) (R e25 h23) (L e14 h3))) (fun h7=>let h10:=f0 (R e32 h21) (L e26 h7);
s12 (L e7 h1) (fun h14=>let h0:=f0 (R e1 h14) (R e0 h7);
let h15:=f2 (L e2 h0) (R e38 h21);
let h20:=f2 (L e3 h0) (R e43 h21);
let h3:=f0 (R e16 h14) (R e17 h15);
let h13:=f2 (L e15 h3) (R e36 h21);
let h23:=f1 (L e33 h10) (L e37 h13);
let h2:=f0 (R e13 h23) (R e10 h7);
let h6:=f2 (L e14 h3) (R e25 h23);
let h8:=f0 (R e27 h14) (L e23 h6);
B (L e11 h2) (R e35 h21) (L e24 h6)) (fun h14=>let h8:=f0 (R e28 h21) (R e27 h14);
s01 (R e10 h7) (fun h2=>let h12:=f2 (L e11 h2) (R e35 h21);
let h20:=f2 (L e12 h2) (R e43 h21);
let h6:=f1 (R e23 h8) (R e24 h12);
let h23:=f2 (L e13 h2) (L e25 h6);
let h3:=f0 (R e14 h6) (R e16 h14);
B (L e15 h3) (R e36 h21) (R e37 h23)) (fun h2=>let h23:=f2 (L e33 h10) (L e13 h2);
let h6:=f1 (R e23 h8) (R e25 h23);
let h13:=f0 (R e36 h21) (R e37 h23);
B (R e15 h13) (R e14 h6) (R e16 h14))))) (fun h21=>s12 (L e4 h1) (fun h7=>let h10:=f0 (L e26 h7) (R e32 h21);
s12 (L e7 h1) (fun h14=>let h8:=f0 (R e27 h14) (R e28 h21);
s02 (R e10 h7) (fun h2=>let h12:=f1 (L e11 h2) (R e35 h21);
let h20:=f1 (L e12 h2) (R e43 h21);
let h6:=f2 (R e23 h8) (R e24 h12);
let h23:=f1 (L e13 h2) (L e25 h6);
let h3:=f0 (R e16 h14) (R e14 h6);
B (L e15 h3) (R e37 h23) (R e36 h21)) (fun h2=>let h23:=f1 (L e33 h10) (L e13 h2);
let h6:=f2 (R e23 h8) (R e25 h23);
let h13:=f0 (R e37 h23) (R e36 h21);
B (R e15 h13) (R e16 h14) (R e14 h6))) (fun h14=>let h0:=f0 (R e0 h7) (R e1 h14);
let h15:=f1 (L e2 h0) (R e38 h21);
let h20:=f1 (L e3 h0) (R e43 h21);
let h3:=f0 (R e17 h15) (R e16 h14);
let h13:=f1 (L e15 h3) (R e36 h21);
let h23:=f2 (L e33 h10) (L e37 h13);
let h2:=f0 (R e10 h7) (R e13 h23);
let h6:=f1 (L e14 h3) (R e25 h23);
let h8:=f0 (L e23 h6) (R e27 h14);
B (L e11 h2) (L e24 h6) (R e35 h21))) (fun h7=>s01 (R e0 h7) (fun h0=>let h15:=f1 (L e2 h0) (R e38 h21);
let h20:=f1 (L e3 h0) (R e43 h21);
let h2:=f0 (R e12 h20) (R e10 h7);
let h12:=f1 (L e11 h2) (R e35 h21);
s02 (R e17 h15) (fun h3=>let h6:=f2 (L e14 h3) (R e24 h12);
let h13:=f1 (L e15 h3) (R e36 h21);
B (L e13 h2) (L e37 h13) (L e25 h6)) (fun h3=>let h6:=f0 (R e24 h12) (L e14 h3);
let h8:=f1 (L e23 h6) (R e28 h21);
B (L e1 h0) (L e27 h8) (L e16 h3))) (fun h0=>let h14:=f2 (L e7 h1) (L e1 h0);
let h15:=f0 (L e2 h0) (R e38 h21);
let h20:=f0 (L e3 h0) (R e43 h21);
let h2:=f1 (R e12 h20) (R e10 h7);
let h3:=f1 (R e17 h15) (R e16 h14);
let h12:=f0 (L e11 h2) (R e35 h21);
let h13:=f0 (L e15 h3) (R e36 h21);
let h23:=f2 (L e37 h13) (L e13 h2);
B (R e24 h12) (L e14 h3) (R e25 h23))))
  )
