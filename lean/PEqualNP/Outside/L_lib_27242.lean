theorem PEqualNP.Outside.L_lib_27242 : (∀ (E : List (Nat × Nat)),
  E = [(0, 6), (0, 13), (0, 17), (0, 20), (1, 3), (1, 14), (1, 16), (1, 22), (2, 5), (2, 14), (2, 16), (2, 21), (3, 6), (3, 8), (3, 14), (4, 9), (4, 13), (4, 21), (5, 8), (5, 12), (5, 19), (6, 18), (7, 11), (7, 12), (7, 19), (8, 21), (8, 22), (9, 17), (9, 18), (9, 20), (10, 13), (10, 17), (10, 21), (11, 16), (11, 22), (12, 16), (13, 18), (14, 21), (15, 17), (15, 18), (15, 21), (19, 22), (20, 21)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 14) (col 21) (col v)
  have e0 : c 0 ≠ c 6 := perm_ne he37 he0
  have e1 : c 0 ≠ c 13 := perm_ne he37 he1
  have e2 : c 0 ≠ c 17 := perm_ne he37 he2
  have e3 : c 0 ≠ c 20 := perm_ne he37 he3
  have e4 : c 1 ≠ c 3 := perm_ne he37 he4
  have e5 : c 1 ≠ c 14 := perm_ne he37 he5
  have e6 : c 1 ≠ c 16 := perm_ne he37 he6
  have e7 : c 1 ≠ c 22 := perm_ne he37 he7
  have e8 : c 2 ≠ c 5 := perm_ne he37 he8
  have e9 : c 2 ≠ c 14 := perm_ne he37 he9
  have e10 : c 2 ≠ c 16 := perm_ne he37 he10
  have e11 : c 2 ≠ c 21 := perm_ne he37 he11
  have e12 : c 3 ≠ c 6 := perm_ne he37 he12
  have e13 : c 3 ≠ c 8 := perm_ne he37 he13
  have e14 : c 3 ≠ c 14 := perm_ne he37 he14
  have e15 : c 4 ≠ c 9 := perm_ne he37 he15
  have e16 : c 4 ≠ c 13 := perm_ne he37 he16
  have e17 : c 4 ≠ c 21 := perm_ne he37 he17
  have e18 : c 5 ≠ c 8 := perm_ne he37 he18
  have e19 : c 5 ≠ c 12 := perm_ne he37 he19
  have e20 : c 5 ≠ c 19 := perm_ne he37 he20
  have e21 : c 6 ≠ c 18 := perm_ne he37 he21
  have e22 : c 7 ≠ c 11 := perm_ne he37 he22
  have e23 : c 7 ≠ c 12 := perm_ne he37 he23
  have e24 : c 7 ≠ c 19 := perm_ne he37 he24
  have e25 : c 8 ≠ c 21 := perm_ne he37 he25
  have e26 : c 8 ≠ c 22 := perm_ne he37 he26
  have e27 : c 9 ≠ c 17 := perm_ne he37 he27
  have e28 : c 9 ≠ c 18 := perm_ne he37 he28
  have e29 : c 9 ≠ c 20 := perm_ne he37 he29
  have e30 : c 10 ≠ c 13 := perm_ne he37 he30
  have e31 : c 10 ≠ c 17 := perm_ne he37 he31
  have e32 : c 10 ≠ c 21 := perm_ne he37 he32
  have e33 : c 11 ≠ c 16 := perm_ne he37 he33
  have e34 : c 11 ≠ c 22 := perm_ne he37 he34
  have e35 : c 12 ≠ c 16 := perm_ne he37 he35
  have e36 : c 13 ≠ c 18 := perm_ne he37 he36
  have e38 : c 15 ≠ c 17 := perm_ne he37 he38
  have e39 : c 15 ≠ c 18 := perm_ne he37 he39
  have e40 : c 15 ≠ c 21 := perm_ne he37 he40
  have e41 : c 19 ≠ c 22 := perm_ne he37 he41
  have e42 : c 20 ≠ c 21 := perm_ne he37 he42
  have h14 : c 14 = 0 := perm_a _ _
  have h21 : c 21 = 1 := perm_b he37
  exact (
let h2:=f2 (R e9 h14) (R e11 h21);
s12 (R e5 h14) (fun h1=>let h3:=f2 (R e14 h14) (L e4 h1);
let h8:=f0 (R e25 h21) (L e13 h3);
let h16:=f0 (L e6 h1) (L e10 h2);
let h22:=f2 (L e26 h8) (L e7 h1);
let h5:=f1 (R e18 h8) (L e8 h2);
let h11:=f1 (R e33 h16) (R e34 h22);
let h12:=f2 (R e35 h16) (L e19 h5);
let h19:=f0 (L e20 h5) (R e41 h22);
B (R e24 h19) (R e22 h11) (R e23 h12)) (fun h1=>let h3:=f1 (R e14 h14) (L e4 h1);
s02 (L e13 h3) (fun h8=>let h5:=f1 (R e18 h8) (L e8 h2);
let h22:=f1 (L e26 h8) (L e7 h1);
s01 (L e6 h1) (fun h16=>let h11:=f2 (R e33 h16) (R e34 h22);
let h12:=f2 (R e35 h16) (L e19 h5);
s01 (R e22 h11) (fun h7=>let h19:=f2 (L e24 h7) (L e20 h5);
s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h7=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18)))))) (fun h16=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18)))))) (fun h8=>s01 (L e8 h2) (fun h5=>s01 (L e6 h1) (fun h16=>s01 (L e7 h1) (fun h22=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h22=>let h11:=f2 (R e33 h16) (R e34 h22);
let h19:=f2 (L e20 h5) (R e41 h22);
s01 (R e22 h11) (fun h7=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h7=>let h12:=f2 (L e19 h5) (L e23 h7);
s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))))) (fun h16=>let h12:=f2 (L e19 h5) (R e35 h16);
s02 (R e33 h16) (fun h11=>let h7:=f1 (R e22 h11) (R e23 h12);
let h19:=f2 (L e20 h5) (L e24 h7);
let h22:=f1 (L e34 h11) (L e7 h1);
s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h11=>s12 (L e20 h5) (fun h19=>let h7:=f0 (R e24 h19) (R e22 h11);
let h22:=f0 (L e41 h19) (L e7 h1);
s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h19=>s01 (L e7 h1) (fun h22=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h22=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))))))) (fun h5=>s01 (L e6 h1) (fun h16=>let h12:=f2 (R e35 h16) (L e19 h5);
s12 (R e33 h16) (fun h11=>let h7:=f0 (R e22 h11) (R e23 h12);
let h19:=f2 (L e24 h7) (L e20 h5);
let h22:=f0 (L e34 h11) (L e7 h1);
s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h11=>s02 (L e20 h5) (fun h19=>let h7:=f1 (R e24 h19) (R e22 h11);
let h22:=f1 (L e41 h19) (L e7 h1);
s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h19=>s01 (L e7 h1) (fun h22=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h22=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18)))))))) (fun h16=>s01 (L e7 h1) (fun h22=>let h11:=f2 (R e34 h22) (R e33 h16);
let h19:=f2 (R e41 h22) (L e20 h5);
s01 (R e22 h11) (fun h7=>let h12:=f2 (L e23 h7) (L e19 h5);
s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18))))) (fun h7=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18)))))) (fun h22=>s02 (R e17 h21) (fun h4=>s12 (L e15 h4) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h13:=f1 (L e16 h4) (L e30 h10);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h0:=f2 (R e2 h17) (R e1 h13);
B (R e21 h18) (L e12 h3) (L e0 h0)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h6:=f0 (L e12 h3) (R e21 h18);
let h13:=f1 (L e16 h4) (R e36 h18);
B (R e0 h6) (R e1 h13) (R e2 h17))) (fun h9=>let h20:=f0 (R e42 h21) (L e29 h9);
s12 (R e3 h20) (fun h0=>let h13:=f2 (L e16 h4) (L e1 h0);
let h17:=f0 (L e2 h0) (L e27 h9);
B (R e31 h17) (R e32 h21) (R e30 h13)) (fun h0=>let h6:=f0 (L e12 h3) (L e0 h0);
let h13:=f1 (L e16 h4) (L e1 h0);
B (L e21 h6) (L e36 h13) (L e28 h9)))) (fun h4=>s01 (L e15 h4) (fun h9=>let h20:=f2 (L e29 h9) (R e42 h21);
s01 (R e3 h20) (fun h0=>let h6:=f2 (L e0 h0) (L e12 h3);
let h13:=f1 (L e1 h0) (L e16 h4);
B (L e28 h9) (L e36 h13) (L e21 h6)) (fun h0=>let h13:=f0 (L e1 h0) (L e16 h4);
let h17:=f2 (L e27 h9) (L e2 h0);
B (R e30 h13) (R e32 h21) (R e31 h17))) (fun h9=>s02 (L e27 h9) (fun h17=>let h10:=f2 (R e31 h17) (R e32 h21);
let h15:=f2 (R e38 h17) (R e40 h21);
let h18:=f0 (L e28 h9) (L e39 h15);
let h6:=f2 (R e21 h18) (L e12 h3);
let h13:=f1 (R e36 h18) (L e16 h4);
B (R e2 h17) (R e1 h13) (R e0 h6)) (fun h17=>let h10:=f0 (R e32 h21) (R e31 h17);
let h13:=f1 (L e30 h10) (L e16 h4);
let h15:=f0 (R e40 h21) (R e38 h17);
let h18:=f2 (L e39 h15) (L e28 h9);
let h0:=f0 (R e1 h13) (R e2 h17);
B (L e0 h0) (L e12 h3) (R e21 h18)))))))))
  )
