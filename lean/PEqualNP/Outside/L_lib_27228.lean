theorem PEqualNP.Outside.L_lib_27228 : (∀ (E : List (Nat × Nat)),
  E = [(0, 7), (0, 10), (0, 11), (0, 13), (0, 21), (1, 9), (1, 10), (1, 17), (1, 19), (1, 21), (2, 5), (2, 7), (2, 11), (2, 20), (3, 5), (3, 15), (3, 18), (3, 20), (4, 9), (4, 14), (4, 15), (4, 20), (5, 6), (5, 14), (6, 11), (6, 13), (6, 16), (7, 12), (7, 18), (8, 10), (8, 13), (8, 16), (8, 19), (9, 12), (9, 18), (12, 20), (12, 21), (14, 16), (14, 17), (14, 18), (15, 16), (15, 19), (17, 20), (18, 19)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 14) (col 18) (col v)
  have e0 : c 0 ≠ c 7 := perm_ne he39 he0
  have e1 : c 0 ≠ c 10 := perm_ne he39 he1
  have e2 : c 0 ≠ c 11 := perm_ne he39 he2
  have e3 : c 0 ≠ c 13 := perm_ne he39 he3
  have e4 : c 0 ≠ c 21 := perm_ne he39 he4
  have e5 : c 1 ≠ c 9 := perm_ne he39 he5
  have e6 : c 1 ≠ c 10 := perm_ne he39 he6
  have e7 : c 1 ≠ c 17 := perm_ne he39 he7
  have e8 : c 1 ≠ c 19 := perm_ne he39 he8
  have e9 : c 1 ≠ c 21 := perm_ne he39 he9
  have e10 : c 2 ≠ c 5 := perm_ne he39 he10
  have e11 : c 2 ≠ c 7 := perm_ne he39 he11
  have e12 : c 2 ≠ c 11 := perm_ne he39 he12
  have e13 : c 2 ≠ c 20 := perm_ne he39 he13
  have e14 : c 3 ≠ c 5 := perm_ne he39 he14
  have e15 : c 3 ≠ c 15 := perm_ne he39 he15
  have e16 : c 3 ≠ c 18 := perm_ne he39 he16
  have e17 : c 3 ≠ c 20 := perm_ne he39 he17
  have e18 : c 4 ≠ c 9 := perm_ne he39 he18
  have e19 : c 4 ≠ c 14 := perm_ne he39 he19
  have e20 : c 4 ≠ c 15 := perm_ne he39 he20
  have e21 : c 4 ≠ c 20 := perm_ne he39 he21
  have e22 : c 5 ≠ c 6 := perm_ne he39 he22
  have e23 : c 5 ≠ c 14 := perm_ne he39 he23
  have e24 : c 6 ≠ c 11 := perm_ne he39 he24
  have e25 : c 6 ≠ c 13 := perm_ne he39 he25
  have e26 : c 6 ≠ c 16 := perm_ne he39 he26
  have e27 : c 7 ≠ c 12 := perm_ne he39 he27
  have e28 : c 7 ≠ c 18 := perm_ne he39 he28
  have e29 : c 8 ≠ c 10 := perm_ne he39 he29
  have e30 : c 8 ≠ c 13 := perm_ne he39 he30
  have e31 : c 8 ≠ c 16 := perm_ne he39 he31
  have e32 : c 8 ≠ c 19 := perm_ne he39 he32
  have e33 : c 9 ≠ c 12 := perm_ne he39 he33
  have e34 : c 9 ≠ c 18 := perm_ne he39 he34
  have e35 : c 12 ≠ c 20 := perm_ne he39 he35
  have e36 : c 12 ≠ c 21 := perm_ne he39 he36
  have e37 : c 14 ≠ c 16 := perm_ne he39 he37
  have e38 : c 14 ≠ c 17 := perm_ne he39 he38
  have e40 : c 15 ≠ c 16 := perm_ne he39 he40
  have e41 : c 15 ≠ c 19 := perm_ne he39 he41
  have e42 : c 17 ≠ c 20 := perm_ne he39 he42
  have e43 : c 18 ≠ c 19 := perm_ne he39 he43
  have h14 : c 14 = 0 := perm_a _ _
  have h18 : c 18 = 1 := perm_b he39
  exact (
s02 (R e16 h18) (fun h3=>s12 (L e17 h3) (fun h20=>let h4:=f2 (R e19 h14) (R e21 h20);
let h9:=f0 (R e34 h18) (L e18 h4);
let h12:=f2 (L e33 h9) (R e35 h20);
let h15:=f1 (L e15 h3) (L e20 h4);
let h16:=f2 (L e37 h14) (L e40 h15);
let h17:=f2 (L e38 h14) (R e42 h20);
let h1:=f1 (R e5 h9) (R e7 h17);
let h7:=f0 (R e28 h18) (R e27 h12);
let h21:=f0 (L e9 h1) (L e36 h12);
let h2:=f2 (R e11 h7) (R e13 h20);
let h5:=f1 (L e14 h3) (L e10 h2);
let h6:=f0 (L e22 h5) (R e26 h16);
let h11:=f1 (L e24 h6) (L e12 h2);
let h0:=f2 (R e0 h7) (R e2 h11);
let h10:=f0 (L e6 h1) (L e1 h0);
let h13:=f1 (L e25 h6) (L e3 h0);
B (R e29 h10) (R e30 h13) (R e31 h16)) (fun h20=>let h4:=f1 (R e19 h14) (R e21 h20);
let h15:=f2 (L e15 h3) (L e20 h4);
let h16:=f1 (L e37 h14) (L e40 h15);
let h17:=f1 (L e38 h14) (R e42 h20);
let h19:=f0 (L e43 h18) (L e41 h15);
let h1:=f2 (R e8 h19) (R e7 h17);
let h8:=f2 (R e32 h19) (R e31 h16);
let h9:=f0 (L e18 h4) (L e5 h1);
let h12:=f1 (L e33 h9) (R e35 h20);
let h21:=f0 (L e36 h12) (L e9 h1);
s12 (R e4 h21) (fun h0=>let h10:=f0 (L e1 h0) (L e6 h1);
let h13:=f0 (L e3 h0) (L e30 h8);
let h6:=f2 (R e25 h13) (R e26 h16);
let h11:=f0 (L e2 h0) (L e24 h6);
let h2:=f1 (R e12 h11) (R e13 h20);
B (L e14 h3) (L e10 h2) (R e22 h6)) (fun h0=>let h7:=f0 (R e27 h12) (L e0 h0);
let h2:=f1 (R e11 h7) (R e13 h20);
let h5:=f2 (L e14 h3) (L e10 h2);
let h6:=f0 (R e26 h16) (L e22 h5);
B (L e24 h6) (L e12 h2) (L e2 h0)))) (fun h3=>let h5:=f1 (R e23 h14) (L e14 h3);
s02 (R e10 h5) (fun h2=>let h7:=f2 (L e11 h2) (R e28 h18);
let h20:=f1 (L e13 h2) (L e17 h3);
let h4:=f2 (R e19 h14) (R e21 h20);
let h9:=f0 (R e34 h18) (L e18 h4);
B (L e33 h9) (R e35 h20) (L e27 h7)) (fun h2=>let h7:=f0 (R e28 h18) (L e11 h2);
s02 (L e22 h5) (fun h6=>let h11:=f1 (L e24 h6) (L e12 h2);
let h0:=f2 (R e0 h7) (R e2 h11);
let h13:=f1 (L e25 h6) (L e3 h0);
s02 (R e30 h13) (fun h8=>let h10:=f1 (L e29 h8) (L e1 h0);
let h19:=f2 (L e32 h8) (L e43 h18);
let h1:=f0 (R e6 h10) (R e8 h19);
let h9:=f2 (L e5 h1) (R e34 h18);
let h12:=f1 (L e27 h7) (L e33 h9);
let h20:=f0 (L e35 h12) (L e13 h2);
B (L e9 h1) (L e36 h12) (L e4 h0)) (fun h8=>let h16:=f1 (L e26 h6) (L e31 h8);
let h19:=f0 (L e43 h18) (L e32 h8);
B (R e41 h19) (R e40 h16) (L e15 h3))) (fun h6=>let h16:=f1 (L e37 h14) (L e26 h6);
let h15:=f0 (R e40 h16) (L e15 h3);
let h19:=f2 (L e41 h15) (L e43 h18);
let h8:=f0 (R e31 h16) (R e32 h19);
let h13:=f1 (L e30 h8) (L e25 h6);
let h0:=f2 (R e0 h7) (R e3 h13);
let h10:=f1 (L e29 h8) (L e1 h0);
let h1:=f0 (R e6 h10) (R e8 h19);
let h9:=f2 (L e5 h1) (R e34 h18);
let h12:=f1 (L e27 h7) (L e33 h9);
let h20:=f0 (L e35 h12) (L e13 h2);
B (L e9 h1) (L e36 h12) (L e4 h0))))
  )
