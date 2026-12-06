theorem PEqualNP.Outside.L_lib_27246 : (∀ (E : List (Nat × Nat)),
  E = [(0, 4), (0, 18), (0, 20), (0, 21), (1, 6), (1, 10), (1, 15), (1, 22), (2, 10), (2, 15), (2, 17), (3, 4), (3, 5), (3, 16), (3, 20), (4, 9), (4, 14), (5, 6), (5, 9), (5, 13), (6, 8), (6, 16), (7, 11), (7, 13), (7, 18), (7, 21), (8, 13), (8, 15), (8, 18), (9, 17), (9, 19), (9, 22), (10, 11), (10, 12), (10, 16), (10, 20), (10, 21), (11, 19), (12, 17), (12, 19), (13, 19), (14, 15), (14, 17), (14, 18), (14, 22)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 1) (col 10) (col v)
  have e0 : c 0 ≠ c 4 := perm_ne he5 he0
  have e1 : c 0 ≠ c 18 := perm_ne he5 he1
  have e2 : c 0 ≠ c 20 := perm_ne he5 he2
  have e3 : c 0 ≠ c 21 := perm_ne he5 he3
  have e4 : c 1 ≠ c 6 := perm_ne he5 he4
  have e6 : c 1 ≠ c 15 := perm_ne he5 he6
  have e7 : c 1 ≠ c 22 := perm_ne he5 he7
  have e8 : c 2 ≠ c 10 := perm_ne he5 he8
  have e9 : c 2 ≠ c 15 := perm_ne he5 he9
  have e10 : c 2 ≠ c 17 := perm_ne he5 he10
  have e11 : c 3 ≠ c 4 := perm_ne he5 he11
  have e12 : c 3 ≠ c 5 := perm_ne he5 he12
  have e13 : c 3 ≠ c 16 := perm_ne he5 he13
  have e14 : c 3 ≠ c 20 := perm_ne he5 he14
  have e15 : c 4 ≠ c 9 := perm_ne he5 he15
  have e16 : c 4 ≠ c 14 := perm_ne he5 he16
  have e17 : c 5 ≠ c 6 := perm_ne he5 he17
  have e18 : c 5 ≠ c 9 := perm_ne he5 he18
  have e19 : c 5 ≠ c 13 := perm_ne he5 he19
  have e20 : c 6 ≠ c 8 := perm_ne he5 he20
  have e21 : c 6 ≠ c 16 := perm_ne he5 he21
  have e22 : c 7 ≠ c 11 := perm_ne he5 he22
  have e23 : c 7 ≠ c 13 := perm_ne he5 he23
  have e24 : c 7 ≠ c 18 := perm_ne he5 he24
  have e25 : c 7 ≠ c 21 := perm_ne he5 he25
  have e26 : c 8 ≠ c 13 := perm_ne he5 he26
  have e27 : c 8 ≠ c 15 := perm_ne he5 he27
  have e28 : c 8 ≠ c 18 := perm_ne he5 he28
  have e29 : c 9 ≠ c 17 := perm_ne he5 he29
  have e30 : c 9 ≠ c 19 := perm_ne he5 he30
  have e31 : c 9 ≠ c 22 := perm_ne he5 he31
  have e32 : c 10 ≠ c 11 := perm_ne he5 he32
  have e33 : c 10 ≠ c 12 := perm_ne he5 he33
  have e34 : c 10 ≠ c 16 := perm_ne he5 he34
  have e35 : c 10 ≠ c 20 := perm_ne he5 he35
  have e36 : c 10 ≠ c 21 := perm_ne he5 he36
  have e37 : c 11 ≠ c 19 := perm_ne he5 he37
  have e38 : c 12 ≠ c 17 := perm_ne he5 he38
  have e39 : c 12 ≠ c 19 := perm_ne he5 he39
  have e40 : c 13 ≠ c 19 := perm_ne he5 he40
  have e41 : c 14 ≠ c 15 := perm_ne he5 he41
  have e42 : c 14 ≠ c 17 := perm_ne he5 he42
  have e43 : c 14 ≠ c 18 := perm_ne he5 he43
  have e44 : c 14 ≠ c 22 := perm_ne he5 he44
  have h1 : c 1 = 0 := perm_a _ _
  have h10 : c 10 = 1 := perm_b he5
  exact (
s12 (L e4 h1) (fun h6=>s12 (L e6 h1) (fun h15=>s02 (R e41 h15) (fun h14=>s12 (L e42 h14) (fun h17=>s02 (R e29 h17) (fun h9=>let h5:=f2 (R e18 h9) (R e17 h6);
s01 (L e19 h5) (fun h13=>let h8:=f2 (R e26 h13) (L e20 h6);
let h18:=f1 (L e43 h14) (L e28 h8);
let h7:=f2 (R e23 h13) (R e24 h18);
let h11:=f0 (L e32 h10) (L e22 h7);
let h21:=f0 (L e36 h10) (L e25 h7);
let h0:=f2 (R e3 h21) (R e1 h18);
let h4:=f1 (R e15 h9) (L e0 h0);
let h20:=f0 (L e35 h10) (L e2 h0);
B (R e14 h20) (R e11 h4) (R e12 h5)) (fun h13=>let h19:=f2 (L e30 h9) (L e40 h13);
let h11:=f0 (L e32 h10) (R e37 h19);
let h12:=f0 (L e33 h10) (R e39 h19);
let h7:=f2 (R e22 h11) (R e23 h13);
let h18:=f1 (L e43 h14) (L e24 h7);
let h21:=f0 (L e36 h10) (L e25 h7);
let h0:=f2 (R e3 h21) (R e1 h18);
let h4:=f1 (R e15 h9) (L e0 h0);
let h20:=f0 (L e35 h10) (L e2 h0);
B (R e14 h20) (R e11 h4) (R e12 h5))) (fun h9=>let h4:=f1 (R e16 h14) (R e15 h9);
let h5:=f0 (R e17 h6) (R e18 h9);
let h22:=f1 (L e7 h1) (L e31 h9);
let h3:=f2 (R e12 h5) (R e11 h4);
let h16:=f0 (L e21 h6) (L e13 h3);
let h20:=f0 (L e35 h10) (L e14 h3);
let h0:=f2 (R e2 h20) (R e0 h4);
let h18:=f1 (L e43 h14) (L e1 h0);
let h21:=f0 (L e36 h10) (L e3 h0);
let h7:=f2 (R e25 h21) (R e24 h18);
let h11:=f0 (L e32 h10) (L e22 h7);
let h13:=f1 (L e19 h5) (L e23 h7);
B (L e37 h11) (L e40 h13) (L e30 h9))) (fun h17=>let h2:=f0 (R e8 h10) (R e10 h17);
let h12:=f0 (L e33 h10) (R e38 h17);
s12 (L e39 h12) (fun h19=>let h9:=f0 (R e30 h19) (R e29 h17);
let h5:=f2 (R e18 h9) (R e17 h6);
let h13:=f0 (R e40 h19) (L e19 h5);
let h8:=f2 (R e26 h13) (L e20 h6);
let h18:=f1 (L e43 h14) (L e28 h8);
let h7:=f2 (R e23 h13) (R e24 h18);
let h11:=f0 (L e32 h10) (L e22 h7);
let h21:=f0 (L e36 h10) (L e25 h7);
let h0:=f2 (R e3 h21) (R e1 h18);
let h4:=f1 (R e15 h9) (L e0 h0);
let h20:=f0 (L e35 h10) (L e2 h0);
B (R e14 h20) (R e11 h4) (R e12 h5)) (fun h19=>let h11:=f0 (L e32 h10) (R e37 h19);
s12 (R e22 h11) (fun h7=>let h13:=f0 (L e23 h7) (R e40 h19);
let h18:=f2 (L e43 h14) (L e24 h7);
let h5:=f2 (R e19 h13) (R e17 h6);
B (R e26 h13) (L e20 h6) (R e28 h18)) (fun h7=>let h18:=f1 (L e43 h14) (L e24 h7);
let h21:=f0 (L e36 h10) (L e25 h7);
let h0:=f2 (R e3 h21) (R e1 h18);
let h4:=f1 (R e16 h14) (L e0 h0);
let h9:=f0 (L e15 h4) (R e29 h17);
let h20:=f0 (L e35 h10) (L e2 h0);
let h3:=f2 (R e14 h20) (R e11 h4);
B (R e18 h9) (R e17 h6) (L e12 h3))))) (fun h14=>let h22:=f1 (L e7 h1) (L e44 h14);
s02 (R e31 h22) (fun h9=>let h4:=f1 (R e15 h9) (R e16 h14);
let h5:=f2 (R e18 h9) (R e17 h6);
let h17:=f1 (L e29 h9) (L e42 h14);
let h3:=f0 (R e11 h4) (R e12 h5);
let h16:=f2 (L e13 h3) (L e21 h6);
let h20:=f2 (L e14 h3) (L e35 h10);
let h0:=f0 (R e0 h4) (R e2 h20);
let h18:=f1 (L e1 h0) (L e43 h14);
let h21:=f2 (L e3 h0) (L e36 h10);
let h7:=f0 (R e24 h18) (R e25 h21);
let h11:=f2 (L e22 h7) (L e32 h10);
let h13:=f1 (L e23 h7) (L e19 h5);
B (L e30 h9) (L e40 h13) (L e37 h11)) (fun h9=>let h5:=f0 (R e17 h6) (R e18 h9);
s12 (L e19 h5) (fun h13=>let h19:=f0 (L e40 h13) (L e30 h9);
let h11:=f2 (R e37 h19) (L e32 h10);
let h12:=f2 (R e39 h19) (L e33 h10);
let h7:=f0 (R e23 h13) (R e22 h11);
let h18:=f1 (L e24 h7) (L e43 h14);
let h21:=f2 (L e25 h7) (L e36 h10);
let h0:=f0 (R e1 h18) (R e3 h21);
let h4:=f1 (L e0 h0) (R e15 h9);
let h20:=f2 (L e2 h0) (L e35 h10);
B (R e12 h5) (R e11 h4) (R e14 h20)) (fun h13=>let h8:=f0 (L e20 h6) (R e26 h13);
let h18:=f1 (L e28 h8) (L e43 h14);
let h7:=f0 (R e24 h18) (R e23 h13);
let h11:=f2 (L e22 h7) (L e32 h10);
let h21:=f2 (L e25 h7) (L e36 h10);
let h0:=f0 (R e1 h18) (R e3 h21);
let h4:=f1 (L e0 h0) (R e15 h9);
let h20:=f2 (L e2 h0) (L e35 h10);
B (R e12 h5) (R e11 h4) (R e14 h20))))) (fun h15=>let h2:=f0 (R e8 h10) (R e9 h15);
let h8:=f0 (L e20 h6) (R e27 h15);
s01 (R e41 h15) (fun h14=>s02 (R e17 h6) (fun h5=>s12 (L e18 h5) (fun h9=>let h4:=f2 (R e16 h14) (R e15 h9);
let h17:=f2 (L e10 h2) (L e29 h9);
let h22:=f2 (L e7 h1) (L e31 h9);
let h3:=f1 (R e12 h5) (R e11 h4);
let h12:=f0 (L e33 h10) (R e38 h17);
let h19:=f2 (L e39 h12) (L e30 h9);
let h11:=f0 (L e32 h10) (R e37 h19);
let h13:=f1 (L e19 h5) (R e40 h19);
let h7:=f2 (R e22 h11) (R e23 h13);
let h18:=f1 (L e28 h8) (L e24 h7);
let h21:=f0 (L e36 h10) (L e25 h7);
B (R e3 h21) (R e1 h18) (R e0 h4)) (fun h9=>let h4:=f1 (R e16 h14) (R e15 h9);
let h17:=f1 (L e10 h2) (L e29 h9);
let h22:=f1 (L e7 h1) (L e31 h9);
let h3:=f2 (R e12 h5) (R e11 h4);
let h16:=f0 (L e21 h6) (L e13 h3);
let h20:=f0 (L e35 h10) (L e14 h3);
let h0:=f2 (R e2 h20) (R e0 h4);
let h18:=f1 (L e28 h8) (L e1 h0);
let h21:=f0 (L e36 h10) (L e3 h0);
let h7:=f2 (R e25 h21) (R e24 h18);
let h11:=f0 (L e32 h10) (L e22 h7);
let h13:=f1 (L e19 h5) (L e23 h7);
B (L e37 h11) (L e40 h13) (L e30 h9))) (fun h5=>let h13:=f1 (L e26 h8) (L e19 h5);
s01 (L e18 h5) (fun h9=>let h19:=f2 (L e30 h9) (L e40 h13);
let h11:=f0 (L e32 h10) (R e37 h19);
let h12:=f0 (L e33 h10) (R e39 h19);
let h7:=f2 (R e22 h11) (R e23 h13);
let h18:=f1 (L e28 h8) (L e24 h7);
let h21:=f0 (L e36 h10) (L e25 h7);
let h0:=f2 (R e3 h21) (R e1 h18);
let h4:=f1 (R e15 h9) (L e0 h0);
let h20:=f0 (L e35 h10) (L e2 h0);
B (R e14 h20) (R e11 h4) (R e12 h5)) (fun h9=>let h4:=f2 (R e16 h14) (R e15 h9);
let h17:=f2 (L e10 h2) (L e29 h9);
let h22:=f2 (L e7 h1) (L e31 h9);
let h12:=f0 (L e33 h10) (R e38 h17);
let h19:=f2 (L e39 h12) (L e30 h9);
let h11:=f0 (L e32 h10) (R e37 h19);
let h7:=f2 (R e22 h11) (R e23 h13);
let h18:=f1 (L e28 h8) (L e24 h7);
let h21:=f0 (L e36 h10) (L e25 h7);
B (R e3 h21) (R e1 h18) (R e0 h4)))) (fun h14=>let h17:=f2 (L e10 h2) (L e42 h14);
let h18:=f2 (L e28 h8) (L e43 h14);
let h22:=f2 (L e7 h1) (L e44 h14);
let h12:=f0 (L e33 h10) (R e38 h17);
s01 (R e29 h17) (fun h9=>let h4:=f2 (R e15 h9) (R e16 h14);
let h5:=f2 (R e18 h9) (R e17 h6);
let h13:=f1 (L e26 h8) (L e19 h5);
let h19:=f2 (L e30 h9) (L e40 h13);
let h7:=f0 (R e23 h13) (R e24 h18);
B (L e22 h7) (L e32 h10) (R e37 h19)) (fun h9=>let h19:=f2 (L e39 h12) (L e30 h9);
let h11:=f0 (L e32 h10) (R e37 h19);
let h13:=f1 (L e26 h8) (R e40 h19);
B (R e22 h11) (R e23 h13) (R e24 h18))))) (fun h6=>let h16:=f0 (L e34 h10) (L e21 h6);
s12 (R e13 h16) (fun h3=>let h5:=f0 (L e12 h3) (R e17 h6);
s12 (L e18 h5) (fun h9=>let h22:=f2 (L e7 h1) (L e31 h9);
s01 (R e44 h22) (fun h14=>let h4:=f2 (R e16 h14) (L e11 h3);
let h17:=f2 (L e42 h14) (L e29 h9);
let h2:=f0 (R e8 h10) (R e10 h17);
let h12:=f0 (L e33 h10) (R e38 h17);
let h19:=f2 (L e39 h12) (L e30 h9);
let h11:=f0 (L e32 h10) (R e37 h19);
let h13:=f1 (L e19 h5) (R e40 h19);
let h7:=f2 (R e22 h11) (R e23 h13);
let h8:=f0 (R e26 h13) (L e20 h6);
let h18:=f1 (L e28 h8) (L e24 h7);
let h21:=f0 (L e36 h10) (L e25 h7);
B (R e3 h21) (R e1 h18) (R e0 h4)) (fun h14=>let h15:=f2 (L e6 h1) (L e41 h14);
let h2:=f0 (R e8 h10) (R e9 h15);
let h17:=f2 (L e10 h2) (L e29 h9);
let h12:=f0 (L e33 h10) (R e38 h17);
let h19:=f2 (L e39 h12) (L e30 h9);
let h11:=f0 (L e32 h10) (R e37 h19);
let h13:=f1 (L e19 h5) (R e40 h19);
let h7:=f2 (R e22 h11) (R e23 h13);
let h8:=f0 (R e26 h13) (L e20 h6);
B (L e28 h8) (L e43 h14) (L e24 h7))) (fun h9=>let h4:=f0 (L e11 h3) (R e15 h9);
let h22:=f1 (L e7 h1) (L e31 h9);
let h14:=f2 (L e16 h4) (R e44 h22);
let h15:=f1 (L e6 h1) (L e41 h14);
let h8:=f0 (R e27 h15) (L e20 h6);
let h18:=f1 (L e28 h8) (L e43 h14);
let h0:=f2 (R e0 h4) (R e1 h18);
let h20:=f0 (L e14 h3) (L e2 h0);
let h21:=f0 (L e36 h10) (L e3 h0);
let h7:=f2 (R e25 h21) (R e24 h18);
let h11:=f0 (L e32 h10) (L e22 h7);
let h13:=f1 (L e19 h5) (L e23 h7);
B (L e37 h11) (L e40 h13) (L e30 h9))) (fun h3=>let h20:=f0 (L e35 h10) (L e14 h3);
s12 (R e2 h20) (fun h0=>let h4:=f0 (L e0 h0) (L e11 h3);
s12 (L e15 h4) (fun h9=>let h5:=f0 (R e18 h9) (L e12 h3);
let h22:=f2 (L e7 h1) (L e31 h9);
let h14:=f1 (L e16 h4) (R e44 h22);
let h15:=f2 (L e6 h1) (L e41 h14);
let h2:=f0 (R e8 h10) (R e9 h15);
let h17:=f2 (L e10 h2) (L e29 h9);
let h12:=f0 (L e33 h10) (R e38 h17);
let h19:=f2 (L e39 h12) (L e30 h9);
let h11:=f0 (L e32 h10) (R e37 h19);
let h13:=f1 (L e19 h5) (R e40 h19);
let h7:=f2 (R e22 h11) (R e23 h13);
let h8:=f0 (R e26 h13) (L e20 h6);
B (L e28 h8) (L e1 h0) (L e24 h7)) (fun h9=>let h22:=f1 (L e7 h1) (L e31 h9);
let h14:=f2 (L e16 h4) (R e44 h22);
let h15:=f1 (L e6 h1) (L e41 h14);
let h18:=f0 (L e1 h0) (L e43 h14);
B (R e28 h18) (R e27 h15) (L e20 h6))) (fun h0=>let h21:=f0 (L e36 h10) (L e3 h0);
s01 (L e20 h6) (fun h8=>let h18:=f1 (L e28 h8) (L e1 h0);
let h7:=f2 (R e25 h21) (R e24 h18);
let h11:=f0 (L e32 h10) (L e22 h7);
let h13:=f1 (L e26 h8) (L e23 h7);
let h19:=f2 (L e37 h11) (L e40 h13);
let h5:=f0 (R e19 h13) (L e12 h3);
let h9:=f1 (L e18 h5) (R e30 h19);
let h12:=f0 (L e33 h10) (R e39 h19);
let h17:=f2 (L e38 h12) (L e29 h9);
let h22:=f2 (L e7 h1) (L e31 h9);
let h2:=f0 (R e8 h10) (R e10 h17);
let h4:=f0 (R e15 h9) (L e0 h0);
B (L e16 h4) (R e43 h18) (R e42 h17)) (fun h8=>let h15:=f2 (L e6 h1) (L e27 h8);
let h18:=f0 (L e28 h8) (L e1 h0);
let h2:=f0 (R e8 h10) (R e9 h15);
let h14:=f1 (R e43 h18) (R e41 h15);
let h17:=f2 (L e10 h2) (L e42 h14);
let h22:=f2 (L e7 h1) (L e44 h14);
let h4:=f0 (R e16 h14) (L e0 h0);
let h9:=f1 (L e15 h4) (R e29 h17);
let h12:=f0 (L e33 h10) (R e38 h17);
let h19:=f2 (L e39 h12) (L e30 h9);
let h5:=f0 (R e18 h9) (L e12 h3);
let h11:=f0 (L e32 h10) (R e37 h19);
B (L e19 h5) (L e26 h8) (R e40 h19)))))
  )
