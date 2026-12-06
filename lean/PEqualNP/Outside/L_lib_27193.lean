theorem PEqualNP.Outside.L_lib_27193 : (∀ (E : List (Nat × Nat)),
  E = [(0, 6), (0, 7), (0, 12), (0, 18), (1, 8), (1, 13), (1, 15), (1, 16), (2, 4), (2, 6), (2, 7), (3, 8), (3, 13), (3, 17), (4, 9), (4, 10), (4, 12), (4, 17), (4, 18), (5, 6), (5, 11), (5, 18), (5, 19), (6, 9), (7, 11), (7, 19), (8, 13), (8, 14), (8, 15), (9, 19), (10, 14), (10, 15), (10, 16), (11, 13), (12, 19), (13, 16), (14, 17)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 8) (col 13) (col v)
  have e0 : c 0 ≠ c 6 := perm_ne he26 he0
  have e1 : c 0 ≠ c 7 := perm_ne he26 he1
  have e2 : c 0 ≠ c 12 := perm_ne he26 he2
  have e3 : c 0 ≠ c 18 := perm_ne he26 he3
  have e4 : c 1 ≠ c 8 := perm_ne he26 he4
  have e5 : c 1 ≠ c 13 := perm_ne he26 he5
  have e6 : c 1 ≠ c 15 := perm_ne he26 he6
  have e7 : c 1 ≠ c 16 := perm_ne he26 he7
  have e8 : c 2 ≠ c 4 := perm_ne he26 he8
  have e9 : c 2 ≠ c 6 := perm_ne he26 he9
  have e10 : c 2 ≠ c 7 := perm_ne he26 he10
  have e11 : c 3 ≠ c 8 := perm_ne he26 he11
  have e12 : c 3 ≠ c 13 := perm_ne he26 he12
  have e13 : c 3 ≠ c 17 := perm_ne he26 he13
  have e14 : c 4 ≠ c 9 := perm_ne he26 he14
  have e15 : c 4 ≠ c 10 := perm_ne he26 he15
  have e16 : c 4 ≠ c 12 := perm_ne he26 he16
  have e17 : c 4 ≠ c 17 := perm_ne he26 he17
  have e18 : c 4 ≠ c 18 := perm_ne he26 he18
  have e19 : c 5 ≠ c 6 := perm_ne he26 he19
  have e20 : c 5 ≠ c 11 := perm_ne he26 he20
  have e21 : c 5 ≠ c 18 := perm_ne he26 he21
  have e22 : c 5 ≠ c 19 := perm_ne he26 he22
  have e23 : c 6 ≠ c 9 := perm_ne he26 he23
  have e24 : c 7 ≠ c 11 := perm_ne he26 he24
  have e25 : c 7 ≠ c 19 := perm_ne he26 he25
  have e27 : c 8 ≠ c 14 := perm_ne he26 he27
  have e28 : c 8 ≠ c 15 := perm_ne he26 he28
  have e29 : c 9 ≠ c 19 := perm_ne he26 he29
  have e30 : c 10 ≠ c 14 := perm_ne he26 he30
  have e31 : c 10 ≠ c 15 := perm_ne he26 he31
  have e32 : c 10 ≠ c 16 := perm_ne he26 he32
  have e33 : c 11 ≠ c 13 := perm_ne he26 he33
  have e34 : c 12 ≠ c 19 := perm_ne he26 he34
  have e35 : c 13 ≠ c 16 := perm_ne he26 he35
  have e36 : c 14 ≠ c 17 := perm_ne he26 he36
  have h8 : c 8 = 0 := perm_a _ _
  have h13 : c 13 = 1 := perm_b he26
  exact (
let h1:=f2 (R e4 h8) (R e5 h13);
let h3:=f2 (R e11 h8) (R e12 h13);
let h15:=f1 (L e28 h8) (L e6 h1);
let h16:=f0 (L e35 h13) (L e7 h1);
let h10:=f2 (R e32 h16) (R e31 h15);
let h14:=f1 (L e27 h8) (L e30 h10);
let h17:=f0 (L e36 h14) (L e13 h3);
let h4:=f1 (R e17 h17) (R e15 h10);
s02 (R e8 h4) (fun h2=>s12 (L e9 h2) (fun h6=>s02 (R e0 h6) (fun h0=>let h12:=f2 (L e2 h0) (L e16 h4);
let h18:=f2 (L e3 h0) (L e18 h4);
let h5:=f0 (R e19 h6) (R e21 h18);
let h11:=f2 (L e20 h5) (R e33 h13);
let h19:=f1 (L e22 h5) (L e34 h12);
B (L e1 h0) (R e25 h19) (R e24 h11)) (fun h0=>let h7:=f1 (L e10 h2) (L e1 h0);
let h12:=f0 (L e16 h4) (L e2 h0);
let h18:=f0 (L e18 h4) (L e3 h0);
let h19:=f2 (L e34 h12) (L e25 h7);
B (R e21 h18) (R e19 h6) (R e22 h19))) (fun h6=>let h9:=f0 (L e14 h4) (L e23 h6);
s01 (R e0 h6) (fun h0=>let h12:=f2 (L e2 h0) (L e16 h4);
let h18:=f2 (L e3 h0) (L e18 h4);
let h19:=f1 (L e29 h9) (L e34 h12);
let h5:=f0 (R e22 h19) (R e19 h6);
let h7:=f2 (L e1 h0) (R e25 h19);
B (L e20 h5) (R e33 h13) (L e24 h7)) (fun h0=>let h7:=f2 (L e10 h2) (L e1 h0);
let h11:=f0 (R e33 h13) (L e24 h7);
let h19:=f1 (L e29 h9) (L e25 h7);
B (R e20 h11) (R e22 h19) (R e19 h6)))) (fun h2=>s01 (L e9 h2) (fun h6=>let h9:=f2 (L e23 h6) (L e14 h4);
s12 (R e0 h6) (fun h0=>let h7:=f0 (L e1 h0) (L e10 h2);
let h11:=f2 (L e24 h7) (R e33 h13);
let h19:=f1 (L e25 h7) (L e29 h9);
B (R e19 h6) (R e22 h19) (R e20 h11)) (fun h0=>let h12:=f0 (L e16 h4) (L e2 h0);
let h18:=f0 (L e18 h4) (L e3 h0);
let h19:=f1 (L e34 h12) (L e29 h9);
let h5:=f2 (R e19 h6) (R e22 h19);
let h7:=f0 (R e25 h19) (L e1 h0);
B (L e24 h7) (R e33 h13) (L e20 h5))) (fun h6=>s02 (R e0 h6) (fun h0=>let h7:=f1 (L e1 h0) (L e10 h2);
let h12:=f2 (L e2 h0) (L e16 h4);
let h18:=f2 (L e3 h0) (L e18 h4);
let h19:=f0 (L e25 h7) (L e34 h12);
B (R e22 h19) (R e19 h6) (R e21 h18)) (fun h0=>let h12:=f0 (L e16 h4) (L e2 h0);
let h18:=f0 (L e18 h4) (L e3 h0);
let h5:=f2 (R e21 h18) (R e19 h6);
let h11:=f0 (R e33 h13) (L e20 h5);
let h19:=f1 (L e34 h12) (L e22 h5);
B (R e24 h11) (R e25 h19) (L e1 h0))))
  )
