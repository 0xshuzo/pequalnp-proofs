import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27612 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 9), (0, 17), (0, 30), (0, 32), (1, 21), (1, 27), (1, 34), (2, 12), (2, 24), (2, 36), (2, 45), (3, 28), (3, 41), (3, 42), (3, 44), (3, 47), (4, 12), (4, 13), (4, 16), (4, 24), (4, 31), (4, 33), (4, 37), (4, 40), (4, 44), (5, 20), (5, 26), (5, 31), (5, 33), (6, 18), (6, 21), (6, 34), (7, 16), (7, 20), (7, 31), (7, 41), (7, 43), (8, 28), (8, 37), (8, 44), (8, 47), (9, 21), (9, 24), (9, 29), (10, 11), (10, 22), (10, 29), (10, 46), (11, 23), (11, 27), (11, 35), (12, 42), (12, 48), (13, 19), (13, 41), (13, 42), (14, 24), (14, 36), (14, 39), (14, 40), (15, 21), (15, 25), (15, 30), (16, 23), (17, 22), (17, 29), (17, 48), (18, 25), (18, 30), (18, 32), (19, 27), (19, 34), (19, 38), (19, 43), (19, 50), (20, 36), (20, 39), (21, 22), (21, 32), (21, 35), (21, 38), (21, 43), (21, 46), (21, 48), (23, 44), (23, 47), (25, 34), (25, 38), (26, 28), (26, 39), (26, 41), (27, 46), (27, 50), (28, 49), (29, 35), (30, 31), (30, 48), (33, 41), (36, 43), (37, 49), (39, 49), (40, 49), (42, 45), (43, 45), (43, 50), (45, 47)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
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
  have ⟨he45, h⟩ := mem_step h
  have ⟨he46, h⟩ := mem_step h
  have ⟨he47, h⟩ := mem_step h
  have ⟨he48, h⟩ := mem_step h
  have ⟨he49, h⟩ := mem_step h
  have ⟨he50, h⟩ := mem_step h
  have ⟨he51, h⟩ := mem_step h
  have ⟨he52, h⟩ := mem_step h
  have ⟨he53, h⟩ := mem_step h
  have ⟨he54, h⟩ := mem_step h
  have ⟨he55, h⟩ := mem_step h
  have ⟨he56, h⟩ := mem_step h
  have ⟨he57, h⟩ := mem_step h
  have ⟨he58, h⟩ := mem_step h
  have ⟨he59, h⟩ := mem_step h
  have ⟨he60, h⟩ := mem_step h
  have ⟨he61, h⟩ := mem_step h
  have ⟨he62, h⟩ := mem_step h
  have ⟨he63, h⟩ := mem_step h
  have ⟨he64, h⟩ := mem_step h
  have ⟨he65, h⟩ := mem_step h
  have ⟨he66, h⟩ := mem_step h
  have ⟨he67, h⟩ := mem_step h
  have ⟨he68, h⟩ := mem_step h
  have ⟨he69, h⟩ := mem_step h
  have ⟨he70, h⟩ := mem_step h
  have ⟨he71, h⟩ := mem_step h
  have ⟨he72, h⟩ := mem_step h
  have ⟨he73, h⟩ := mem_step h
  have ⟨he74, h⟩ := mem_step h
  have ⟨he75, h⟩ := mem_step h
  have ⟨he76, h⟩ := mem_step h
  have ⟨he77, h⟩ := mem_step h
  have ⟨he78, h⟩ := mem_step h
  have ⟨he79, h⟩ := mem_step h
  have ⟨he80, h⟩ := mem_step h
  have ⟨he81, h⟩ := mem_step h
  have ⟨he82, h⟩ := mem_step h
  have ⟨he83, h⟩ := mem_step h
  have ⟨he84, h⟩ := mem_step h
  have ⟨he85, h⟩ := mem_step h
  have ⟨he86, h⟩ := mem_step h
  have ⟨he87, h⟩ := mem_step h
  have ⟨he88, h⟩ := mem_step h
  have ⟨he89, h⟩ := mem_step h
  have ⟨he90, h⟩ := mem_step h
  have ⟨he91, h⟩ := mem_step h
  have ⟨he92, h⟩ := mem_step h
  have ⟨he93, h⟩ := mem_step h
  have ⟨he94, h⟩ := mem_step h
  have ⟨he95, h⟩ := mem_step h
  have ⟨he96, h⟩ := mem_step h
  have ⟨he97, h⟩ := mem_step h
  have ⟨he98, h⟩ := mem_step h
  have ⟨he99, h⟩ := mem_step h
  have ⟨he100, h⟩ := mem_step h
  have ⟨he101, h⟩ := mem_step h
  have ⟨he102, h⟩ := mem_step h
  have ⟨he103, h⟩ := mem_step h
  have ⟨he104, h⟩ := mem_step h
  have ⟨he105, h⟩ := mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 15) (col 21) (col v)
  have e0 : c 0 ≠ c 9 := perm_ne he60 he0
  have e1 : c 0 ≠ c 17 := perm_ne he60 he1
  have e2 : c 0 ≠ c 30 := perm_ne he60 he2
  have e3 : c 0 ≠ c 32 := perm_ne he60 he3
  have e4 : c 1 ≠ c 21 := perm_ne he60 he4
  have e5 : c 1 ≠ c 27 := perm_ne he60 he5
  have e6 : c 1 ≠ c 34 := perm_ne he60 he6
  have e7 : c 2 ≠ c 12 := perm_ne he60 he7
  have e8 : c 2 ≠ c 24 := perm_ne he60 he8
  have e9 : c 2 ≠ c 36 := perm_ne he60 he9
  have e10 : c 2 ≠ c 45 := perm_ne he60 he10
  have e11 : c 3 ≠ c 28 := perm_ne he60 he11
  have e12 : c 3 ≠ c 41 := perm_ne he60 he12
  have e13 : c 3 ≠ c 42 := perm_ne he60 he13
  have e14 : c 3 ≠ c 44 := perm_ne he60 he14
  have e15 : c 3 ≠ c 47 := perm_ne he60 he15
  have e16 : c 4 ≠ c 12 := perm_ne he60 he16
  have e17 : c 4 ≠ c 13 := perm_ne he60 he17
  have e18 : c 4 ≠ c 16 := perm_ne he60 he18
  have e19 : c 4 ≠ c 24 := perm_ne he60 he19
  have e20 : c 4 ≠ c 31 := perm_ne he60 he20
  have e21 : c 4 ≠ c 33 := perm_ne he60 he21
  have e22 : c 4 ≠ c 37 := perm_ne he60 he22
  have e23 : c 4 ≠ c 40 := perm_ne he60 he23
  have e24 : c 4 ≠ c 44 := perm_ne he60 he24
  have e25 : c 5 ≠ c 20 := perm_ne he60 he25
  have e26 : c 5 ≠ c 26 := perm_ne he60 he26
  have e27 : c 5 ≠ c 31 := perm_ne he60 he27
  have e28 : c 5 ≠ c 33 := perm_ne he60 he28
  have e29 : c 6 ≠ c 18 := perm_ne he60 he29
  have e30 : c 6 ≠ c 21 := perm_ne he60 he30
  have e31 : c 6 ≠ c 34 := perm_ne he60 he31
  have e32 : c 7 ≠ c 16 := perm_ne he60 he32
  have e33 : c 7 ≠ c 20 := perm_ne he60 he33
  have e34 : c 7 ≠ c 31 := perm_ne he60 he34
  have e35 : c 7 ≠ c 41 := perm_ne he60 he35
  have e36 : c 7 ≠ c 43 := perm_ne he60 he36
  have e37 : c 8 ≠ c 28 := perm_ne he60 he37
  have e38 : c 8 ≠ c 37 := perm_ne he60 he38
  have e39 : c 8 ≠ c 44 := perm_ne he60 he39
  have e40 : c 8 ≠ c 47 := perm_ne he60 he40
  have e41 : c 9 ≠ c 21 := perm_ne he60 he41
  have e42 : c 9 ≠ c 24 := perm_ne he60 he42
  have e43 : c 9 ≠ c 29 := perm_ne he60 he43
  have e44 : c 10 ≠ c 11 := perm_ne he60 he44
  have e45 : c 10 ≠ c 22 := perm_ne he60 he45
  have e46 : c 10 ≠ c 29 := perm_ne he60 he46
  have e47 : c 10 ≠ c 46 := perm_ne he60 he47
  have e48 : c 11 ≠ c 23 := perm_ne he60 he48
  have e49 : c 11 ≠ c 27 := perm_ne he60 he49
  have e50 : c 11 ≠ c 35 := perm_ne he60 he50
  have e51 : c 12 ≠ c 42 := perm_ne he60 he51
  have e52 : c 12 ≠ c 48 := perm_ne he60 he52
  have e53 : c 13 ≠ c 19 := perm_ne he60 he53
  have e54 : c 13 ≠ c 41 := perm_ne he60 he54
  have e55 : c 13 ≠ c 42 := perm_ne he60 he55
  have e56 : c 14 ≠ c 24 := perm_ne he60 he56
  have e57 : c 14 ≠ c 36 := perm_ne he60 he57
  have e58 : c 14 ≠ c 39 := perm_ne he60 he58
  have e59 : c 14 ≠ c 40 := perm_ne he60 he59
  have e61 : c 15 ≠ c 25 := perm_ne he60 he61
  have e62 : c 15 ≠ c 30 := perm_ne he60 he62
  have e63 : c 16 ≠ c 23 := perm_ne he60 he63
  have e64 : c 17 ≠ c 22 := perm_ne he60 he64
  have e65 : c 17 ≠ c 29 := perm_ne he60 he65
  have e66 : c 17 ≠ c 48 := perm_ne he60 he66
  have e67 : c 18 ≠ c 25 := perm_ne he60 he67
  have e68 : c 18 ≠ c 30 := perm_ne he60 he68
  have e69 : c 18 ≠ c 32 := perm_ne he60 he69
  have e70 : c 19 ≠ c 27 := perm_ne he60 he70
  have e71 : c 19 ≠ c 34 := perm_ne he60 he71
  have e72 : c 19 ≠ c 38 := perm_ne he60 he72
  have e73 : c 19 ≠ c 43 := perm_ne he60 he73
  have e74 : c 19 ≠ c 50 := perm_ne he60 he74
  have e75 : c 20 ≠ c 36 := perm_ne he60 he75
  have e76 : c 20 ≠ c 39 := perm_ne he60 he76
  have e77 : c 21 ≠ c 22 := perm_ne he60 he77
  have e78 : c 21 ≠ c 32 := perm_ne he60 he78
  have e79 : c 21 ≠ c 35 := perm_ne he60 he79
  have e80 : c 21 ≠ c 38 := perm_ne he60 he80
  have e81 : c 21 ≠ c 43 := perm_ne he60 he81
  have e82 : c 21 ≠ c 46 := perm_ne he60 he82
  have e83 : c 21 ≠ c 48 := perm_ne he60 he83
  have e84 : c 23 ≠ c 44 := perm_ne he60 he84
  have e85 : c 23 ≠ c 47 := perm_ne he60 he85
  have e86 : c 25 ≠ c 34 := perm_ne he60 he86
  have e87 : c 25 ≠ c 38 := perm_ne he60 he87
  have e88 : c 26 ≠ c 28 := perm_ne he60 he88
  have e89 : c 26 ≠ c 39 := perm_ne he60 he89
  have e90 : c 26 ≠ c 41 := perm_ne he60 he90
  have e91 : c 27 ≠ c 46 := perm_ne he60 he91
  have e92 : c 27 ≠ c 50 := perm_ne he60 he92
  have e93 : c 28 ≠ c 49 := perm_ne he60 he93
  have e94 : c 29 ≠ c 35 := perm_ne he60 he94
  have e95 : c 30 ≠ c 31 := perm_ne he60 he95
  have e96 : c 30 ≠ c 48 := perm_ne he60 he96
  have e97 : c 33 ≠ c 41 := perm_ne he60 he97
  have e98 : c 36 ≠ c 43 := perm_ne he60 he98
  have e99 : c 37 ≠ c 49 := perm_ne he60 he99
  have e100 : c 39 ≠ c 49 := perm_ne he60 he100
  have e101 : c 40 ≠ c 49 := perm_ne he60 he101
  have e102 : c 42 ≠ c 45 := perm_ne he60 he102
  have e103 : c 43 ≠ c 45 := perm_ne he60 he103
  have e104 : c 43 ≠ c 50 := perm_ne he60 he104
  have e105 : c 45 ≠ c 47 := perm_ne he60 he105
  have h15 : c 15 = 0 := perm_a _ _
  have h21 : c 21 = 1 := perm_b he60
  exact (
s12 (L e61 h15) (fun h25=>s02 (R e4 h21) (fun h1=>let h34:=f2 (L e6 h1) (L e86 h25);
let h6:=f0 (R e30 h21) (R e31 h34);
let h18:=f2 (L e29 h6) (R e67 h25);
let h30:=f1 (L e62 h15) (L e68 h18);
let h32:=f0 (L e78 h21) (L e69 h18);
let h0:=f2 (R e3 h32) (R e2 h30);
let h9:=f0 (R e41 h21) (L e0 h0);
s12 (L e5 h1) (fun h27=>let h19:=f0 (R e70 h27) (R e71 h34);
let h38:=f2 (L e72 h19) (L e80 h21);
let h43:=f2 (L e73 h19) (L e81 h21);
B (L e74 h19) (L e92 h27) (L e104 h43)) (fun h27=>let h46:=f0 (L e82 h21) (L e91 h27);
s12 (R e47 h46) (fun h10=>let h11:=f0 (L e44 h10) (R e49 h27);
let h29:=f2 (L e43 h9) (L e46 h10);
B (L e50 h11) (L e79 h21) (L e94 h29)) (fun h10=>let h22:=f0 (L e77 h21) (L e45 h10);
let h17:=f1 (R e64 h22) (L e1 h0);
B (L e43 h9) (L e65 h17) (L e46 h10)))) (fun h1=>let h34:=f0 (L e86 h25) (L e6 h1);
let h6:=f2 (R e31 h34) (R e30 h21);
let h18:=f0 (R e67 h25) (L e29 h6);
let h32:=f2 (L e69 h18) (L e78 h21);
s01 (L e5 h1) (fun h27=>let h46:=f2 (L e91 h27) (L e82 h21);
s01 (R e3 h32) (fun h0=>let h9:=f2 (L e0 h0) (R e41 h21);
s01 (R e47 h46) (fun h10=>let h22:=f2 (L e45 h10) (L e77 h21);
let h17:=f1 (L e1 h0) (R e64 h22);
B (L e46 h10) (L e65 h17) (L e43 h9)) (fun h10=>let h11:=f2 (R e49 h27) (L e44 h10);
let h29:=f0 (L e46 h10) (L e43 h9);
B (L e94 h29) (L e79 h21) (L e50 h11))) (fun h0=>let h30:=f2 (L e62 h15) (L e2 h0);
let h48:=f0 (L e83 h21) (L e96 h30);
let h17:=f2 (R e66 h48) (L e1 h0);
let h22:=f0 (L e77 h21) (L e64 h17);
let h10:=f1 (R e45 h22) (R e47 h46);
let h11:=f2 (R e49 h27) (L e44 h10);
let h29:=f0 (L e46 h10) (L e65 h17);
B (L e94 h29) (L e79 h21) (L e50 h11))) (fun h27=>let h19:=f2 (R e71 h34) (R e70 h27);
let h38:=f0 (L e80 h21) (L e72 h19);
let h43:=f0 (L e81 h21) (L e73 h19);
B (L e104 h43) (L e92 h27) (L e74 h19)))) (fun h25=>let h38:=f0 (L e80 h21) (L e87 h25);
s02 (R e4 h21) (fun h1=>let h34:=f1 (L e6 h1) (L e86 h25);
let h19:=f2 (R e72 h38) (R e71 h34);
let h27:=f1 (L e5 h1) (L e70 h19);
let h43:=f0 (L e81 h21) (L e73 h19);
B (L e104 h43) (L e92 h27) (L e74 h19)) (fun h1=>s01 (L e5 h1) (fun h27=>let h46:=f2 (L e91 h27) (L e82 h21);
s02 (L e77 h21) (fun h22=>let h10:=f1 (R e45 h22) (R e47 h46);
let h11:=f2 (R e49 h27) (L e44 h10);
let h35:=f0 (L e79 h21) (L e50 h11);
let h29:=f2 (R e94 h35) (L e46 h10);
let h9:=f0 (R e41 h21) (R e43 h29);
let h17:=f1 (R e64 h22) (R e65 h29);
let h0:=f2 (R e0 h9) (R e1 h17);
let h30:=f1 (L e62 h15) (L e2 h0);
let h18:=f0 (R e68 h30) (R e67 h25);
B (L e69 h18) (L e78 h21) (L e3 h0)) (fun h22=>s12 (L e62 h15) (fun h30=>let h18:=f0 (R e68 h30) (R e67 h25);
let h6:=f2 (R e29 h18) (R e30 h21);
let h32:=f2 (L e69 h18) (L e78 h21);
let h0:=f0 (R e2 h30) (R e3 h32);
let h9:=f2 (L e0 h0) (R e41 h21);
let h17:=f1 (L e1 h0) (R e64 h22);
let h29:=f0 (L e65 h17) (L e43 h9);
let h10:=f1 (R e46 h29) (R e45 h22);
let h11:=f2 (R e49 h27) (L e44 h10);
B (L e94 h29) (L e79 h21) (L e50 h11)) (fun h30=>let h48:=f0 (L e83 h21) (L e96 h30);
let h17:=f1 (R e66 h48) (R e64 h22);
let h0:=f0 (R e1 h17) (R e2 h30);
let h9:=f2 (L e0 h0) (R e41 h21);
let h29:=f0 (L e65 h17) (L e43 h9);
let h10:=f1 (R e46 h29) (R e45 h22);
let h11:=f2 (R e49 h27) (L e44 h10);
B (L e94 h29) (L e79 h21) (L e50 h11)))) (fun h27=>let h19:=f2 (R e72 h38) (R e70 h27);
let h43:=f0 (L e81 h21) (L e73 h19);
B (L e104 h43) (L e92 h27) (L e74 h19))))
  )
