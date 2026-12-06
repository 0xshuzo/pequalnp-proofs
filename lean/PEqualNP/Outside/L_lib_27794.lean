theorem PEqualNP.Outside.L_lib_27794 : (∀ (E : List (Nat × Nat)),
  E = [(0, 5), (0, 16), (0, 28), (0, 44), (1, 9), (1, 12), (1, 38), (1, 48), (2, 14), (2, 15), (2, 41), (2, 50), (3, 12), (3, 13), (3, 35), (3, 48), (4, 10), (4, 33), (4, 42), (4, 50), (5, 30), (5, 34), (5, 40), (6, 24), (6, 28), (6, 46), (6, 51), (7, 9), (7, 12), (7, 27), (7, 45), (8, 24), (8, 37), (8, 47), (8, 51), (9, 19), (10, 31), (10, 47), (10, 51), (11, 16), (11, 19), (11, 44), (12, 18), (13, 17), (13, 18), (13, 49), (14, 26), (14, 37), (14, 47), (15, 20), (15, 35), (15, 48), (16, 34), (16, 36), (17, 19), (17, 35), (18, 39), (18, 45), (19, 22), (19, 24), (19, 25), (19, 26), (19, 27), (19, 32), (19, 33), (19, 36), (19, 37), (19, 38), (19, 42), (19, 43), (19, 46), (19, 49), (20, 32), (20, 42), (20, 50), (21, 27), (21, 34), (21, 36), (21, 45), (22, 31), (22, 44), (23, 34), (23, 39), (23, 40), (23, 45), (25, 39), (25, 40), (26, 41), (28, 29), (28, 30), (29, 31), (29, 44), (29, 51), (30, 43), (30, 46), (31, 33), (32, 35), (38, 41), (39, 49), (40, 43), (41, 48), (47, 50)] →
  ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have mem_step : ∀ {a : Nat × Nat} {l : List (Nat × Nat)},
      (∀ x ∈ a :: l, col x.1 ≠ col x.2) → (col a.1 ≠ col a.2) ∧ (∀ x ∈ l, col x.1 ≠ col x.2) :=
    fun h => ⟨h _ (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩
  have ⟨he0,h⟩:=mem_step h
  have ⟨he1,h⟩:=mem_step h
  have ⟨he2,h⟩:=mem_step h
  have ⟨he3,h⟩:=mem_step h
  have ⟨he4,h⟩:=mem_step h
  have ⟨he5,h⟩:=mem_step h
  have ⟨he6,h⟩:=mem_step h
  have ⟨he7,h⟩:=mem_step h
  have ⟨he8,h⟩:=mem_step h
  have ⟨he9,h⟩:=mem_step h
  have ⟨he10,h⟩:=mem_step h
  have ⟨he11,h⟩:=mem_step h
  have ⟨he12,h⟩:=mem_step h
  have ⟨he13,h⟩:=mem_step h
  have ⟨he14,h⟩:=mem_step h
  have ⟨he15,h⟩:=mem_step h
  have ⟨he16,h⟩:=mem_step h
  have ⟨he17,h⟩:=mem_step h
  have ⟨he18,h⟩:=mem_step h
  have ⟨he19,h⟩:=mem_step h
  have ⟨he20,h⟩:=mem_step h
  have ⟨he21,h⟩:=mem_step h
  have ⟨he22,h⟩:=mem_step h
  have ⟨he23,h⟩:=mem_step h
  have ⟨he24,h⟩:=mem_step h
  have ⟨he25,h⟩:=mem_step h
  have ⟨he26,h⟩:=mem_step h
  have ⟨he27,h⟩:=mem_step h
  have ⟨he28,h⟩:=mem_step h
  have ⟨he29,h⟩:=mem_step h
  have ⟨he30,h⟩:=mem_step h
  have ⟨he31,h⟩:=mem_step h
  have ⟨he32,h⟩:=mem_step h
  have ⟨he33,h⟩:=mem_step h
  have ⟨he34,h⟩:=mem_step h
  have ⟨he35,h⟩:=mem_step h
  have ⟨he36,h⟩:=mem_step h
  have ⟨he37,h⟩:=mem_step h
  have ⟨he38,h⟩:=mem_step h
  have ⟨he39,h⟩:=mem_step h
  have ⟨he40,h⟩:=mem_step h
  have ⟨he41,h⟩:=mem_step h
  have ⟨he42,h⟩:=mem_step h
  have ⟨he43,h⟩:=mem_step h
  have ⟨he44,h⟩:=mem_step h
  have ⟨he45,h⟩:=mem_step h
  have ⟨he46,h⟩:=mem_step h
  have ⟨he47,h⟩:=mem_step h
  have ⟨he48,h⟩:=mem_step h
  have ⟨he49,h⟩:=mem_step h
  have ⟨he50,h⟩:=mem_step h
  have ⟨he51,h⟩:=mem_step h
  have ⟨he52,h⟩:=mem_step h
  have ⟨he53,h⟩:=mem_step h
  have ⟨he54,h⟩:=mem_step h
  have ⟨he55,h⟩:=mem_step h
  have ⟨he56,h⟩:=mem_step h
  have ⟨he57,h⟩:=mem_step h
  have ⟨he58,h⟩:=mem_step h
  have ⟨he59,h⟩:=mem_step h
  have ⟨he60,h⟩:=mem_step h
  have ⟨he61,h⟩:=mem_step h
  have ⟨he62,h⟩:=mem_step h
  have ⟨he63,h⟩:=mem_step h
  have ⟨he64,h⟩:=mem_step h
  have ⟨he65,h⟩:=mem_step h
  have ⟨he66,h⟩:=mem_step h
  have ⟨he67,h⟩:=mem_step h
  have ⟨he68,h⟩:=mem_step h
  have ⟨he69,h⟩:=mem_step h
  have ⟨he70,h⟩:=mem_step h
  have ⟨he71,h⟩:=mem_step h
  have ⟨he72,h⟩:=mem_step h
  have ⟨he73,h⟩:=mem_step h
  have ⟨he74,h⟩:=mem_step h
  have ⟨he75,h⟩:=mem_step h
  have ⟨he76,h⟩:=mem_step h
  have ⟨he77,h⟩:=mem_step h
  have ⟨he78,h⟩:=mem_step h
  have ⟨he79,h⟩:=mem_step h
  have ⟨he80,h⟩:=mem_step h
  have ⟨he81,h⟩:=mem_step h
  have ⟨he82,h⟩:=mem_step h
  have ⟨he83,h⟩:=mem_step h
  have ⟨he84,h⟩:=mem_step h
  have ⟨he85,h⟩:=mem_step h
  have ⟨he86,h⟩:=mem_step h
  have ⟨he87,h⟩:=mem_step h
  have ⟨he88,h⟩:=mem_step h
  have ⟨he89,h⟩:=mem_step h
  have ⟨he90,h⟩:=mem_step h
  have ⟨he91,h⟩:=mem_step h
  have ⟨he92,h⟩:=mem_step h
  have ⟨he93,h⟩:=mem_step h
  have ⟨he94,h⟩:=mem_step h
  have ⟨he95,h⟩:=mem_step h
  have ⟨he96,h⟩:=mem_step h
  have ⟨he97,h⟩:=mem_step h
  have ⟨he98,h⟩:=mem_step h
  have ⟨he99,h⟩:=mem_step h
  have ⟨he100,h⟩:=mem_step h
  have ⟨he101,h⟩:=mem_step h
  let perm : Fin 3 → Fin 3 → Fin 3 → Fin 3 := fun a b x =>
    if x = a then 0 else if x = b then 1 else 2
  have perm_ne : ∀ {a b x y : Fin 3}, a ≠ b → x ≠ y → perm a b x ≠ perm a b y := by decide
  have perm_a : ∀ a b : Fin 3, perm a b a = 0 := by decide
  have perm_b : ∀ {a b : Fin 3}, a ≠ b → perm a b b = 1 := by decide
  have B : ∀ {x : Fin 3}, x ≠ 0 → x ≠ 1 → x ≠ 2 → False := by decide
  have dne : ∀ {x k : Fin 3}, ((x ≠ k) → False) → x = k := by decide
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n10 : (1 : Fin 3) ≠ 0 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n20 : (2 : Fin 3) ≠ 0 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have n21 : (2 : Fin 3) ≠ 1 := by decide
  let c : Nat → Fin 3 := fun v => perm (col 9) (col 19) (col v)
  let T : Nat → Fin 3 → Prop := fun v k => c v = k
  let F : Nat → Fin 3 → Prop := fun v k => c v ≠ k
  have e0:c 0≠c 5:=perm_ne he35 he0
  have e1:c 0≠c 16:=perm_ne he35 he1
  have e2:c 0≠c 28:=perm_ne he35 he2
  have e3:c 0≠c 44:=perm_ne he35 he3
  have e4:c 1≠c 9:=perm_ne he35 he4
  have e5:c 1≠c 12:=perm_ne he35 he5
  have e6:c 1≠c 38:=perm_ne he35 he6
  have e7:c 1≠c 48:=perm_ne he35 he7
  have e8:c 2≠c 14:=perm_ne he35 he8
  have e9:c 2≠c 15:=perm_ne he35 he9
  have e10:c 2≠c 41:=perm_ne he35 he10
  have e11:c 2≠c 50:=perm_ne he35 he11
  have e12:c 3≠c 12:=perm_ne he35 he12
  have e13:c 3≠c 13:=perm_ne he35 he13
  have e14:c 3≠c 35:=perm_ne he35 he14
  have e15:c 3≠c 48:=perm_ne he35 he15
  have e16:c 4≠c 10:=perm_ne he35 he16
  have e17:c 4≠c 33:=perm_ne he35 he17
  have e18:c 4≠c 42:=perm_ne he35 he18
  have e19:c 4≠c 50:=perm_ne he35 he19
  have e20:c 5≠c 30:=perm_ne he35 he20
  have e21:c 5≠c 34:=perm_ne he35 he21
  have e22:c 5≠c 40:=perm_ne he35 he22
  have e23:c 6≠c 24:=perm_ne he35 he23
  have e24:c 6≠c 28:=perm_ne he35 he24
  have e25:c 6≠c 46:=perm_ne he35 he25
  have e26:c 6≠c 51:=perm_ne he35 he26
  have e27:c 7≠c 9:=perm_ne he35 he27
  have e28:c 7≠c 12:=perm_ne he35 he28
  have e29:c 7≠c 27:=perm_ne he35 he29
  have e30:c 7≠c 45:=perm_ne he35 he30
  have e31:c 8≠c 24:=perm_ne he35 he31
  have e32:c 8≠c 37:=perm_ne he35 he32
  have e33:c 8≠c 47:=perm_ne he35 he33
  have e34:c 8≠c 51:=perm_ne he35 he34
  have e35:c 9≠c 19:=perm_ne he35 he35
  have e36:c 10≠c 31:=perm_ne he35 he36
  have e37:c 10≠c 47:=perm_ne he35 he37
  have e38:c 10≠c 51:=perm_ne he35 he38
  have e39:c 11≠c 16:=perm_ne he35 he39
  have e40:c 11≠c 19:=perm_ne he35 he40
  have e41:c 11≠c 44:=perm_ne he35 he41
  have e42:c 12≠c 18:=perm_ne he35 he42
  have e43:c 13≠c 17:=perm_ne he35 he43
  have e44:c 13≠c 18:=perm_ne he35 he44
  have e45:c 13≠c 49:=perm_ne he35 he45
  have e46:c 14≠c 26:=perm_ne he35 he46
  have e47:c 14≠c 37:=perm_ne he35 he47
  have e48:c 14≠c 47:=perm_ne he35 he48
  have e49:c 15≠c 20:=perm_ne he35 he49
  have e50:c 15≠c 35:=perm_ne he35 he50
  have e51:c 15≠c 48:=perm_ne he35 he51
  have e52:c 16≠c 34:=perm_ne he35 he52
  have e53:c 16≠c 36:=perm_ne he35 he53
  have e54:c 17≠c 19:=perm_ne he35 he54
  have e55:c 17≠c 35:=perm_ne he35 he55
  have e56:c 18≠c 39:=perm_ne he35 he56
  have e57:c 18≠c 45:=perm_ne he35 he57
  have e58:c 19≠c 22:=perm_ne he35 he58
  have e59:c 19≠c 24:=perm_ne he35 he59
  have e60:c 19≠c 25:=perm_ne he35 he60
  have e61:c 19≠c 26:=perm_ne he35 he61
  have e62:c 19≠c 27:=perm_ne he35 he62
  have e63:c 19≠c 32:=perm_ne he35 he63
  have e64:c 19≠c 33:=perm_ne he35 he64
  have e65:c 19≠c 36:=perm_ne he35 he65
  have e66:c 19≠c 37:=perm_ne he35 he66
  have e67:c 19≠c 38:=perm_ne he35 he67
  have e68:c 19≠c 42:=perm_ne he35 he68
  have e69:c 19≠c 43:=perm_ne he35 he69
  have e70:c 19≠c 46:=perm_ne he35 he70
  have e71:c 19≠c 49:=perm_ne he35 he71
  have e72:c 20≠c 32:=perm_ne he35 he72
  have e73:c 20≠c 42:=perm_ne he35 he73
  have e74:c 20≠c 50:=perm_ne he35 he74
  have e75:c 21≠c 27:=perm_ne he35 he75
  have e76:c 21≠c 34:=perm_ne he35 he76
  have e77:c 21≠c 36:=perm_ne he35 he77
  have e78:c 21≠c 45:=perm_ne he35 he78
  have e79:c 22≠c 31:=perm_ne he35 he79
  have e80:c 22≠c 44:=perm_ne he35 he80
  have e81:c 23≠c 34:=perm_ne he35 he81
  have e82:c 23≠c 39:=perm_ne he35 he82
  have e83:c 23≠c 40:=perm_ne he35 he83
  have e84:c 23≠c 45:=perm_ne he35 he84
  have e85:c 25≠c 39:=perm_ne he35 he85
  have e86:c 25≠c 40:=perm_ne he35 he86
  have e87:c 26≠c 41:=perm_ne he35 he87
  have e88:c 28≠c 29:=perm_ne he35 he88
  have e89:c 28≠c 30:=perm_ne he35 he89
  have e90:c 29≠c 31:=perm_ne he35 he90
  have e91:c 29≠c 44:=perm_ne he35 he91
  have e92:c 29≠c 51:=perm_ne he35 he92
  have e93:c 30≠c 43:=perm_ne he35 he93
  have e94:c 30≠c 46:=perm_ne he35 he94
  have e95:c 31≠c 33:=perm_ne he35 he95
  have e96:c 32≠c 35:=perm_ne he35 he96
  have e97:c 38≠c 41:=perm_ne he35 he97
  have e98:c 39≠c 49:=perm_ne he35 he98
  have e99:c 40≠c 43:=perm_ne he35 he99
  have e100:c 41≠c 48:=perm_ne he35 he100
  have e101:c 47≠c 50:=perm_ne he35 he101
  have hu0 : c 9 = 0 := perm_a _ _
  have hv0 : c 19 = 1 := perm_b he35
  have k0:F 0 0→F 0 1→F 0 2→False:=@B (c 0)
  have k1:T 0 0→T 0 2→False:=fun a b=>n02 (a.symm.trans b)
  have k2:F 1 0→F 1 1→F 1 2→False:=@B (c 1)
  have k3:F 2 0→F 2 1→F 2 2→False:=@B (c 2)
  have k4:T 2 1→T 2 2→False:=fun a b=>n12 (a.symm.trans b)
  have k5:F 3 0→F 3 1→F 3 2→False:=@B (c 3)
  have k6:F 4 0→F 4 1→F 4 2→False:=@B (c 4)
  have k7:F 5 0→F 5 1→F 5 2→False:=@B (c 5)
  have k8:T 5 1→T 5 2→False:=fun a b=>n12 (a.symm.trans b)
  have k9:F 6 0→F 6 1→F 6 2→False:=@B (c 6)
  have k10:T 6 0→T 6 2→False:=fun a b=>n02 (a.symm.trans b)
  have k11:F 7 0→F 7 1→F 7 2→False:=@B (c 7)
  have k12:F 8 0→F 8 1→F 8 2→False:=@B (c 8)
  have k13:T 8 0→T 8 2→False:=fun a b=>n02 (a.symm.trans b)
  have k14:F 10 0→F 10 1→F 10 2→False:=@B (c 10)
  have k15:T 10 0→T 10 2→False:=fun a b=>n02 (a.symm.trans b)
  have k16:F 11 0→F 11 1→F 11 2→False:=@B (c 11)
  have k17:F 12 0→F 12 1→F 12 2→False:=@B (c 12)
  have k18:F 13 0→F 13 1→F 13 2→False:=@B (c 13)
  have k19:T 13 0→T 13 2→False:=fun a b=>n02 (a.symm.trans b)
  have k20:F 14 0→F 14 1→F 14 2→False:=@B (c 14)
  have k21:F 15 0→F 15 1→F 15 2→False:=@B (c 15)
  have k22:T 15 0→T 15 1→False:=fun a b=>n01 (a.symm.trans b)
  have k23:F 16 0→F 16 1→F 16 2→False:=@B (c 16)
  have k24:F 17 0→F 17 1→F 17 2→False:=@B (c 17)
  have k25:F 18 0→F 18 1→F 18 2→False:=@B (c 18)
  have k26:T 18 0→T 18 2→False:=fun a b=>n02 (a.symm.trans b)
  have k27:F 20 0→F 20 1→F 20 2→False:=@B (c 20)
  have k28:F 21 0→F 21 1→F 21 2→False:=@B (c 21)
  have k29:F 22 0→F 22 1→F 22 2→False:=@B (c 22)
  have k30:F 23 0→F 23 1→F 23 2→False:=@B (c 23)
  have k31:T 23 0→T 23 1→False:=fun a b=>n01 (a.symm.trans b)
  have k32:F 24 0→F 24 1→F 24 2→False:=@B (c 24)
  have k33:F 25 0→F 25 1→F 25 2→False:=@B (c 25)
  have k34:F 26 0→F 26 1→F 26 2→False:=@B (c 26)
  have k35:F 27 0→F 27 1→F 27 2→False:=@B (c 27)
  have k36:F 28 0→F 28 1→F 28 2→False:=@B (c 28)
  have k37:T 28 0→T 28 1→False:=fun a b=>n01 (a.symm.trans b)
  have k38:F 29 0→F 29 1→F 29 2→False:=@B (c 29)
  have k39:T 29 1→T 29 2→False:=fun a b=>n12 (a.symm.trans b)
  have k40:F 30 0→F 30 1→F 30 2→False:=@B (c 30)
  have k41:F 31 0→F 31 1→F 31 2→False:=@B (c 31)
  have k42:T 31 0→T 31 2→False:=fun a b=>n02 (a.symm.trans b)
  have k43:F 32 0→F 32 1→F 32 2→False:=@B (c 32)
  have k44:F 33 0→F 33 1→F 33 2→False:=@B (c 33)
  have k45:F 34 0→F 34 1→F 34 2→False:=@B (c 34)
  have k46:F 35 0→F 35 1→F 35 2→False:=@B (c 35)
  have k47:T 35 0→T 35 2→False:=fun a b=>n02 (a.symm.trans b)
  have k48:F 36 0→F 36 1→F 36 2→False:=@B (c 36)
  have k49:F 37 0→F 37 1→F 37 2→False:=@B (c 37)
  have k50:F 38 0→F 38 1→F 38 2→False:=@B (c 38)
  have k51:F 39 0→F 39 1→F 39 2→False:=@B (c 39)
  have k52:T 39 0→T 39 2→False:=fun a b=>n02 (a.symm.trans b)
  have k53:F 40 0→F 40 1→F 40 2→False:=@B (c 40)
  have k54:F 41 0→F 41 1→F 41 2→False:=@B (c 41)
  have k55:F 42 0→F 42 1→F 42 2→False:=@B (c 42)
  have k56:F 43 0→F 43 1→F 43 2→False:=@B (c 43)
  have k57:F 44 0→F 44 1→F 44 2→False:=@B (c 44)
  have k58:T 44 0→T 44 2→False:=fun a b=>n02 (a.symm.trans b)
  have k59:F 45 0→F 45 1→F 45 2→False:=@B (c 45)
  have k60:T 45 1→T 45 2→False:=fun a b=>n12 (a.symm.trans b)
  have k61:F 46 0→F 46 1→F 46 2→False:=@B (c 46)
  have k62:F 47 0→F 47 1→F 47 2→False:=@B (c 47)
  have k63:T 47 1→T 47 2→False:=fun a b=>n12 (a.symm.trans b)
  have k64:F 48 0→F 48 1→F 48 2→False:=@B (c 48)
  have k65:T 48 0→T 48 2→False:=fun a b=>n02 (a.symm.trans b)
  have k66:F 49 0→F 49 1→F 49 2→False:=@B (c 49)
  have k67:F 50 0→F 50 1→F 50 2→False:=@B (c 50)
  have k68:T 50 1→T 50 2→False:=fun a b=>n12 (a.symm.trans b)
  have k69:F 51 0→F 51 1→F 51 2→False:=@B (c 51)
  have k70:T 0 0→T 5 0→False:=fun u v=>e0 (u.trans v.symm)
  have k71:T 0 1→T 5 1→False:=fun u v=>e0 (u.trans v.symm)
  have k72:T 0 2→T 5 2→False:=fun u v=>e0 (u.trans v.symm)
  have k73:T 0 0→T 16 0→False:=fun u v=>e1 (u.trans v.symm)
  have k74:T 0 1→T 16 1→False:=fun u v=>e1 (u.trans v.symm)
  have k75:T 0 2→T 16 2→False:=fun u v=>e1 (u.trans v.symm)
  have k76:T 0 0→T 28 0→False:=fun u v=>e2 (u.trans v.symm)
  have k77:T 0 1→T 28 1→False:=fun u v=>e2 (u.trans v.symm)
  have k78:T 0 2→T 28 2→False:=fun u v=>e2 (u.trans v.symm)
  have k79:T 0 0→T 44 0→False:=fun u v=>e3 (u.trans v.symm)
  have k80:T 0 1→T 44 1→False:=fun u v=>e3 (u.trans v.symm)
  have k81:T 0 2→T 44 2→False:=fun u v=>e3 (u.trans v.symm)
  have k82:T 1 0→T 9 0→False:=fun u v=>e4 (u.trans v.symm)
  have k83:T 1 1→T 12 1→False:=fun u v=>e5 (u.trans v.symm)
  have k84:T 1 2→T 12 2→False:=fun u v=>e5 (u.trans v.symm)
  have k85:T 1 2→T 38 2→False:=fun u v=>e6 (u.trans v.symm)
  have k86:T 1 1→T 48 1→False:=fun u v=>e7 (u.trans v.symm)
  have k87:T 1 2→T 48 2→False:=fun u v=>e7 (u.trans v.symm)
  have k88:T 2 0→T 14 0→False:=fun u v=>e8 (u.trans v.symm)
  have k89:T 2 1→T 14 1→False:=fun u v=>e8 (u.trans v.symm)
  have k90:T 2 2→T 14 2→False:=fun u v=>e8 (u.trans v.symm)
  have k91:T 2 0→T 15 0→False:=fun u v=>e9 (u.trans v.symm)
  have k92:T 2 1→T 15 1→False:=fun u v=>e9 (u.trans v.symm)
  have k93:T 2 2→T 15 2→False:=fun u v=>e9 (u.trans v.symm)
  have k94:T 2 1→T 41 1→False:=fun u v=>e10 (u.trans v.symm)
  have k95:T 2 2→T 41 2→False:=fun u v=>e10 (u.trans v.symm)
  have k96:T 2 0→T 50 0→False:=fun u v=>e11 (u.trans v.symm)
  have k97:T 2 1→T 50 1→False:=fun u v=>e11 (u.trans v.symm)
  have k98:T 2 2→T 50 2→False:=fun u v=>e11 (u.trans v.symm)
  have k99:T 3 0→T 12 0→False:=fun u v=>e12 (u.trans v.symm)
  have k100:T 3 1→T 12 1→False:=fun u v=>e12 (u.trans v.symm)
  have k101:T 3 2→T 12 2→False:=fun u v=>e12 (u.trans v.symm)
  have k102:T 3 0→T 13 0→False:=fun u v=>e13 (u.trans v.symm)
  have k103:T 3 1→T 13 1→False:=fun u v=>e13 (u.trans v.symm)
  have k104:T 3 2→T 13 2→False:=fun u v=>e13 (u.trans v.symm)
  have k105:T 3 0→T 35 0→False:=fun u v=>e14 (u.trans v.symm)
  have k106:T 3 1→T 35 1→False:=fun u v=>e14 (u.trans v.symm)
  have k107:T 3 2→T 35 2→False:=fun u v=>e14 (u.trans v.symm)
  have k108:T 3 0→T 48 0→False:=fun u v=>e15 (u.trans v.symm)
  have k109:T 3 1→T 48 1→False:=fun u v=>e15 (u.trans v.symm)
  have k110:T 3 2→T 48 2→False:=fun u v=>e15 (u.trans v.symm)
  have k111:T 4 0→T 10 0→False:=fun u v=>e16 (u.trans v.symm)
  have k112:T 4 1→T 10 1→False:=fun u v=>e16 (u.trans v.symm)
  have k113:T 4 2→T 10 2→False:=fun u v=>e16 (u.trans v.symm)
  have k114:T 4 0→T 33 0→False:=fun u v=>e17 (u.trans v.symm)
  have k115:T 4 2→T 33 2→False:=fun u v=>e17 (u.trans v.symm)
  have k116:T 4 0→T 42 0→False:=fun u v=>e18 (u.trans v.symm)
  have k117:T 4 2→T 42 2→False:=fun u v=>e18 (u.trans v.symm)
  have k118:T 4 0→T 50 0→False:=fun u v=>e19 (u.trans v.symm)
  have k119:T 4 1→T 50 1→False:=fun u v=>e19 (u.trans v.symm)
  have k120:T 4 2→T 50 2→False:=fun u v=>e19 (u.trans v.symm)
  have k121:T 5 0→T 30 0→False:=fun u v=>e20 (u.trans v.symm)
  have k122:T 5 1→T 30 1→False:=fun u v=>e20 (u.trans v.symm)
  have k123:T 5 2→T 30 2→False:=fun u v=>e20 (u.trans v.symm)
  have k124:T 5 0→T 34 0→False:=fun u v=>e21 (u.trans v.symm)
  have k125:T 5 1→T 34 1→False:=fun u v=>e21 (u.trans v.symm)
  have k126:T 5 2→T 34 2→False:=fun u v=>e21 (u.trans v.symm)
  have k127:T 5 0→T 40 0→False:=fun u v=>e22 (u.trans v.symm)
  have k128:T 5 1→T 40 1→False:=fun u v=>e22 (u.trans v.symm)
  have k129:T 5 2→T 40 2→False:=fun u v=>e22 (u.trans v.symm)
  have k130:T 6 0→T 24 0→False:=fun u v=>e23 (u.trans v.symm)
  have k131:T 6 2→T 24 2→False:=fun u v=>e23 (u.trans v.symm)
  have k132:T 6 0→T 28 0→False:=fun u v=>e24 (u.trans v.symm)
  have k133:T 6 1→T 28 1→False:=fun u v=>e24 (u.trans v.symm)
  have k134:T 6 2→T 28 2→False:=fun u v=>e24 (u.trans v.symm)
  have k135:T 6 0→T 46 0→False:=fun u v=>e25 (u.trans v.symm)
  have k136:T 6 2→T 46 2→False:=fun u v=>e25 (u.trans v.symm)
  have k137:T 6 0→T 51 0→False:=fun u v=>e26 (u.trans v.symm)
  have k138:T 6 1→T 51 1→False:=fun u v=>e26 (u.trans v.symm)
  have k139:T 6 2→T 51 2→False:=fun u v=>e26 (u.trans v.symm)
  have k140:T 7 0→T 9 0→False:=fun u v=>e27 (u.trans v.symm)
  have k141:T 7 1→T 12 1→False:=fun u v=>e28 (u.trans v.symm)
  have k142:T 7 2→T 12 2→False:=fun u v=>e28 (u.trans v.symm)
  have k143:T 7 2→T 27 2→False:=fun u v=>e29 (u.trans v.symm)
  have k144:T 7 1→T 45 1→False:=fun u v=>e30 (u.trans v.symm)
  have k145:T 7 2→T 45 2→False:=fun u v=>e30 (u.trans v.symm)
  have k146:T 8 0→T 24 0→False:=fun u v=>e31 (u.trans v.symm)
  have k147:T 8 2→T 24 2→False:=fun u v=>e31 (u.trans v.symm)
  have k148:T 8 0→T 37 0→False:=fun u v=>e32 (u.trans v.symm)
  have k149:T 8 2→T 37 2→False:=fun u v=>e32 (u.trans v.symm)
  have k150:T 8 0→T 47 0→False:=fun u v=>e33 (u.trans v.symm)
  have k151:T 8 1→T 47 1→False:=fun u v=>e33 (u.trans v.symm)
  have k152:T 8 2→T 47 2→False:=fun u v=>e33 (u.trans v.symm)
  have k153:T 8 0→T 51 0→False:=fun u v=>e34 (u.trans v.symm)
  have k154:T 8 1→T 51 1→False:=fun u v=>e34 (u.trans v.symm)
  have k155:T 8 2→T 51 2→False:=fun u v=>e34 (u.trans v.symm)
  have k156:T 10 0→T 31 0→False:=fun u v=>e36 (u.trans v.symm)
  have k157:T 10 1→T 31 1→False:=fun u v=>e36 (u.trans v.symm)
  have k158:T 10 2→T 31 2→False:=fun u v=>e36 (u.trans v.symm)
  have k159:T 10 0→T 47 0→False:=fun u v=>e37 (u.trans v.symm)
  have k160:T 10 1→T 47 1→False:=fun u v=>e37 (u.trans v.symm)
  have k161:T 10 2→T 47 2→False:=fun u v=>e37 (u.trans v.symm)
  have k162:T 10 0→T 51 0→False:=fun u v=>e38 (u.trans v.symm)
  have k163:T 10 1→T 51 1→False:=fun u v=>e38 (u.trans v.symm)
  have k164:T 10 2→T 51 2→False:=fun u v=>e38 (u.trans v.symm)
  have k165:T 11 0→T 16 0→False:=fun u v=>e39 (u.trans v.symm)
  have k166:T 11 2→T 16 2→False:=fun u v=>e39 (u.trans v.symm)
  have k167:T 11 1→T 19 1→False:=fun u v=>e40 (u.trans v.symm)
  have k168:T 11 0→T 44 0→False:=fun u v=>e41 (u.trans v.symm)
  have k169:T 11 2→T 44 2→False:=fun u v=>e41 (u.trans v.symm)
  have k170:T 12 0→T 18 0→False:=fun u v=>e42 (u.trans v.symm)
  have k171:T 12 1→T 18 1→False:=fun u v=>e42 (u.trans v.symm)
  have k172:T 12 2→T 18 2→False:=fun u v=>e42 (u.trans v.symm)
  have k173:T 13 0→T 17 0→False:=fun u v=>e43 (u.trans v.symm)
  have k174:T 13 2→T 17 2→False:=fun u v=>e43 (u.trans v.symm)
  have k175:T 13 0→T 18 0→False:=fun u v=>e44 (u.trans v.symm)
  have k176:T 13 1→T 18 1→False:=fun u v=>e44 (u.trans v.symm)
  have k177:T 13 2→T 18 2→False:=fun u v=>e44 (u.trans v.symm)
  have k178:T 13 0→T 49 0→False:=fun u v=>e45 (u.trans v.symm)
  have k179:T 13 2→T 49 2→False:=fun u v=>e45 (u.trans v.symm)
  have k180:T 14 0→T 26 0→False:=fun u v=>e46 (u.trans v.symm)
  have k181:T 14 2→T 26 2→False:=fun u v=>e46 (u.trans v.symm)
  have k182:T 14 0→T 37 0→False:=fun u v=>e47 (u.trans v.symm)
  have k183:T 14 2→T 37 2→False:=fun u v=>e47 (u.trans v.symm)
  have k184:T 14 0→T 47 0→False:=fun u v=>e48 (u.trans v.symm)
  have k185:T 14 1→T 47 1→False:=fun u v=>e48 (u.trans v.symm)
  have k186:T 14 2→T 47 2→False:=fun u v=>e48 (u.trans v.symm)
  have k187:T 15 0→T 20 0→False:=fun u v=>e49 (u.trans v.symm)
  have k188:T 15 1→T 20 1→False:=fun u v=>e49 (u.trans v.symm)
  have k189:T 15 2→T 20 2→False:=fun u v=>e49 (u.trans v.symm)
  have k190:T 15 0→T 35 0→False:=fun u v=>e50 (u.trans v.symm)
  have k191:T 15 1→T 35 1→False:=fun u v=>e50 (u.trans v.symm)
  have k192:T 15 2→T 35 2→False:=fun u v=>e50 (u.trans v.symm)
  have k193:T 15 0→T 48 0→False:=fun u v=>e51 (u.trans v.symm)
  have k194:T 15 1→T 48 1→False:=fun u v=>e51 (u.trans v.symm)
  have k195:T 15 2→T 48 2→False:=fun u v=>e51 (u.trans v.symm)
  have k196:T 16 0→T 34 0→False:=fun u v=>e52 (u.trans v.symm)
  have k197:T 16 1→T 34 1→False:=fun u v=>e52 (u.trans v.symm)
  have k198:T 16 2→T 34 2→False:=fun u v=>e52 (u.trans v.symm)
  have k199:T 16 0→T 36 0→False:=fun u v=>e53 (u.trans v.symm)
  have k200:T 16 2→T 36 2→False:=fun u v=>e53 (u.trans v.symm)
  have k201:T 17 1→T 19 1→False:=fun u v=>e54 (u.trans v.symm)
  have k202:T 17 0→T 35 0→False:=fun u v=>e55 (u.trans v.symm)
  have k203:T 17 2→T 35 2→False:=fun u v=>e55 (u.trans v.symm)
  have k204:T 18 0→T 39 0→False:=fun u v=>e56 (u.trans v.symm)
  have k205:T 18 1→T 39 1→False:=fun u v=>e56 (u.trans v.symm)
  have k206:T 18 2→T 39 2→False:=fun u v=>e56 (u.trans v.symm)
  have k207:T 18 0→T 45 0→False:=fun u v=>e57 (u.trans v.symm)
  have k208:T 18 1→T 45 1→False:=fun u v=>e57 (u.trans v.symm)
  have k209:T 18 2→T 45 2→False:=fun u v=>e57 (u.trans v.symm)
  have k210:T 19 1→T 22 1→False:=fun u v=>e58 (u.trans v.symm)
  have k211:T 19 1→T 24 1→False:=fun u v=>e59 (u.trans v.symm)
  have k212:T 19 1→T 25 1→False:=fun u v=>e60 (u.trans v.symm)
  have k213:T 19 1→T 26 1→False:=fun u v=>e61 (u.trans v.symm)
  have k214:T 19 1→T 27 1→False:=fun u v=>e62 (u.trans v.symm)
  have k215:T 19 1→T 32 1→False:=fun u v=>e63 (u.trans v.symm)
  have k216:T 19 1→T 33 1→False:=fun u v=>e64 (u.trans v.symm)
  have k217:T 19 1→T 36 1→False:=fun u v=>e65 (u.trans v.symm)
  have k218:T 19 1→T 37 1→False:=fun u v=>e66 (u.trans v.symm)
  have k219:T 19 1→T 38 1→False:=fun u v=>e67 (u.trans v.symm)
  have k220:T 19 1→T 42 1→False:=fun u v=>e68 (u.trans v.symm)
  have k221:T 19 1→T 43 1→False:=fun u v=>e69 (u.trans v.symm)
  have k222:T 19 1→T 46 1→False:=fun u v=>e70 (u.trans v.symm)
  have k223:T 19 1→T 49 1→False:=fun u v=>e71 (u.trans v.symm)
  have k224:T 20 0→T 32 0→False:=fun u v=>e72 (u.trans v.symm)
  have k225:T 20 2→T 32 2→False:=fun u v=>e72 (u.trans v.symm)
  have k226:T 20 0→T 42 0→False:=fun u v=>e73 (u.trans v.symm)
  have k227:T 20 2→T 42 2→False:=fun u v=>e73 (u.trans v.symm)
  have k228:T 20 0→T 50 0→False:=fun u v=>e74 (u.trans v.symm)
  have k229:T 20 1→T 50 1→False:=fun u v=>e74 (u.trans v.symm)
  have k230:T 20 2→T 50 2→False:=fun u v=>e74 (u.trans v.symm)
  have k231:T 21 0→T 27 0→False:=fun u v=>e75 (u.trans v.symm)
  have k232:T 21 1→T 34 1→False:=fun u v=>e76 (u.trans v.symm)
  have k233:T 21 2→T 34 2→False:=fun u v=>e76 (u.trans v.symm)
  have k234:T 21 0→T 36 0→False:=fun u v=>e77 (u.trans v.symm)
  have k235:T 21 2→T 36 2→False:=fun u v=>e77 (u.trans v.symm)
  have k236:T 21 0→T 45 0→False:=fun u v=>e78 (u.trans v.symm)
  have k237:T 21 1→T 45 1→False:=fun u v=>e78 (u.trans v.symm)
  have k238:T 21 2→T 45 2→False:=fun u v=>e78 (u.trans v.symm)
  have k239:T 22 0→T 31 0→False:=fun u v=>e79 (u.trans v.symm)
  have k240:T 22 2→T 31 2→False:=fun u v=>e79 (u.trans v.symm)
  have k241:T 22 0→T 44 0→False:=fun u v=>e80 (u.trans v.symm)
  have k242:T 22 2→T 44 2→False:=fun u v=>e80 (u.trans v.symm)
  have k243:T 23 0→T 34 0→False:=fun u v=>e81 (u.trans v.symm)
  have k244:T 23 1→T 34 1→False:=fun u v=>e81 (u.trans v.symm)
  have k245:T 23 2→T 34 2→False:=fun u v=>e81 (u.trans v.symm)
  have k246:T 23 0→T 39 0→False:=fun u v=>e82 (u.trans v.symm)
  have k247:T 23 1→T 39 1→False:=fun u v=>e82 (u.trans v.symm)
  have k248:T 23 2→T 39 2→False:=fun u v=>e82 (u.trans v.symm)
  have k249:T 23 0→T 40 0→False:=fun u v=>e83 (u.trans v.symm)
  have k250:T 23 1→T 40 1→False:=fun u v=>e83 (u.trans v.symm)
  have k251:T 23 2→T 40 2→False:=fun u v=>e83 (u.trans v.symm)
  have k252:T 23 0→T 45 0→False:=fun u v=>e84 (u.trans v.symm)
  have k253:T 23 1→T 45 1→False:=fun u v=>e84 (u.trans v.symm)
  have k254:T 23 2→T 45 2→False:=fun u v=>e84 (u.trans v.symm)
  have k255:T 25 0→T 39 0→False:=fun u v=>e85 (u.trans v.symm)
  have k256:T 25 2→T 39 2→False:=fun u v=>e85 (u.trans v.symm)
  have k257:T 25 0→T 40 0→False:=fun u v=>e86 (u.trans v.symm)
  have k258:T 25 2→T 40 2→False:=fun u v=>e86 (u.trans v.symm)
  have k259:T 26 0→T 41 0→False:=fun u v=>e87 (u.trans v.symm)
  have k260:T 26 2→T 41 2→False:=fun u v=>e87 (u.trans v.symm)
  have k261:T 28 0→T 29 0→False:=fun u v=>e88 (u.trans v.symm)
  have k262:T 28 1→T 29 1→False:=fun u v=>e88 (u.trans v.symm)
  have k263:T 28 2→T 29 2→False:=fun u v=>e88 (u.trans v.symm)
  have k264:T 28 0→T 30 0→False:=fun u v=>e89 (u.trans v.symm)
  have k265:T 28 1→T 30 1→False:=fun u v=>e89 (u.trans v.symm)
  have k266:T 28 2→T 30 2→False:=fun u v=>e89 (u.trans v.symm)
  have k267:T 29 0→T 31 0→False:=fun u v=>e90 (u.trans v.symm)
  have k268:T 29 1→T 31 1→False:=fun u v=>e90 (u.trans v.symm)
  have k269:T 29 2→T 31 2→False:=fun u v=>e90 (u.trans v.symm)
  have k270:T 29 0→T 44 0→False:=fun u v=>e91 (u.trans v.symm)
  have k271:T 29 1→T 44 1→False:=fun u v=>e91 (u.trans v.symm)
  have k272:T 29 2→T 44 2→False:=fun u v=>e91 (u.trans v.symm)
  have k273:T 29 0→T 51 0→False:=fun u v=>e92 (u.trans v.symm)
  have k274:T 29 1→T 51 1→False:=fun u v=>e92 (u.trans v.symm)
  have k275:T 29 2→T 51 2→False:=fun u v=>e92 (u.trans v.symm)
  have k276:T 30 0→T 43 0→False:=fun u v=>e93 (u.trans v.symm)
  have k277:T 30 2→T 43 2→False:=fun u v=>e93 (u.trans v.symm)
  have k278:T 30 0→T 46 0→False:=fun u v=>e94 (u.trans v.symm)
  have k279:T 30 2→T 46 2→False:=fun u v=>e94 (u.trans v.symm)
  have k280:T 31 0→T 33 0→False:=fun u v=>e95 (u.trans v.symm)
  have k281:T 31 2→T 33 2→False:=fun u v=>e95 (u.trans v.symm)
  have k282:T 32 0→T 35 0→False:=fun u v=>e96 (u.trans v.symm)
  have k283:T 32 2→T 35 2→False:=fun u v=>e96 (u.trans v.symm)
  have k284:T 38 0→T 41 0→False:=fun u v=>e97 (u.trans v.symm)
  have k285:T 39 0→T 49 0→False:=fun u v=>e98 (u.trans v.symm)
  have k286:T 39 2→T 49 2→False:=fun u v=>e98 (u.trans v.symm)
  have k287:T 40 0→T 43 0→False:=fun u v=>e99 (u.trans v.symm)
  have k288:T 40 2→T 43 2→False:=fun u v=>e99 (u.trans v.symm)
  have k289:T 41 0→T 48 0→False:=fun u v=>e100 (u.trans v.symm)
  have k290:T 41 1→T 48 1→False:=fun u v=>e100 (u.trans v.symm)
  have k291:T 41 2→T 48 2→False:=fun u v=>e100 (u.trans v.symm)
  have k292:T 47 0→T 50 0→False:=fun u v=>e101 (u.trans v.symm)
  have k293:T 47 1→T 50 1→False:=fun u v=>e101 (u.trans v.symm)
  have k294:T 47 2→T 50 2→False:=fun u v=>e101 (u.trans v.symm)
  have k295:F 9 0→False:=fun h=>h hu0
  have k296:F 19 1→False:=fun h=>h hv0
  have k297:T 1 0→False:=fun a0=>let u0:=fun f=>k82 a0 f;k295 u0
  have k298:T 7 0→False:=fun a0=>let u0:=fun f=>k140 a0 f;k295 u0
  have k299:T 11 1→False:=fun a0=>let u0:=fun f=>k167 a0 f;k296 u0
  have k300:T 17 1→False:=fun a0=>let u0:=fun f=>k201 a0 f;k296 u0
  have k301:T 22 1→False:=fun a0=>let u0:=fun f=>k210 f a0;k296 u0
  have k302:T 24 1→False:=fun a0=>let u0:=fun f=>k211 f a0;k296 u0
  have k303:T 25 1→False:=fun a0=>let u0:=fun f=>k212 f a0;k296 u0
  have k304:T 26 1→False:=fun a0=>let u0:=fun f=>k213 f a0;k296 u0
  have k305:T 27 1→False:=fun a0=>let u0:=fun f=>k214 f a0;k296 u0
  have k306:T 32 1→False:=fun a0=>let u0:=fun f=>k215 f a0;k296 u0
  have k307:T 33 1→False:=fun a0=>let u0:=fun f=>k216 f a0;k296 u0
  have k308:T 36 1→False:=fun a0=>let u0:=fun f=>k217 f a0;k296 u0
  have k309:T 37 1→False:=fun a0=>let u0:=fun f=>k218 f a0;k296 u0
  have k310:T 38 1→False:=fun a0=>let u0:=fun f=>k219 f a0;k296 u0
  have k311:T 42 1→False:=fun a0=>let u0:=fun f=>k220 f a0;k296 u0
  have k312:T 43 1→False:=fun a0=>let u0:=fun f=>k221 f a0;k296 u0
  have k313:T 46 1→False:=fun a0=>let u0:=fun f=>k222 f a0;k296 u0
  have k314:T 49 1→False:=fun a0=>let u0:=fun f=>k223 f a0;k296 u0
  have k315:T 16 1→F 34 0→F 5 1→F 0 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k74 f a0;let u1:=fun f=>k197 a0 f;let u2:=dne (fun f=>k0 f u0 a3);let u3:=dne (fun f=>k45 a1 u1 f);let u4:=fun f=>k70 u2 f;let u5:=fun f=>k126 f u3;k7 u4 a2 u5
  have k316:T 40 1→T 44 2→T 45 2→False:=fun a0 a1 a2=>let u0:=fun f=>k81 f a1;let u1:=fun f=>k128 f a0;let u2:=fun f=>k169 f a1;let u3:=fun f=>k238 f a2;let u4:=fun f=>k250 f a0;let u5:=fun f=>k254 f a2;let u6:=fun f=>k299 f;let u7:=fun f=>k308 f;let u8:=dne (fun f=>k16 f u6 u2);let u9:=dne (fun f=>k30 f u4 u5);let u10:=fun f=>k165 u8 f;let u11:=fun f=>k243 u9 f;let u12:=fun f=>k315 f u11 u1 u0;let u13:=dne (fun f=>k23 u10 u12 f);let u14:=fun f=>k198 u13 f;let u15:=fun f=>k200 u13 f;let u16:=dne (fun f=>k45 u11 f u14);let u17:=dne (fun f=>k48 f u7 u15);let u18:=fun f=>k232 f u16;let u19:=fun f=>k234 f u17;k28 u19 u18 u3
  have k317:T 13 0→F 35 0→F 3 2→False:=fun a0 a1 a2=>let u0:=fun f=>k102 f a0;let u1:=fun f=>k173 a0 f;let u2:=fun f=>k300 f;let u3:=dne (fun f=>k5 u0 f a2);let u4:=dne (fun f=>k24 u1 u2 f);let u5:=fun f=>k106 u3 f;let u6:=fun f=>k203 u4 f;k46 a1 u5 u6
  have k318:T 16 2→F 34 0→F 21 2→False:=fun a0 a1 a2=>let u0:=fun f=>k198 a0 f;let u1:=fun f=>k200 a0 f;let u2:=fun f=>k308 f;let u3:=dne (fun f=>k45 a1 f u0);let u4:=dne (fun f=>k48 f u2 u1);let u5:=fun f=>k232 f u3;let u6:=fun f=>k234 f u4;k28 u6 u5 a2
  have k319:T 44 0→F 31 0→F 29 2→False:=fun a0 a1 a2=>let u0:=fun f=>k241 f a0;let u1:=fun f=>k270 f a0;let u2:=fun f=>k301 f;let u3:=dne (fun f=>k29 u0 u2 f);let u4:=dne (fun f=>k38 u1 f a2);let u5:=fun f=>k240 u3 f;let u6:=fun f=>k268 u4 f;k41 a1 u6 u5
  have k320:T 34 1→F 16 2→F 30 2→F 44 0→F 29 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k125 f a0;let u1:=fun f=>k197 f a0;let u2:=fun f=>k299 f;let u3:=dne (fun f=>k23 f u1 a1);let u4:=fun f=>k73 f u3;let u5:=fun f=>k165 f u3;let u6:=dne (fun f=>k16 u5 u2 f);let u7:=fun f=>k169 u6 f;let u8:=dne (fun f=>k57 a3 f u7);let u9:=fun f=>k80 f u8;let u10:=fun f=>k271 f u8;let u11:=dne (fun f=>k0 u4 u9 f);let u12:=dne (fun f=>k38 f u10 a4);let u13:=fun f=>k72 u11 f;let u14:=fun f=>k78 u11 f;let u15:=fun f=>k261 f u12;let u16:=dne (fun f=>k7 f u0 u13);let u17:=dne (fun f=>k36 u15 f u14);let u18:=fun f=>k121 u16 f;let u19:=fun f=>k265 u17 f;k40 u18 u19 a2
  have k321:T 30 0→F 5 2→F 40 0→False:=fun a0 a1 a2=>let u0:=fun f=>k121 f a0;let u1:=fun f=>k276 a0 f;let u2:=fun f=>k312 f;let u3:=dne (fun f=>k7 u0 f a1);let u4:=dne (fun f=>k56 u1 u2 f);let u5:=fun f=>k128 u3 f;let u6:=fun f=>k288 f u4;k53 a2 u5 u6
  have k322:T 44 1→F 0 0→F 28 1→F 29 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k80 f a0;let u1:=fun f=>k271 f a0;let u2:=dne (fun f=>k0 a1 u0 f);let u3:=dne (fun f=>k38 f u1 a3);let u4:=fun f=>k78 u2 f;let u5:=fun f=>k261 f u3;k36 u5 a2 u4
  have k323:T 45 2→F 30 2→F 44 0→F 18 1→F 39 2→F 29 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k209 f a0;let u1:=fun f=>k238 f a0;let u2:=fun f=>k254 f a0;let u3:=fun f=>k299 f;let u4:=dne (fun f=>k25 f a3 u0);let u5:=fun f=>k204 u4 f;let u6:=dne (fun f=>k51 u5 f a4);let u7:=fun f=>k247 f u6;let u8:=dne (fun f=>k30 f u7 u2);let u9:=fun f=>k243 u8 f;let u10:=fun f=>k249 u8 f;let u11:=fun f=>k318 f u9 u1;let u12:=fun f=>k320 f u11 a1 a2 a5;let u13:=dne (fun f=>k45 u9 u12 f);let u14:=fun f=>k126 f u13;let u15:=fun f=>k321 f u14 u10;let u16:=dne (fun f=>k40 u15 f a1);let u17:=fun f=>k122 f u16;let u18:=fun f=>k265 f u16;let u19:=dne (fun f=>k7 f u17 u14);let u20:=fun f=>k70 f u19;let u21:=fun f=>k322 f u20 u18 a5;let u22:=dne (fun f=>k57 a2 u21 f);let u23:=fun f=>k81 f u22;let u24:=fun f=>k169 f u22;let u25:=fun f=>k315 f u9 u17 u23;let u26:=dne (fun f=>k16 f u3 u24);let u27:=dne (fun f=>k23 f u25 u11);k165 u26 u27
  have k324:T 47 1→T 48 2→T 49 2→F 2 2→T 51 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k87 f a1;let u1:=fun f=>k110 f a1;let u2:=fun f=>k139 f a4;let u3:=fun f=>k151 f a0;let u4:=fun f=>k155 f a4;let u5:=fun f=>k160 f a0;let u6:=fun f=>k164 f a4;let u7:=fun f=>k179 f a2;let u8:=fun f=>k185 f a0;let u9:=fun f=>k195 f a1;let u10:=fun f=>k275 f a4;let u11:=fun f=>k286 f a2;let u12:=fun f=>k297 f;let u13:=fun f=>k298 f;let u14:=fun f=>k299 f;let u15:=fun f=>k309 f;let u16:=fun f=>k313 f;let u17:=dne (fun f=>k2 u12 f u0);let u18:=dne (fun f=>k12 f u3 u4);let u19:=dne (fun f=>k14 f u5 u6);let u20:=fun f=>k83 u17 f;let u21:=fun f=>k148 u18 f;let u22:=fun f=>k156 u19 f;let u23:=fun f=>k319 f u22 u10;let u24:=dne (fun f=>k49 u21 u15 f);let u25:=fun f=>k183 f u24;let u26:=dne (fun f=>k20 f u8 u25);let u27:=fun f=>k88 f u26;let u28:=dne (fun f=>k3 u27 f a3);let u29:=fun f=>k92 u28 f;let u30:=dne (fun f=>k21 f u29 u9);let u31:=fun f=>k190 u30 f;let u32:=fun f=>k317 f u31 u1;let u33:=dne (fun f=>k18 u32 f u7);let u34:=fun f=>k103 f u33;let u35:=fun f=>k176 u33 f;let u36:=dne (fun f=>k5 f u34 u1);let u37:=fun f=>k99 u36 f;let u38:=dne (fun f=>k17 u37 u20 f);let u39:=fun f=>k142 f u38;let u40:=fun f=>k172 u38 f;let u41:=dne (fun f=>k11 u13 f u39);let u42:=dne (fun f=>k25 f u35 u40);let u43:=fun f=>k144 u41 f;let u44:=fun f=>k204 u42 f;let u45:=fun f=>k207 u42 f;let u46:=dne (fun f=>k51 u44 f u11);let u47:=dne (fun f=>k59 u45 u43 f);let u48:=fun f=>k238 f u47;let u49:=fun f=>k247 f u46;let u50:=fun f=>k254 f u47;let u51:=dne (fun f=>k323 u47 f u23 u35 u11 u10);let u52:=dne (fun f=>k30 f u49 u50);let u53:=fun f=>k243 u52 f;let u54:=fun f=>k266 f u51;let u55:=fun f=>k279 u51 f;let u56:=fun f=>k318 f u53 u48;let u57:=dne (fun f=>k61 f u16 u55);let u58:=fun f=>k135 f u57;let u59:=dne (fun f=>k9 u58 f u2);let u60:=fun f=>k133 u59 f;let u61:=dne (fun f=>k36 f u60 u54);let u62:=fun f=>k76 f u61;let u63:=fun f=>k322 f u62 u60 u10;let u64:=dne (fun f=>k57 u23 u63 f);let u65:=fun f=>k81 f u64;let u66:=fun f=>k169 f u64;let u67:=dne (fun f=>k0 u62 f u65);let u68:=dne (fun f=>k16 f u14 u66);let u69:=fun f=>k74 u67 f;let u70:=fun f=>k165 u68 f;k23 u70 u69 u56
  have k325:T 2 1→F 14 0→F 41 2→False:=fun a0 a1 a2=>let u0:=fun f=>k89 a0 f;let u1:=fun f=>k94 a0 f;let u2:=fun f=>k304 f;let u3:=dne (fun f=>k20 a1 u0 f);let u4:=dne (fun f=>k54 f u1 a2);let u5:=fun f=>k181 u3 f;let u6:=fun f=>k259 f u4;k34 u6 u2 u5
  have k326:T 45 1→F 21 2→False:=fun a0 a1=>let u0:=fun f=>k144 f a0;let u1:=fun f=>k237 f a0;let u2:=fun f=>k298 f;let u3:=fun f=>k305 f;let u4:=dne (fun f=>k11 u2 u0 f);let u5:=dne (fun f=>k28 f u1 a1);let u6:=fun f=>k143 u4 f;let u7:=fun f=>k231 u5 f;k35 u7 u3 u6
  have k327:T 23 1→F 40 0→F 39 2→False:=fun a0 a1 a2=>let u0:=fun f=>k247 a0 f;let u1:=fun f=>k250 a0 f;let u2:=fun f=>k303 f;let u3:=dne (fun f=>k51 f u0 a2);let u4:=dne (fun f=>k53 a1 u1 f);let u5:=fun f=>k255 f u3;let u6:=fun f=>k258 f u4;k33 u5 u2 u6
  have k328:T 23 2→T 16 0→False:=fun a0 a1=>let u0:=fun f=>k196 a1 f;let u1:=fun f=>k199 a1 f;let u2:=fun f=>k245 a0 f;let u3:=fun f=>k254 a0 f;let u4:=fun f=>k308 f;let u5:=dne (fun f=>k45 u0 f u2);let u6:=dne (fun f=>k48 u1 u4 f);let u7:=fun f=>k232 f u5;let u8:=fun f=>k235 f u6;let u9:=fun f=>k326 f u8;let u10:=dne (fun f=>k28 f u7 u8);let u11:=dne (fun f=>k59 f u9 u3);k236 u10 u11
  have k329:T 23 0→F 45 1→F 18 0→F 39 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k246 a0 f;let u1:=fun f=>k252 a0 f;let u2:=dne (fun f=>k51 u0 f a3);let u3:=dne (fun f=>k59 u1 a1 f);let u4:=fun f=>k205 f u2;let u5:=fun f=>k209 f u3;k25 a2 u4 u5
  have k330:T 0 1→F 18 0→F 16 2→F 39 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k71 a0 f;let u1:=fun f=>k74 a0 f;let u2:=fun f=>k308 f;let u3:=dne (fun f=>k23 f u1 a2);let u4:=fun f=>k196 u3 f;let u5:=fun f=>k199 u3 f;let u6:=fun f=>k328 f u3;let u7:=dne (fun f=>k48 u5 u2 f);let u8:=fun f=>k235 f u7;let u9:=fun f=>k326 f u8;let u10:=fun f=>k329 f u9 a1 a3;let u11:=dne (fun f=>k30 u10 f u6);let u12:=fun f=>k244 u11 f;let u13:=dne (fun f=>k327 u11 f a3);let u14:=dne (fun f=>k45 u4 u12 f);let u15:=fun f=>k126 f u14;let u16:=fun f=>k127 f u13;k7 u16 u0 u15
  have k331:T 40 0→F 30 0→F 5 2→False:=fun a0 a1 a2=>let u0:=fun f=>k127 f a0;let u1:=fun f=>k287 a0 f;let u2:=fun f=>k312 f;let u3:=dne (fun f=>k7 u0 f a2);let u4:=dne (fun f=>k56 u1 u2 f);let u5:=fun f=>k122 u3 f;let u6:=fun f=>k277 f u4;k40 a1 u5 u6
  have k332:T 23 2→F 40 0→F 5 2→F 16 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k245 a0 f;let u1:=fun f=>k251 a0 f;let u2:=fun f=>k328 a0 f;let u3:=dne (fun f=>k23 u2 f a3);let u4:=dne (fun f=>k53 a1 f u1);let u5:=fun f=>k128 f u4;let u6:=fun f=>k197 u3 f;let u7:=dne (fun f=>k7 f u5 a2);let u8:=dne (fun f=>k45 f u6 u0);k124 u7 u8
  have k333:T 48 2→T 49 2→T 50 2→T 51 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k98 f a2;let u1:=fun f=>k110 f a0;let u2:=fun f=>k120 f a2;let u3:=fun f=>k164 f a3;let u4:=fun f=>k179 f a1;let u5:=fun f=>k195 f a0;let u6:=fun f=>k230 f a2;let u7:=fun f=>k275 f a3;let u8:=fun f=>k286 f a1;let u9:=fun f=>k291 f a0;let u10:=fun f=>k294 f a2;let u11:=fun f=>k299 f;let u12:=fun f=>k301 f;let u13:=fun f=>k306 f;let u14:=fun f=>k307 f;let u15:=fun f=>k308 f;let u16:=fun f=>k324 f a0 a1 u0 a3;let u17:=dne (fun f=>k62 f u16 u10);let u18:=fun f=>k159 f u17;let u19:=fun f=>k184 f u17;let u20:=fun f=>k325 f u19 u9;let u21:=dne (fun f=>k3 f u20 u0);let u22:=dne (fun f=>k14 u18 f u3);let u23:=fun f=>k91 u21 f;let u24:=fun f=>k112 f u22;let u25:=fun f=>k157 u22 f;let u26:=dne (fun f=>k6 f u24 u2);let u27:=dne (fun f=>k21 u23 f u5);let u28:=fun f=>k114 u26 f;let u29:=fun f=>k188 u27 f;let u30:=fun f=>k191 u27 f;let u31:=dne (fun f=>k27 f u29 u6);let u32:=dne (fun f=>k44 u28 u14 f);let u33:=fun f=>k224 u31 f;let u34:=fun f=>k281 f u32;let u35:=dne (fun f=>k41 f u25 u34);let u36:=dne (fun f=>k43 u33 u13 f);let u37:=fun f=>k239 f u35;let u38:=fun f=>k267 f u35;let u39:=fun f=>k283 u36 f;let u40:=dne (fun f=>k29 u37 u12 f);let u41:=dne (fun f=>k38 u38 f u7);let u42:=dne (fun f=>k46 f u30 u39);let u43:=fun f=>k105 f u42;let u44:=fun f=>k242 u40 f;let u45:=fun f=>k262 f u41;let u46:=fun f=>k271 u41 f;let u47:=dne (fun f=>k5 u43 f u1);let u48:=dne (fun f=>k57 f u46 u44);let u49:=fun f=>k79 f u48;let u50:=fun f=>k103 u47 f;let u51:=fun f=>k168 f u48;let u52:=dne (fun f=>k16 u51 u11 f);let u53:=dne (fun f=>k18 f u50 u4);let u54:=fun f=>k166 u52 f;let u55:=fun f=>k175 u53 f;let u56:=fun f=>k330 f u55 u54 u8;let u57:=dne (fun f=>k0 u49 u56 f);let u58:=fun f=>k72 u57 f;let u59:=fun f=>k78 u57 f;let u60:=dne (fun f=>k36 f u45 u59);let u61:=fun f=>k264 u60 f;let u62:=fun f=>k331 f u61 u58;let u63:=fun f=>k332 f u62 u58 u54;let u64:=fun f=>k327 f u62 u8;let u65:=dne (fun f=>k30 f u64 u63);let u66:=fun f=>k243 u65 f;let u67:=dne (fun f=>k329 u65 f u55 u8);let u68:=dne (fun f=>k326 u67 f);let u69:=fun f=>k233 u68 f;let u70:=fun f=>k235 u68 f;let u71:=dne (fun f=>k45 u66 f u69);let u72:=dne (fun f=>k48 f u15 u70);let u73:=fun f=>k197 f u71;let u74:=fun f=>k199 f u72;k23 u74 u73 u54
  have k334:F 45 1→T 23 0→F 48 2→F 39 2→F 13 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k252 a1 f;let u1:=fun f=>k297 f;let u2:=fun f=>k298 f;let u3:=dne (fun f=>k329 a1 a0 f a3);let u4:=dne (fun f=>k59 u0 a0 f);let u5:=fun f=>k145 f u4;let u6:=fun f=>k170 f u3;let u7:=fun f=>k175 f u3;let u8:=dne (fun f=>k11 u2 f u5);let u9:=dne (fun f=>k18 u7 f a4);let u10:=fun f=>k103 f u9;let u11:=fun f=>k141 u8 f;let u12:=dne (fun f=>k17 u6 u11 f);let u13:=fun f=>k84 f u12;let u14:=fun f=>k101 f u12;let u15:=dne (fun f=>k2 u1 f u13);let u16:=dne (fun f=>k5 f u10 u14);let u17:=fun f=>k86 u15 f;let u18:=fun f=>k108 u16 f;k64 u18 u17 a2
  have k335:T 0 2→F 40 0→F 23 1→F 48 2→F 39 2→F 13 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k72 a0 f;let u1:=fun f=>k75 a0 f;let u2:=fun f=>k308 f;let u3:=fun f=>k332 f a1 u0 u1;let u4:=dne (fun f=>k30 f a2 u3);let u5:=fun f=>k243 u4 f;let u6:=dne (fun f=>k334 f u4 a3 a4 a5);let u7:=dne (fun f=>k326 u6 f);let u8:=fun f=>k233 u7 f;let u9:=fun f=>k235 u7 f;let u10:=dne (fun f=>k45 u5 f u8);let u11:=dne (fun f=>k48 f u2 u9);let u12:=fun f=>k197 f u10;let u13:=fun f=>k199 f u11;k23 u13 u12 u1
  have k336:T 47 1→F 14 0→F 8 2→False:=fun a0 a1 a2=>let u0:=fun f=>k151 f a0;let u1:=fun f=>k185 f a0;let u2:=fun f=>k309 f;let u3:=dne (fun f=>k12 f u0 a2);let u4:=dne (fun f=>k20 a1 u1 f);let u5:=fun f=>k148 u3 f;let u6:=fun f=>k183 u4 f;k49 u5 u2 u6
  have k337:T 10 1→F 31 0→F 4 2→False:=fun a0 a1 a2=>let u0:=fun f=>k112 f a0;let u1:=fun f=>k157 a0 f;let u2:=fun f=>k307 f;let u3:=dne (fun f=>k6 f u0 a2);let u4:=dne (fun f=>k41 a1 u1 f);let u5:=fun f=>k114 u3 f;let u6:=fun f=>k281 u4 f;k44 u5 u2 u6
  have k338:T 41 0→F 48 2→False:=fun a0 a1=>let u0:=fun f=>k284 f a0;let u1:=fun f=>k289 a0 f;let u2:=fun f=>k297 f;let u3:=fun f=>k310 f;let u4:=dne (fun f=>k50 u0 u3 f);let u5:=dne (fun f=>k64 u1 f a1);let u6:=fun f=>k85 f u4;let u7:=fun f=>k86 f u5;k2 u2 u7 u6
  have k339:T 31 0→F 44 0→F 29 2→False:=fun a0 a1 a2=>let u0:=fun f=>k239 f a0;let u1:=fun f=>k267 f a0;let u2:=fun f=>k301 f;let u3:=dne (fun f=>k29 u0 u2 f);let u4:=dne (fun f=>k38 u1 f a2);let u5:=fun f=>k242 u3 f;let u6:=fun f=>k271 u4 f;k57 a1 u6 u5
  have k340:T 14 0→F 41 0→F 2 2→False:=fun a0 a1 a2=>let u0:=fun f=>k88 f a0;let u1:=fun f=>k180 a0 f;let u2:=fun f=>k304 f;let u3:=dne (fun f=>k3 u0 f a2);let u4:=dne (fun f=>k34 u1 u2 f);let u5:=fun f=>k94 u3 f;let u6:=fun f=>k260 u4 f;k54 a1 u5 u6
  have k341:T 16 0→F 23 1→F 48 2→F 39 2→F 13 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k199 a0 f;let u1:=fun f=>k308 f;let u2:=fun f=>k328 f a0;let u3:=dne (fun f=>k30 f a1 u2);let u4:=dne (fun f=>k48 u0 u1 f);let u5:=fun f=>k235 f u4;let u6:=fun f=>k326 f u5;k334 u6 u3 a2 a3 a4
  have k342:F 23 1→F 16 2→F 28 1→F 0 0→F 48 2→F 39 2→F 13 2→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k341 f a0 a4 a5 a6;let u1:=dne (fun f=>k23 u0 f a1);let u2:=fun f=>k74 f u1;let u3:=dne (fun f=>k0 a3 u2 f);let u4:=fun f=>k72 u3 f;let u5:=fun f=>k78 u3 f;let u6:=dne (fun f=>k335 u3 f a0 a4 a5 a6);let u7:=dne (fun f=>k36 f a2 u5);let u8:=fun f=>k264 u7 f;k331 u6 u8 u4
  have k343:T 49 2→T 50 2→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k98 f a1;let u1:=fun f=>k120 f a1;let u2:=fun f=>k155 f a2;let u3:=fun f=>k164 f a2;let u4:=fun f=>k179 f a0;let u5:=fun f=>k275 f a2;let u6:=fun f=>k286 f a0;let u7:=fun f=>k294 f a1;let u8:=fun f=>k299 f;let u9:=fun f=>k333 f a0 a1 a2;let u10:=fun f=>k338 f u9;let u11:=fun f=>k340 f u10 u0;let u12:=fun f=>k336 f u11 u2;let u13:=dne (fun f=>k62 f u12 u7);let u14:=fun f=>k159 f u13;let u15:=dne (fun f=>k14 u14 f u3);let u16:=dne (fun f=>k337 u15 f u1);let u17:=dne (fun f=>k339 u16 f u5);let u18:=fun f=>k79 f u17;let u19:=fun f=>k168 f u17;let u20:=fun f=>k267 f u16;let u21:=dne (fun f=>k16 u19 u8 f);let u22:=dne (fun f=>k38 u20 f u5);let u23:=fun f=>k166 u21 f;let u24:=fun f=>k262 f u22;let u25:=dne (fun f=>k342 f u23 u24 u18 u9 u6 u4);let u26:=fun f=>k247 u25 f;let u27:=dne (fun f=>k327 u25 f u6);let u28:=dne (fun f=>k51 f u26 u6);let u29:=fun f=>k204 f u28;let u30:=fun f=>k330 f u29 u23 u6;let u31:=dne (fun f=>k0 u18 u30 f);let u32:=fun f=>k72 u31 f;let u33:=fun f=>k78 u31 f;let u34:=dne (fun f=>k331 u27 f u32);let u35:=dne (fun f=>k36 f u24 u33);k264 u35 u34
  have k344:T 13 1→F 18 2→F 45 1→F 48 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k103 f a0;let u1:=fun f=>k176 a0 f;let u2:=fun f=>k297 f;let u3:=fun f=>k298 f;let u4:=dne (fun f=>k25 f u1 a1);let u5:=fun f=>k170 f u4;let u6:=fun f=>k207 u4 f;let u7:=dne (fun f=>k59 u6 a2 f);let u8:=fun f=>k145 f u7;let u9:=dne (fun f=>k11 u3 f u8);let u10:=fun f=>k141 u9 f;let u11:=dne (fun f=>k17 u5 u10 f);let u12:=fun f=>k84 f u11;let u13:=fun f=>k101 f u11;let u14:=dne (fun f=>k2 u2 f u12);let u15:=dne (fun f=>k5 f u0 u13);let u16:=fun f=>k86 u14 f;let u17:=fun f=>k108 u15 f;k64 u17 u16 a3
  have k345:T 48 0→T 13 2→F 20 2→False:=fun a0 a1 a2=>let u0:=fun f=>k104 f a1;let u1:=fun f=>k108 f a0;let u2:=fun f=>k174 a1 f;let u3:=fun f=>k193 f a0;let u4:=fun f=>k300 f;let u5:=fun f=>k306 f;let u6:=dne (fun f=>k5 u1 f u0);let u7:=dne (fun f=>k24 f u4 u2);let u8:=fun f=>k106 u6 f;let u9:=fun f=>k202 u7 f;let u10:=dne (fun f=>k46 u9 u8 f);let u11:=fun f=>k192 f u10;let u12:=fun f=>k283 f u10;let u13:=dne (fun f=>k21 u3 f u11);let u14:=dne (fun f=>k43 f u5 u12);let u15:=fun f=>k188 u13 f;let u16:=fun f=>k224 f u14;k27 u16 u15 a2
  have k346:T 23 1→F 48 2→F 39 0→F 13 0→F 20 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k247 a0 f;let u1:=fun f=>k253 a0 f;let u2:=fun f=>k297 f;let u3:=fun f=>k298 f;let u4:=dne (fun f=>k51 a2 u0 f);let u5:=fun f=>k206 f u4;let u6:=fun f=>k344 f u5 u1 a1;let u7:=dne (fun f=>k18 a3 u6 f);let u8:=fun f=>k104 f u7;let u9:=fun f=>k345 f u7 a4;let u10:=dne (fun f=>k64 u9 f a1);let u11:=fun f=>k86 f u10;let u12:=fun f=>k109 f u10;let u13:=dne (fun f=>k2 u2 u11 f);let u14:=dne (fun f=>k5 f u12 u8);let u15:=fun f=>k84 u13 f;let u16:=fun f=>k99 u14 f;let u17:=dne (fun f=>k17 u16 f u15);let u18:=fun f=>k141 f u17;let u19:=fun f=>k171 u17 f;let u20:=dne (fun f=>k11 u3 u18 f);let u21:=dne (fun f=>k25 f u19 u5);let u22:=fun f=>k145 u20 f;let u23:=fun f=>k207 u21 f;k59 u23 u1 u22
  have k347:T 21 2→F 23 1→F 16 2→F 28 1→F 0 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k233 a0 f;let u1:=fun f=>k235 a0 f;let u2:=fun f=>k308 f;let u3:=dne (fun f=>k48 f u2 u1);let u4:=fun f=>k199 f u3;let u5:=dne (fun f=>k23 u4 f a2);let u6:=fun f=>k74 f u5;let u7:=fun f=>k197 u5 f;let u8:=dne (fun f=>k0 a4 u6 f);let u9:=dne (fun f=>k45 f u7 u0);let u10:=fun f=>k72 u8 f;let u11:=fun f=>k78 u8 f;let u12:=fun f=>k243 f u9;let u13:=dne (fun f=>k30 u12 a1 f);let u14:=dne (fun f=>k36 f a3 u11);let u15:=fun f=>k264 u14 f;let u16:=fun f=>k331 f u15 u10;k332 u13 u16 u10 a2
  have k348:T 23 2→F 23 1→F 16 2→F 28 1→F 0 0→F 48 2→F 39 0→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k248 a0 f;let u1:=fun f=>k254 a0 f;let u2:=dne (fun f=>k342 a1 a2 a3 a4 a5 u0 f);let u3:=fun f=>k347 f a1 a2 a3 a4;let u4:=dne (fun f=>k51 a6 f u0);let u5:=fun f=>k177 u2 f;let u6:=fun f=>k205 f u4;let u7:=fun f=>k326 f u3;let u8:=dne (fun f=>k25 f u6 u5);let u9:=dne (fun f=>k59 f u7 u1);k207 u8 u9
  have k349:F 48 2→T 50 2→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k98 f a1;let u1:=fun f=>k120 f a1;let u2:=fun f=>k155 f a2;let u3:=fun f=>k164 f a2;let u4:=fun f=>k230 f a1;let u5:=fun f=>k275 f a2;let u6:=fun f=>k294 f a1;let u7:=fun f=>k297 f;let u8:=fun f=>k298 f;let u9:=fun f=>k299 f;let u10:=fun f=>k314 f;let u11:=fun f=>k338 f a0;let u12:=fun f=>k340 f u11 u0;let u13:=fun f=>k343 f a1 a2;let u14:=dne (fun f=>k66 f u10 u13);let u15:=fun f=>k178 f u14;let u16:=fun f=>k285 f u14;let u17:=fun f=>k336 f u12 u2;let u18:=fun f=>k346 f a0 u16 u15 u4;let u19:=dne (fun f=>k62 f u17 u6);let u20:=fun f=>k159 f u19;let u21:=dne (fun f=>k14 u20 f u3);let u22:=dne (fun f=>k337 u21 f u1);let u23:=dne (fun f=>k339 u22 f u5);let u24:=fun f=>k79 f u23;let u25:=fun f=>k168 f u23;let u26:=fun f=>k267 f u22;let u27:=dne (fun f=>k16 u25 u9 f);let u28:=dne (fun f=>k38 u26 f u5);let u29:=fun f=>k166 u27 f;let u30:=fun f=>k262 f u28;let u31:=fun f=>k347 f u18 u29 u30 u24;let u32:=fun f=>k348 f u18 u29 u30 u24 a0 u16;let u33:=dne (fun f=>k30 f u18 u32);let u34:=fun f=>k252 u33 f;let u35:=fun f=>k326 f u31;let u36:=dne (fun f=>k59 u34 u35 f);let u37:=fun f=>k145 f u36;let u38:=fun f=>k209 f u36;let u39:=fun f=>k344 f u38 u35 a0;let u40:=dne (fun f=>k11 u8 f u37);let u41:=dne (fun f=>k18 u15 u39 f);let u42:=fun f=>k104 f u41;let u43:=fun f=>k141 u40 f;let u44:=fun f=>k345 f u41 u4;let u45:=dne (fun f=>k64 u44 f a0);let u46:=fun f=>k86 f u45;let u47:=fun f=>k109 f u45;let u48:=dne (fun f=>k2 u7 u46 f);let u49:=dne (fun f=>k5 f u47 u42);let u50:=fun f=>k84 u48 f;let u51:=fun f=>k99 u49 f;k17 u51 u43 u50
  have k350:T 35 0→F 3 2→F 13 0→False:=fun a0 a1 a2=>let u0:=fun f=>k105 f a0;let u1:=fun f=>k202 f a0;let u2:=fun f=>k300 f;let u3:=dne (fun f=>k5 u0 f a1);let u4:=dne (fun f=>k24 u1 u2 f);let u5:=fun f=>k103 u3 f;let u6:=fun f=>k174 f u4;k18 a2 u5 u6
  have k351:T 29 1→F 44 0→F 40 0→F 34 0→T 45 2→F 16 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k262 f a0;let u1:=fun f=>k271 a0 f;let u2:=fun f=>k299 f;let u3:=dne (fun f=>k57 a1 u1 f);let u4:=fun f=>k81 f u3;let u5:=fun f=>k169 f u3;let u6:=fun f=>k316 f u3 a4;let u7:=dne (fun f=>k16 f u2 u5);let u8:=dne (fun f=>k53 a2 u6 f);let u9:=fun f=>k129 f u8;let u10:=fun f=>k165 u7 f;let u11:=fun f=>k321 f u9 a2;let u12:=dne (fun f=>k23 u10 f a5);let u13:=fun f=>k74 f u12;let u14:=dne (fun f=>k315 u12 a3 f u4);let u15:=dne (fun f=>k0 f u13 u4);let u16:=fun f=>k76 u15 f;let u17:=fun f=>k122 u14 f;let u18:=dne (fun f=>k36 u16 u0 f);let u19:=dne (fun f=>k40 u11 u17 f);k266 u18 u19
  have k352:T 30 2→F 28 0→F 6 2→False:=fun a0 a1 a2=>let u0:=fun f=>k266 f a0;let u1:=fun f=>k279 a0 f;let u2:=fun f=>k313 f;let u3:=dne (fun f=>k36 a1 f u0);let u4:=dne (fun f=>k61 f u2 u1);let u5:=fun f=>k133 f u3;let u6:=fun f=>k135 f u4;k9 u6 u5 a2
  have k353:T 16 1→F 30 2→F 28 0→T 23 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k197 a0 f;let u1:=fun f=>k243 a3 f;let u2:=fun f=>k249 a3 f;let u3:=dne (fun f=>k45 u1 u0 f);let u4:=fun f=>k126 f u3;let u5:=fun f=>k321 f u4 u2;let u6:=dne (fun f=>k40 u5 f a1);let u7:=fun f=>k122 f u6;let u8:=fun f=>k265 f u6;let u9:=dne (fun f=>k315 a0 u1 u7 f);let u10:=dne (fun f=>k36 a2 u8 f);k78 u9 u10
  have k354:F 44 0→T 23 0→T 45 2→F 16 2→T 51 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k139 f a4;let u1:=fun f=>k243 a1 f;let u2:=fun f=>k249 a1 f;let u3:=fun f=>k275 f a4;let u4:=fun f=>k299 f;let u5:=fun f=>k351 f a0 u2 u1 a2 a3;let u6:=dne (fun f=>k38 f u5 u3);let u7:=fun f=>k261 f u6;let u8:=fun f=>k352 f u7 u0;let u9:=fun f=>k353 f u8 u7 a1;let u10:=dne (fun f=>k23 f u9 a3);let u11:=fun f=>k73 f u10;let u12:=fun f=>k165 f u10;let u13:=fun f=>k320 f a3 u8 a0 u3;let u14:=dne (fun f=>k16 u12 u4 f);let u15:=dne (fun f=>k45 u1 u13 f);let u16:=fun f=>k126 f u15;let u17:=fun f=>k169 u14 f;let u18:=fun f=>k321 f u16 u2;let u19:=dne (fun f=>k40 u18 f u8);let u20:=dne (fun f=>k57 a0 f u17);let u21:=fun f=>k265 f u19;k322 u20 u11 u21 u3
  have k355:T 15 1→F 35 0→F 20 2→False:=fun a0 a1 a2=>let u0:=fun f=>k188 a0 f;let u1:=fun f=>k191 a0 f;let u2:=fun f=>k306 f;let u3:=dne (fun f=>k27 f u0 a2);let u4:=dne (fun f=>k46 a1 u1 f);let u5:=fun f=>k224 u3 f;let u6:=fun f=>k283 f u4;k43 u5 u2 u6
  have k356:T 18 2→F 12 1→F 3 2→F 13 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k172 f a0;let u1:=fun f=>k177 f a0;let u2:=dne (fun f=>k17 f a1 u0);let u3:=dne (fun f=>k18 a3 f u1);let u4:=fun f=>k99 f u2;let u5:=fun f=>k103 f u3;k5 u4 u5 a2
  have k357:T 45 2→F 16 2→F 23 1→F 44 0→T 51 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k254 f a0;let u1:=fun f=>k354 a3 f a0 a1 a4;k30 u1 a2 u0
  have k358:T 45 0→F 23 1→F 18 2→F 39 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k207 f a0;let u1:=fun f=>k252 f a0;let u2:=dne (fun f=>k25 u0 f a2);let u3:=dne (fun f=>k30 u1 a1 f);let u4:=fun f=>k205 u2 f;let u5:=fun f=>k248 u3 f;k51 a3 u4 u5
  have k359:T 45 2→F 23 1→F 44 0→T 51 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k238 f a0;let u1:=fun f=>k254 f a0;let u2:=dne (fun f=>k357 a0 f a1 a2 a3);let u3:=dne (fun f=>k30 f a1 u1);let u4:=fun f=>k243 u3 f;k318 u2 u4 u0
  have k360:T 45 1→F 18 2→F 12 1→False:=fun a0 a1 a2=>let u0:=fun f=>k144 f a0;let u1:=fun f=>k208 f a0;let u2:=fun f=>k298 f;let u3:=dne (fun f=>k11 u2 u0 f);let u4:=dne (fun f=>k25 f u1 a1);let u5:=fun f=>k142 u3 f;let u6:=fun f=>k170 f u4;k17 u6 a2 u5
  have k361:T 16 2→F 30 0→F 5 2→F 34 1→F 6 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k75 f a0;let u1:=fun f=>k198 a0 f;let u2:=dne (fun f=>k45 f a3 u1);let u3:=fun f=>k124 f u2;let u4:=dne (fun f=>k7 u3 f a2);let u5:=fun f=>k71 f u4;let u6:=fun f=>k122 u4 f;let u7:=dne (fun f=>k0 f u5 u0);let u8:=dne (fun f=>k40 a1 u6 f);let u9:=fun f=>k76 u7 f;k352 u8 u9 a4
  have k362:T 5 1→F 30 0→F 44 0→T 51 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k71 f a0;let u1:=fun f=>k122 a0 f;let u2:=fun f=>k139 f a3;let u3:=fun f=>k275 f a3;let u4:=dne (fun f=>k40 a1 u1 f);let u5:=dne (fun f=>k352 u4 f u2);let u6:=fun f=>k37 u5 f;let u7:=fun f=>k76 f u5;let u8:=fun f=>k322 f u7 u6 u3;let u9:=dne (fun f=>k0 u7 u0 f);let u10:=dne (fun f=>k57 a2 u8 f);k81 u9 u10
  have k363:T 44 2→F 34 0→F 5 1→F 16 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k81 f a0;let u1:=fun f=>k169 f a0;let u2:=fun f=>k299 f;let u3:=fun f=>k315 f a1 a2 u0;let u4:=dne (fun f=>k16 f u2 u1);let u5:=dne (fun f=>k23 f u3 a3);k165 u4 u5
  have k364:T 23 1→T 50 2→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k98 f a1;let u1:=fun f=>k139 f a2;let u2:=fun f=>k164 f a2;let u3:=fun f=>k230 f a1;let u4:=fun f=>k244 a0 f;let u5:=fun f=>k247 a0 f;let u6:=fun f=>k250 a0 f;let u7:=fun f=>k275 f a2;let u8:=fun f=>k294 f a1;let u9:=fun f=>k303 f;let u10:=fun f=>k314 f;let u11:=fun f=>k343 f a1 a2;let u12:=dne (fun f=>k349 f a1 a2);let u13:=dne (fun f=>k66 f u10 u11);let u14:=fun f=>k110 f u12;let u15:=fun f=>k178 f u13;let u16:=fun f=>k195 f u12;let u17:=fun f=>k285 f u13;let u18:=fun f=>k291 f u12;let u19:=fun f=>k350 f u14 u15;let u20:=fun f=>k355 f u19 u3;let u21:=dne (fun f=>k21 f u20 u16);let u22:=dne (fun f=>k51 u17 u5 f);let u23:=fun f=>k91 f u21;let u24:=fun f=>k256 f u22;let u25:=dne (fun f=>k3 u23 f u0);let u26:=dne (fun f=>k33 f u9 u24);let u27:=fun f=>k257 u26 f;let u28:=dne (fun f=>k325 u25 f u18);let u29:=dne (fun f=>k53 u27 u6 f);let u30:=fun f=>k129 f u29;let u31:=fun f=>k184 u28 f;let u32:=fun f=>k321 f u30 u27;let u33:=fun f=>k361 f u32 u30 u4 u1;let u34:=dne (fun f=>k62 u31 f u8);let u35:=fun f=>k160 f u34;let u36:=dne (fun f=>k14 f u35 u2);let u37:=fun f=>k156 u36 f;let u38:=fun f=>k319 f u37 u7;let u39:=fun f=>k362 f u32 u38 a2;let u40:=dne (fun f=>k7 f u39 u30);let u41:=fun f=>k70 f u40;let u42:=fun f=>k124 u40 f;let u43:=fun f=>k363 f u42 u39 u33;let u44:=dne (fun f=>k57 u38 f u43);let u45:=dne (fun f=>k322 u44 u41 f u7);let u46:=fun f=>k37 f u45;let u47:=fun f=>k265 u45 f;let u48:=fun f=>k352 f u46 u1;k40 u32 u47 u48
  have k365:T 50 2→T 51 2→False:=fun a0 a1=>let u0:=fun f=>k98 f a0;let u1:=fun f=>k164 f a1;let u2:=fun f=>k230 f a0;let u3:=fun f=>k275 f a1;let u4:=fun f=>k294 f a0;let u5:=fun f=>k297 f;let u6:=fun f=>k314 f;let u7:=fun f=>k343 f a0 a1;let u8:=dne (fun f=>k349 f a0 a1);let u9:=fun f=>k364 f a0 a1;let u10:=dne (fun f=>k66 f u6 u7);let u11:=fun f=>k87 f u8;let u12:=fun f=>k110 f u8;let u13:=fun f=>k178 f u10;let u14:=fun f=>k195 f u8;let u15:=fun f=>k285 f u10;let u16:=fun f=>k291 f u8;let u17:=fun f=>k350 f u12 u13;let u18:=fun f=>k355 f u17 u2;let u19:=dne (fun f=>k2 u5 f u11);let u20:=dne (fun f=>k21 f u18 u14);let u21:=fun f=>k83 u19 f;let u22:=fun f=>k91 f u20;let u23:=fun f=>k356 f u21 u12 u13;let u24:=fun f=>k358 f u9 u23 u15;let u25:=fun f=>k360 f u23 u21;let u26:=dne (fun f=>k3 u22 f u0);let u27:=dne (fun f=>k59 u24 u25 f);let u28:=dne (fun f=>k325 u26 f u16);let u29:=dne (fun f=>k359 u27 u9 f a1);let u30:=fun f=>k184 u28 f;let u31:=dne (fun f=>k319 u29 f u3);let u32:=dne (fun f=>k62 u30 f u4);let u33:=fun f=>k156 f u31;let u34:=fun f=>k160 f u32;k14 u33 u34 u1
  have k366:T 2 1→F 47 1→F 14 0→F 50 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k89 a0 f;let u1:=fun f=>k97 a0 f;let u2:=dne (fun f=>k20 a2 u0 f);let u3:=dne (fun f=>k67 f u1 a3);let u4:=fun f=>k186 u2 f;let u5:=fun f=>k292 f u3;k62 u5 a1 u4
  have k367:F 4 2→F 4 1→F 31 0→F 10 2→False:=fun a0 a1 a2 a3=>let u0:=dne (fun f=>k6 f a1 a0);let u1:=fun f=>k111 u0 f;let u2:=fun f=>k337 f a2 a0;k14 u1 u2 a3
  have k368:T 48 1→F 41 0→F 31 0→T 51 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k155 f a3;let u1:=fun f=>k164 f a3;let u2:=fun f=>k194 f a0;let u3:=fun f=>k290 f a0;let u4:=fun f=>k311 f;let u5:=fun f=>k365 f a3;let u6:=dne (fun f=>k54 a1 u3 f);let u7:=fun f=>k95 f u6;let u8:=fun f=>k340 f a1 u7;let u9:=fun f=>k336 f u8 u0;let u10:=fun f=>k366 f u9 u8 u5;let u11:=dne (fun f=>k3 f u10 u7);let u12:=fun f=>k91 u11 f;let u13:=fun f=>k96 u11 f;let u14:=dne (fun f=>k21 u12 u2 f);let u15:=dne (fun f=>k67 u13 f u5);let u16:=fun f=>k119 f u15;let u17:=fun f=>k189 u14 f;let u18:=fun f=>k229 f u15;let u19:=dne (fun f=>k367 f u16 a2 u1);let u20:=dne (fun f=>k27 f u18 u17);let u21:=fun f=>k117 u19 f;let u22:=fun f=>k226 u20 f;k55 u22 u4 u21
  have k369:T 20 2→F 35 2→F 15 0→False:=fun a0 a1 a2=>let u0:=fun f=>k189 f a0;let u1:=fun f=>k225 a0 f;let u2:=fun f=>k306 f;let u3:=dne (fun f=>k21 a2 f u0);let u4:=dne (fun f=>k43 f u2 u1);let u5:=fun f=>k191 u3 f;let u6:=fun f=>k282 u4 f;k46 u6 u5 a1
  have k370:T 20 0→F 31 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k164 f a2;let u1:=fun f=>k226 a0 f;let u2:=fun f=>k228 a0 f;let u3:=fun f=>k311 f;let u4:=fun f=>k365 f a2;let u5:=dne (fun f=>k55 u1 u3 f);let u6:=dne (fun f=>k67 u2 f u4);let u7:=fun f=>k117 f u5;let u8:=fun f=>k119 f u6;k367 u7 u8 a1 u0
  have k371:T 12 1→F 31 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k83 f a0;let u1:=fun f=>k100 f a0;let u2:=fun f=>k155 f a2;let u3:=fun f=>k297 f;let u4:=fun f=>k365 f a2;let u5:=fun f=>k370 f a1 a2;let u6:=dne (fun f=>k2 u3 u0 f);let u7:=fun f=>k87 u6 f;let u8:=fun f=>k338 f u7;let u9:=fun f=>k368 f u8 a1 a2;let u10:=dne (fun f=>k64 f u9 u7);let u11:=fun f=>k108 f u10;let u12:=fun f=>k193 f u10;let u13:=dne (fun f=>k5 u11 u1 f);let u14:=fun f=>k107 u13 f;let u15:=fun f=>k369 f u14 u12;let u16:=dne (fun f=>k27 u5 f u15);let u17:=fun f=>k188 f u16;let u18:=fun f=>k229 u16 f;let u19:=dne (fun f=>k21 u12 u17 f);let u20:=dne (fun f=>k67 f u18 u4);let u21:=fun f=>k93 f u19;let u22:=fun f=>k96 f u20;let u23:=fun f=>k340 f u8 u21;let u24:=dne (fun f=>k3 u22 f u21);let u25:=fun f=>k336 f u23 u2;k366 u24 u25 u23 u4
  have k372:T 15 2→F 2 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k93 f a0;let u1:=fun f=>k155 f a2;let u2:=fun f=>k195 a0 f;let u3:=fun f=>k338 f u2;let u4:=fun f=>k340 f u3 u0;let u5:=fun f=>k365 f a2;let u6:=dne (fun f=>k3 a1 f u0);let u7:=fun f=>k336 f u4 u1;k366 u6 u7 u4 u5
  have k373:F 3 2→F 35 0→T 18 2→F 12 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k317 f a1 a0;k356 a2 a3 a0 u0
  have k374:T 15 0→T 18 2→F 31 0→T 51 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k190 a0 f;let u1:=fun f=>k193 a0 f;let u2:=fun f=>k371 f a2 a3;let u3:=dne (fun f=>k373 f u0 a1 u2);let u4:=fun f=>k110 u3 f;let u5:=fun f=>k338 f u4;let u6:=fun f=>k368 f u5 a2 a3;k64 u1 u6 u4
  have k375:T 20 1→F 15 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k188 f a0;let u1:=fun f=>k229 a0 f;let u2:=fun f=>k365 f a2;let u3:=dne (fun f=>k21 a1 u0 f);let u4:=dne (fun f=>k67 f u1 u2);let u5:=fun f=>k96 f u4;k372 u3 u5 a2
  have k376:T 18 2→F 31 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k370 f a1 a2;let u1:=fun f=>k371 f a1 a2;let u2:=fun f=>k374 f a0 a1 a2;let u3:=fun f=>k375 f u2 a2;let u4:=dne (fun f=>k27 u0 u3 f);let u5:=dne (fun f=>k369 u4 f u2);let u6:=fun f=>k47 f u5;let u7:=fun f=>k107 f u5;let u8:=fun f=>k317 f u6 u7;k356 a0 u1 u7 u8
  have k377:F 15 0→F 35 2→F 20 0→T 51 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k369 f a1 a0;let u1:=fun f=>k375 f a0 a3;k27 a2 u1 u0
  have k378:T 13 0→F 31 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k173 a0 f;let u1:=fun f=>k300 f;let u2:=fun f=>k370 f a1 a2;let u3:=dne (fun f=>k24 u0 u1 f);let u4:=fun f=>k203 u3 f;let u5:=dne (fun f=>k377 f u4 u2 a2);let u6:=fun f=>k190 u5 f;let u7:=fun f=>k193 u5 f;let u8:=dne (fun f=>k317 a0 u6 f);let u9:=fun f=>k110 u8 f;let u10:=fun f=>k338 f u9;let u11:=fun f=>k368 f u10 a1 a2;k64 u7 u11 u9
  have k379:T 18 0→F 44 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k26 a0 f;let u1:=fun f=>k139 f a2;let u2:=fun f=>k204 a0 f;let u3:=fun f=>k207 a0 f;let u4:=fun f=>k275 f a2;let u5:=fun f=>k303 f;let u6:=fun f=>k339 f a1 u4;let u7:=fun f=>k371 f u6 a2;let u8:=fun f=>k360 f u0 u7;let u9:=dne (fun f=>k59 u3 u8 f);let u10:=dne (fun f=>k359 u9 f a1 a2);let u11:=fun f=>k244 u10 f;let u12:=fun f=>k247 u10 f;let u13:=fun f=>k250 u10 f;let u14:=dne (fun f=>k51 u2 u12 f);let u15:=fun f=>k256 f u14;let u16:=dne (fun f=>k33 f u5 u15);let u17:=fun f=>k257 u16 f;let u18:=dne (fun f=>k53 u17 u13 f);let u19:=fun f=>k129 f u18;let u20:=fun f=>k321 f u19 u17;let u21:=fun f=>k361 f u20 u19 u11 u1;let u22:=fun f=>k362 f u20 a1 a2;let u23:=dne (fun f=>k7 f u22 u19);let u24:=fun f=>k70 f u23;let u25:=fun f=>k124 u23 f;let u26:=fun f=>k351 f a1 u17 u25 u9 u21;let u27:=fun f=>k363 f u25 u22 u21;let u28:=dne (fun f=>k38 f u26 u4);let u29:=dne (fun f=>k57 a1 f u27);let u30:=fun f=>k261 f u28;let u31:=dne (fun f=>k322 u29 u24 f u4);let u32:=fun f=>k352 f u30 u1;let u33:=dne (fun f=>k40 u20 f u32);k265 u31 u33
  have k380:T 23 1→F 44 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k139 f a2;let u1:=fun f=>k244 a0 f;let u2:=fun f=>k247 a0 f;let u3:=fun f=>k250 a0 f;let u4:=fun f=>k275 f a2;let u5:=fun f=>k303 f;let u6:=fun f=>k314 f;let u7:=fun f=>k339 f a1 u4;let u8:=fun f=>k376 f u7 a2;let u9:=fun f=>k378 f u7 a2;let u10:=fun f=>k379 f a1 a2;let u11:=dne (fun f=>k25 u10 f u8);let u12:=fun f=>k176 f u11;let u13:=dne (fun f=>k18 u9 u12 f);let u14:=fun f=>k179 u13 f;let u15:=dne (fun f=>k66 f u6 u14);let u16:=fun f=>k285 f u15;let u17:=dne (fun f=>k51 u16 u2 f);let u18:=fun f=>k256 f u17;let u19:=dne (fun f=>k33 f u5 u18);let u20:=fun f=>k257 u19 f;let u21:=dne (fun f=>k53 u20 u3 f);let u22:=fun f=>k129 f u21;let u23:=fun f=>k321 f u22 u20;let u24:=fun f=>k361 f u23 u22 u1 u0;let u25:=fun f=>k362 f u23 a1 a2;let u26:=dne (fun f=>k7 f u25 u22);let u27:=fun f=>k70 f u26;let u28:=fun f=>k124 u26 f;let u29:=fun f=>k363 f u28 u25 u24;let u30:=dne (fun f=>k57 a1 f u29);let u31:=dne (fun f=>k322 u30 u27 f u4);let u32:=fun f=>k37 f u31;let u33:=fun f=>k265 u31 f;let u34:=fun f=>k352 f u32 u0;k40 u23 u33 u34
  have k381:F 44 0→T 51 2→False:=fun a0 a1=>let u0:=fun f=>k275 f a1;let u1:=fun f=>k314 f;let u2:=fun f=>k339 f a0 u0;let u3:=fun f=>k376 f u2 a1;let u4:=fun f=>k378 f u2 a1;let u5:=fun f=>k379 f a0 a1;let u6:=fun f=>k380 f a0 a1;let u7:=dne (fun f=>k25 u5 f u3);let u8:=fun f=>k176 f u7;let u9:=fun f=>k208 u7 f;let u10:=fun f=>k359 f u6 a0 a1;let u11:=dne (fun f=>k18 u4 u8 f);let u12:=dne (fun f=>k59 f u9 u10);let u13:=fun f=>k179 u11 f;let u14:=dne (fun f=>k358 u12 u6 u3 f);let u15:=dne (fun f=>k66 f u1 u13);k285 u14 u15
  have k382:F 18 0→F 12 1→T 23 0→F 18 2→F 45 1→T 51 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=dne (fun f=>k25 a0 f a3);let u1:=fun f=>k164 f a5;let u2:=fun f=>k176 f u0;let u3:=fun f=>k275 f a5;let u4:=fun f=>k297 f;let u5:=fun f=>k307 f;let u6:=fun f=>k311 f;let u7:=fun f=>k314 f;let u8:=dne (fun f=>k329 a2 a4 a0 f);let u9:=fun f=>k365 f a5;let u10:=dne (fun f=>k381 f a5);let u11:=fun f=>k286 u8 f;let u12:=dne (fun f=>k319 u10 f u3);let u13:=dne (fun f=>k66 f u7 u11);let u14:=fun f=>k156 f u12;let u15:=fun f=>k178 f u13;let u16:=fun f=>k280 u12 f;let u17:=dne (fun f=>k14 u14 f u1);let u18:=dne (fun f=>k18 u15 u2 f);let u19:=dne (fun f=>k44 u16 u5 f);let u20:=fun f=>k104 f u18;let u21:=fun f=>k112 f u17;let u22:=fun f=>k115 f u19;let u23:=fun f=>k350 f u20 u15;let u24:=dne (fun f=>k6 f u21 u22);let u25:=fun f=>k116 u24 f;let u26:=fun f=>k118 u24 f;let u27:=dne (fun f=>k55 u25 u6 f);let u28:=dne (fun f=>k67 u26 f u9);let u29:=fun f=>k227 f u27;let u30:=fun f=>k229 f u28;let u31:=fun f=>k345 f u18 u29;let u32:=fun f=>k355 f u23 u29;let u33:=dne (fun f=>k27 f u30 u29);let u34:=fun f=>k187 f u33;let u35:=dne (fun f=>k21 u34 u32 f);let u36:=fun f=>k192 u35 f;let u37:=fun f=>k195 u35 f;let u38:=dne (fun f=>k46 u23 f u36);let u39:=dne (fun f=>k64 u31 f u37);let u40:=fun f=>k86 f u39;let u41:=fun f=>k106 f u38;let u42:=dne (fun f=>k2 u4 u40 f);let u43:=dne (fun f=>k5 f u41 u20);let u44:=fun f=>k84 u42 f;let u45:=fun f=>k99 u43 f;k17 u45 a1 u44
  have k383:T 45 2→F 18 2→F 23 1→T 51 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k60 f a0;let u1:=fun f=>k145 f a0;let u2:=fun f=>k164 f a3;let u3:=fun f=>k254 f a0;let u4:=fun f=>k275 f a3;let u5:=fun f=>k297 f;let u6:=fun f=>k298 f;let u7:=fun f=>k307 f;let u8:=fun f=>k311 f;let u9:=dne (fun f=>k359 a0 a2 f a3);let u10:=fun f=>k365 f a3;let u11:=dne (fun f=>k11 u6 f u1);let u12:=dne (fun f=>k30 f a2 u3);let u13:=fun f=>k141 u11 f;let u14:=dne (fun f=>k319 u9 f u4);let u15:=dne (fun f=>k382 f u13 u12 a1 u0 a3);let u16:=fun f=>k156 f u14;let u17:=fun f=>k170 f u15;let u18:=fun f=>k175 f u15;let u19:=fun f=>k280 u14 f;let u20:=dne (fun f=>k14 u16 f u2);let u21:=dne (fun f=>k17 u17 u13 f);let u22:=dne (fun f=>k44 u19 u7 f);let u23:=fun f=>k84 f u21;let u24:=fun f=>k101 f u21;let u25:=fun f=>k112 f u20;let u26:=fun f=>k115 f u22;let u27:=fun f=>k350 f u24 u18;let u28:=dne (fun f=>k2 u5 f u23);let u29:=dne (fun f=>k6 f u25 u26);let u30:=fun f=>k86 u28 f;let u31:=fun f=>k116 u29 f;let u32:=fun f=>k118 u29 f;let u33:=dne (fun f=>k55 u31 u8 f);let u34:=dne (fun f=>k67 u32 f u10);let u35:=fun f=>k227 f u33;let u36:=fun f=>k229 f u34;let u37:=fun f=>k355 f u27 u35;let u38:=dne (fun f=>k27 f u36 u35);let u39:=fun f=>k187 f u38;let u40:=dne (fun f=>k21 u39 u37 f);let u41:=fun f=>k195 u40 f;let u42:=fun f=>k344 f a1 u0 u41;let u43:=dne (fun f=>k18 u18 u42 f);let u44:=dne (fun f=>k64 f u30 u41);k345 u44 u43 u35
  have k384:F 18 2→F 23 1→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k275 f a2;let u1:=fun f=>k299 f;let u2:=dne (fun f=>k381 f a2);let u3:=fun f=>k383 f a0 a1 a2;let u4:=fun f=>k79 f u2;let u5:=fun f=>k168 f u2;let u6:=fun f=>k270 f u2;let u7:=dne (fun f=>k16 u5 u1 f);let u8:=dne (fun f=>k38 u6 f u0);let u9:=fun f=>k166 u7 f;let u10:=fun f=>k262 f u8;let u11:=fun f=>k347 f a1 u9 u10 u4;let u12:=fun f=>k326 f u11;let u13:=dne (fun f=>k59 f u12 u3);let u14:=fun f=>k207 f u13;let u15:=fun f=>k252 f u13;let u16:=dne (fun f=>k358 u13 a1 a0 f);let u17:=dne (fun f=>k30 u15 a1 f);let u18:=fun f=>k52 u16 f;let u19:=fun f=>k330 f u14 u9 u18;let u20:=dne (fun f=>k0 u4 u19 f);let u21:=fun f=>k72 u20 f;let u22:=fun f=>k78 u20 f;let u23:=dne (fun f=>k332 u17 f u21 u9);let u24:=dne (fun f=>k36 f u10 u22);let u25:=fun f=>k264 u24 f;k331 u23 u25 u21
  have k385:F 23 1→T 51 2→False:=fun a0 a1=>let u0:=fun f=>k275 f a1;let u1:=fun f=>k299 f;let u2:=dne (fun f=>k381 f a1);let u3:=dne (fun f=>k384 f a0 a1);let u4:=fun f=>k26 f u3;let u5:=fun f=>k79 f u2;let u6:=fun f=>k168 f u2;let u7:=fun f=>k206 u3 f;let u8:=fun f=>k270 f u2;let u9:=dne (fun f=>k16 u6 u1 f);let u10:=dne (fun f=>k38 u8 f u0);let u11:=fun f=>k166 u9 f;let u12:=fun f=>k262 f u10;let u13:=fun f=>k330 f u4 u11 u7;let u14:=fun f=>k347 f a0 u11 u12 u5;let u15:=dne (fun f=>k0 u5 u13 f);let u16:=fun f=>k72 u15 f;let u17:=fun f=>k78 u15 f;let u18:=fun f=>k326 f u14;let u19:=fun f=>k329 f u18 u4 u7;let u20:=dne (fun f=>k30 u19 a0 f);let u21:=dne (fun f=>k36 f u12 u17);let u22:=fun f=>k264 u21 f;let u23:=fun f=>k331 f u22 u16;k332 u20 u23 u16 u11
  have k386:T 18 2→T 51 2→False:=fun a0 a1=>let u0:=fun f=>k26 f a0;let u1:=fun f=>k206 a0 f;let u2:=fun f=>k275 f a1;let u3:=fun f=>k299 f;let u4:=dne (fun f=>k376 a0 f a1);let u5:=dne (fun f=>k381 f a1);let u6:=dne (fun f=>k385 f a1);let u7:=fun f=>k79 f u5;let u8:=fun f=>k168 f u5;let u9:=fun f=>k267 f u4;let u10:=dne (fun f=>k327 u6 f u1);let u11:=dne (fun f=>k16 u8 u3 f);let u12:=dne (fun f=>k38 u9 f u2);let u13:=fun f=>k166 u11 f;let u14:=fun f=>k262 f u12;let u15:=fun f=>k330 f u0 u13 u1;let u16:=dne (fun f=>k0 u7 u15 f);let u17:=fun f=>k72 u16 f;let u18:=fun f=>k78 u16 f;let u19:=dne (fun f=>k331 u10 f u17);let u20:=dne (fun f=>k36 f u14 u18);k264 u20 u19
  have k387:F 39 2→F 18 0→T 51 2→False:=fun a0 a1 a2=>let u0:=fun f=>k275 f a2;let u1:=fun f=>k299 f;let u2:=dne (fun f=>k381 f a2);let u3:=dne (fun f=>k385 f a2);let u4:=fun f=>k79 f u2;let u5:=fun f=>k168 f u2;let u6:=fun f=>k270 f u2;let u7:=dne (fun f=>k327 u3 f a0);let u8:=dne (fun f=>k16 u5 u1 f);let u9:=dne (fun f=>k38 u6 f u0);let u10:=fun f=>k166 u8 f;let u11:=fun f=>k262 f u9;let u12:=fun f=>k330 f a1 u10 a0;let u13:=dne (fun f=>k0 u4 u12 f);let u14:=fun f=>k72 u13 f;let u15:=fun f=>k78 u13 f;let u16:=dne (fun f=>k331 u7 f u14);let u17:=dne (fun f=>k36 f u11 u15);k264 u17 u16
  have k388:F 18 0→T 51 2→False:=fun a0 a1=>let u0:=fun f=>k164 f a1;let u1:=fun f=>k275 f a1;let u2:=fun f=>k307 f;let u3:=fun f=>k311 f;let u4:=fun f=>k314 f;let u5:=fun f=>k365 f a1;let u6:=dne (fun f=>k381 f a1);let u7:=dne (fun f=>k385 f a1);let u8:=fun f=>k386 f a1;let u9:=dne (fun f=>k387 f a0 a1);let u10:=dne (fun f=>k25 a0 f u8);let u11:=fun f=>k52 f u9;let u12:=fun f=>k176 f u10;let u13:=fun f=>k286 u9 f;let u14:=dne (fun f=>k319 u6 f u1);let u15:=dne (fun f=>k66 f u4 u13);let u16:=fun f=>k156 f u14;let u17:=fun f=>k178 f u15;let u18:=fun f=>k280 u14 f;let u19:=dne (fun f=>k14 u16 f u0);let u20:=dne (fun f=>k18 u17 u12 f);let u21:=dne (fun f=>k44 u18 u2 f);let u22:=fun f=>k104 f u20;let u23:=fun f=>k112 f u19;let u24:=fun f=>k115 f u21;let u25:=fun f=>k350 f u22 u17;let u26:=dne (fun f=>k6 f u23 u24);let u27:=fun f=>k116 u26 f;let u28:=fun f=>k118 u26 f;let u29:=dne (fun f=>k55 u27 u3 f);let u30:=dne (fun f=>k67 u28 f u5);let u31:=fun f=>k227 f u29;let u32:=fun f=>k229 f u30;let u33:=dne (fun f=>k346 u7 f u11 u17 u31);let u34:=fun f=>k355 f u25 u31;let u35:=dne (fun f=>k27 f u32 u31);let u36:=fun f=>k187 f u35;let u37:=fun f=>k195 f u33;k21 u36 u34 u37
  have k389:T 51 2→False:=fun a0=>let u0:=fun f=>k164 f a0;let u1:=fun f=>k275 f a0;let u2:=fun f=>k298 f;let u3:=fun f=>k307 f;let u4:=fun f=>k311 f;let u5:=fun f=>k365 f a0;let u6:=dne (fun f=>k381 f a0);let u7:=dne (fun f=>k385 f a0);let u8:=dne (fun f=>k388 f a0);let u9:=fun f=>k170 f u8;let u10:=fun f=>k175 f u8;let u11:=fun f=>k204 u8 f;let u12:=fun f=>k207 u8 f;let u13:=fun f=>k253 u7 f;let u14:=dne (fun f=>k319 u6 f u1);let u15:=dne (fun f=>k59 u12 u13 f);let u16:=fun f=>k145 f u15;let u17:=fun f=>k156 f u14;let u18:=fun f=>k280 u14 f;let u19:=dne (fun f=>k11 u2 f u16);let u20:=dne (fun f=>k14 u17 f u0);let u21:=dne (fun f=>k44 u18 u3 f);let u22:=fun f=>k112 f u20;let u23:=fun f=>k115 f u21;let u24:=fun f=>k141 u19 f;let u25:=dne (fun f=>k6 f u22 u23);let u26:=dne (fun f=>k17 u9 u24 f);let u27:=fun f=>k101 f u26;let u28:=fun f=>k116 u25 f;let u29:=fun f=>k118 u25 f;let u30:=fun f=>k350 f u27 u10;let u31:=dne (fun f=>k55 u28 u4 f);let u32:=dne (fun f=>k67 u29 f u5);let u33:=fun f=>k227 f u31;let u34:=fun f=>k229 f u32;let u35:=dne (fun f=>k346 u7 f u11 u10 u33);let u36:=fun f=>k355 f u30 u33;let u37:=dne (fun f=>k27 f u34 u33);let u38:=fun f=>k187 f u37;let u39:=fun f=>k195 f u35;k21 u38 u36 u39
  have k390:F 29 2→T 44 0→F 29 0→F 4 0→F 50 2→F 2 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=dne (fun f=>k38 a2 f a0);let u1:=fun f=>k274 u0 f;let u2:=fun f=>k307 f;let u3:=fun f=>k309 f;let u4:=dne (fun f=>k319 a1 f a0);let u5:=fun f=>k389 f;let u6:=dne (fun f=>k69 f u1 u5);let u7:=fun f=>k153 f u6;let u8:=fun f=>k156 f u4;let u9:=fun f=>k280 u4 f;let u10:=dne (fun f=>k44 u9 u2 f);let u11:=fun f=>k115 f u10;let u12:=dne (fun f=>k6 a3 f u11);let u13:=fun f=>k112 u12 f;let u14:=fun f=>k119 u12 f;let u15:=dne (fun f=>k14 u8 u13 f);let u16:=dne (fun f=>k67 f u14 a4);let u17:=fun f=>k96 f u16;let u18:=fun f=>k161 u15 f;let u19:=fun f=>k292 f u16;let u20:=dne (fun f=>k3 u17 a5 f);let u21:=dne (fun f=>k62 u19 f u18);let u22:=fun f=>k90 u20 f;let u23:=fun f=>k151 f u21;let u24:=fun f=>k185 f u21;let u25:=dne (fun f=>k12 u7 u23 f);let u26:=dne (fun f=>k20 f u24 u22);let u27:=fun f=>k149 u25 f;let u28:=fun f=>k182 u26 f;k49 u28 u3 u27
  have k391:T 8 0→F 6 0→False:=fun a0 a1=>let u0:=fun f=>k146 a0 f;let u1:=fun f=>k153 a0 f;let u2:=fun f=>k302 f;let u3:=fun f=>k389 f;let u4:=dne (fun f=>k32 u0 u2 f);let u5:=dne (fun f=>k69 u1 f u3);let u6:=fun f=>k131 f u4;let u7:=fun f=>k138 f u5;k9 a1 u7 u6
  have k392:T 4 1→T 8 1→F 50 2→False:=fun a0 a1 a2=>let u0:=fun f=>k112 a0 f;let u1:=fun f=>k119 a0 f;let u2:=fun f=>k151 a1 f;let u3:=fun f=>k154 a1 f;let u4:=fun f=>k389 f;let u5:=dne (fun f=>k67 f u1 a2);let u6:=dne (fun f=>k69 f u3 u4);let u7:=fun f=>k162 f u6;let u8:=fun f=>k292 f u5;let u9:=dne (fun f=>k14 u7 u0 f);let u10:=dne (fun f=>k62 u8 u2 f);k161 u9 u10
  have k393:T 8 1→F 31 2→T 20 2→False:=fun a0 a1 a2=>let u0:=fun f=>k154 a0 f;let u1:=fun f=>k227 a2 f;let u2:=fun f=>k230 a2 f;let u3:=fun f=>k307 f;let u4:=fun f=>k311 f;let u5:=fun f=>k389 f;let u6:=fun f=>k392 f a0 u2;let u7:=dne (fun f=>k55 f u4 u1);let u8:=dne (fun f=>k69 f u0 u5);let u9:=fun f=>k116 f u7;let u10:=fun f=>k162 f u8;let u11:=dne (fun f=>k6 u9 u6 f);let u12:=fun f=>k113 u11 f;let u13:=fun f=>k115 u11 f;let u14:=dne (fun f=>k14 u10 f u12);let u15:=dne (fun f=>k44 f u3 u13);let u16:=fun f=>k157 u14 f;let u17:=fun f=>k280 f u15;k41 u17 u16 a1
  have k394:T 47 1→F 14 0→F 50 2→F 2 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k185 f a0;let u1:=fun f=>k293 a0 f;let u2:=dne (fun f=>k20 a1 u0 f);let u3:=dne (fun f=>k67 f u1 a2);let u4:=fun f=>k90 f u2;let u5:=fun f=>k96 f u3;k3 u5 a3 u4
  have k395:T 10 1→F 31 2→F 4 0→False:=fun a0 a1 a2=>let u0:=fun f=>k112 f a0;let u1:=fun f=>k157 a0 f;let u2:=fun f=>k307 f;let u3:=dne (fun f=>k6 a2 u0 f);let u4:=dne (fun f=>k41 f u1 a1);let u5:=fun f=>k115 u3 f;let u6:=fun f=>k280 u4 f;k44 u6 u2 u5
  have k396:F 31 2→F 8 0→T 20 2→F 2 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k227 a2 f;let u1:=fun f=>k230 a2 f;let u2:=fun f=>k309 f;let u3:=fun f=>k311 f;let u4:=fun f=>k393 f a0 a2;let u5:=dne (fun f=>k12 a1 u4 f);let u6:=dne (fun f=>k55 f u3 u0);let u7:=fun f=>k116 f u6;let u8:=fun f=>k149 u5 f;let u9:=fun f=>k152 u5 f;let u10:=fun f=>k395 f a0 u7;let u11:=dne (fun f=>k49 f u2 u8);let u12:=fun f=>k182 f u11;let u13:=fun f=>k394 f u12 u1 a3;let u14:=dne (fun f=>k62 f u13 u9);let u15:=fun f=>k159 f u14;let u16:=fun f=>k292 u14 f;let u17:=dne (fun f=>k14 u15 u10 f);let u18:=dne (fun f=>k67 u16 f u1);let u19:=fun f=>k113 f u17;let u20:=fun f=>k119 f u18;k6 u7 u20 u19
  have k397:T 28 0→F 16 2→T 20 2→F 2 1→F 40 0→T 45 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k37 a0 f;let u1:=fun f=>k76 f a0;let u2:=fun f=>k132 f a0;let u3:=fun f=>k261 a0 f;let u4:=fun f=>k391 f u2;let u5:=dne (fun f=>k396 f u4 a2 a3);let u6:=fun f=>k42 f u5;let u7:=fun f=>k269 f u5;let u8:=fun f=>k319 f u6 u7;let u9:=fun f=>k322 f u1 u0 u7;let u10:=dne (fun f=>k38 u3 f u7);let u11:=dne (fun f=>k57 u8 u9 f);let u12:=fun f=>k81 f u11;let u13:=fun f=>k316 f u11 a5;let u14:=dne (fun f=>k351 u10 u8 a4 f a5 a1);let u15:=dne (fun f=>k0 u1 f u12);let u16:=dne (fun f=>k53 a4 u13 f);let u17:=fun f=>k71 u15 f;let u18:=fun f=>k124 f u14;let u19:=fun f=>k129 f u16;k7 u18 u17 u19
  have k398:T 29 1→F 44 0→F 28 0→F 16 2→F 5 2→F 40 0→T 45 2→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k262 f a0;let u1:=fun f=>k321 f a4 a5;let u2:=dne (fun f=>k351 a0 a1 a5 f a6 a3);let u3:=dne (fun f=>k36 a2 u0 f);let u4:=fun f=>k124 f u2;let u5:=fun f=>k266 u3 f;let u6:=dne (fun f=>k7 u4 f a4);let u7:=dne (fun f=>k40 u1 f u5);k122 u6 u7
  have k399:T 8 2→F 47 0→F 50 2→F 2 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k149 a0 f;let u1:=fun f=>k152 a0 f;let u2:=fun f=>k309 f;let u3:=dne (fun f=>k49 f u2 u0);let u4:=dne (fun f=>k62 a1 f u1);let u5:=fun f=>k182 f u3;k394 u4 u5 a2 a3
  have k400:T 31 2→F 28 0→F 16 2→F 50 2→F 2 1→F 5 2→F 40 0→T 45 2→False:=fun a0 a1 a2 a3 a4 a5 a6 a7=>let u0:=fun f=>k42 f a0;let u1:=fun f=>k158 f a0;let u2:=fun f=>k269 f a0;let u3:=fun f=>k319 f u0 u2;let u4:=fun f=>k321 f a5 a6;let u5:=fun f=>k381 u3 f;let u6:=fun f=>k398 f u3 a1 a2 a5 a6 a7;let u7:=dne (fun f=>k38 f u6 u2);let u8:=fun f=>k273 u7 f;let u9:=dne (fun f=>k69 u8 f u5);let u10:=fun f=>k154 f u9;let u11:=fun f=>k163 f u9;let u12:=dne (fun f=>k14 f u11 u1);let u13:=fun f=>k159 u12 f;let u14:=fun f=>k399 f u13 a3 a4;let u15:=dne (fun f=>k12 f u10 u14);let u16:=dne (fun f=>k391 u15 f);let u17:=fun f=>k10 u16 f;let u18:=fun f=>k352 f a1 u17;let u19:=dne (fun f=>k40 u4 f u18);let u20:=fun f=>k122 f u19;let u21:=fun f=>k265 f u19;let u22:=dne (fun f=>k7 f u20 a5);let u23:=fun f=>k70 f u22;let u24:=fun f=>k124 u22 f;let u25:=fun f=>k322 f u23 u21 u2;let u26:=fun f=>k363 f u24 u20 a2;k57 u3 u25 u26
  have k401:F 16 2→T 20 2→F 2 1→F 5 2→F 40 0→T 45 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k230 a1 f;let u1:=fun f=>k321 f a3 a4;let u2:=fun f=>k389 f;let u3:=fun f=>k397 f a0 a1 a2 a4 a5;let u4:=fun f=>k400 f u3 a0 u0 a2 a3 a4 a5;let u5:=dne (fun f=>k396 u4 f a1 a2);let u6:=fun f=>k153 u5 f;let u7:=dne (fun f=>k391 u5 f);let u8:=fun f=>k10 u7 f;let u9:=dne (fun f=>k69 u6 f u2);let u10:=fun f=>k274 f u9;let u11:=fun f=>k352 f u3 u8;let u12:=dne (fun f=>k40 u1 f u11);let u13:=fun f=>k122 f u12;let u14:=fun f=>k265 f u12;let u15:=dne (fun f=>k7 f u13 a3);let u16:=dne (fun f=>k36 u3 u14 f);let u17:=fun f=>k70 f u15;let u18:=fun f=>k124 u15 f;let u19:=fun f=>k263 u16 f;let u20:=fun f=>k322 f u17 u14 u19;let u21:=fun f=>k363 f u18 u13 a0;let u22:=dne (fun f=>k38 f u10 u19);let u23:=dne (fun f=>k57 f u20 u21);k270 u22 u23
  have k402:T 15 1→F 35 0→F 5 2→F 40 0→T 45 2→F 34 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k92 f a0;let u1:=fun f=>k238 f a4;let u2:=fun f=>k321 f a2 a3;let u3:=dne (fun f=>k355 a0 a1 f);let u4:=fun f=>k389 f;let u5:=dne (fun f=>k401 f u3 u0 a2 a3 a4);let u6:=fun f=>k75 f u5;let u7:=fun f=>k230 u3 f;let u8:=dne (fun f=>k318 u5 f u1);let u9:=dne (fun f=>k361 u5 u2 a2 a5 f);let u10:=fun f=>k10 f u9;let u11:=fun f=>k124 f u8;let u12:=fun f=>k134 u9 f;let u13:=fun f=>k391 f u10;let u14:=dne (fun f=>k396 f u13 u3 u0);let u15:=dne (fun f=>k7 u11 f a2);let u16:=fun f=>k71 f u15;let u17:=fun f=>k158 f u14;let u18:=fun f=>k269 f u14;let u19:=dne (fun f=>k0 f u16 u6);let u20:=fun f=>k76 u19 f;let u21:=dne (fun f=>k36 u20 f u12);let u22:=fun f=>k262 u21 f;let u23:=dne (fun f=>k38 f u22 u18);let u24:=fun f=>k273 u23 f;let u25:=dne (fun f=>k69 u24 f u4);let u26:=fun f=>k154 f u25;let u27:=fun f=>k163 f u25;let u28:=dne (fun f=>k12 u13 u26 f);let u29:=dne (fun f=>k14 f u27 u17);let u30:=fun f=>k159 u29 f;k399 u28 u30 u7 u0
  have k403:T 15 2→T 18 0→T 23 1→False:=fun a0 a1 a2=>let u0:=fun f=>k175 f a1;let u1:=fun f=>k189 a0 f;let u2:=fun f=>k195 a0 f;let u3:=fun f=>k204 a1 f;k346 a2 u2 u3 u0 u1
  have k404:F 28 0→F 28 1→T 31 2→F 50 2→F 2 1→F 5 2→F 40 0→T 45 2→F 34 1→False:=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>let u0:=dne (fun f=>k36 a0 a1 f);let u1:=fun f=>k134 f u0;let u2:=fun f=>k321 f a5 a6;let u3:=fun f=>k361 f u2 a5 a8 u1;k400 a2 a0 u3 a3 a4 a5 a6 a7
  have k405:T 8 1→F 47 0→F 4 0→F 50 2→F 2 1→F 5 2→F 40 0→T 45 2→F 34 1→False:=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>let u0:=fun f=>k154 a0 f;let u1:=fun f=>k238 f a7;let u2:=fun f=>k299 f;let u3:=fun f=>k307 f;let u4:=fun f=>k389 f;let u5:=fun f=>k392 f a0 a3;let u6:=dne (fun f=>k6 a2 u5 f);let u7:=dne (fun f=>k69 f u0 u4);let u8:=fun f=>k113 u6 f;let u9:=fun f=>k115 u6 f;let u10:=fun f=>k162 f u7;let u11:=fun f=>k273 f u7;let u12:=dne (fun f=>k14 u10 f u8);let u13:=dne (fun f=>k44 f u3 u9);let u14:=fun f=>k280 f u13;let u15:=dne (fun f=>k395 u12 f a2);let u16:=fun f=>k269 f u15;let u17:=fun f=>k319 f u14 u16;let u18:=dne (fun f=>k38 u11 f u16);let u19:=fun f=>k262 f u18;let u20:=fun f=>k271 u18 f;let u21:=dne (fun f=>k404 f u19 u15 a3 a4 a5 a6 a7 a8);let u22:=dne (fun f=>k57 u17 u20 f);let u23:=fun f=>k76 f u21;let u24:=fun f=>k81 f u22;let u25:=fun f=>k169 f u22;let u26:=dne (fun f=>k0 u23 f u24);let u27:=dne (fun f=>k16 f u2 u25);let u28:=fun f=>k71 u26 f;let u29:=fun f=>k74 u26 f;let u30:=fun f=>k165 u27 f;let u31:=dne (fun f=>k7 f u28 a5);let u32:=dne (fun f=>k23 u30 u29 f);let u33:=fun f=>k124 u31 f;k318 u32 u33 u1
  have k406:T 8 0→F 30 0→F 5 2→F 34 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k153 a0 f;let u1:=fun f=>k389 f;let u2:=dne (fun f=>k391 a0 f);let u3:=fun f=>k10 u2 f;let u4:=dne (fun f=>k69 u0 f u1);let u5:=fun f=>k132 u2 f;let u6:=fun f=>k274 f u4;let u7:=fun f=>k352 f u5 u3;let u8:=fun f=>k361 f a1 a2 a3 u3;let u9:=dne (fun f=>k40 a1 f u7);let u10:=fun f=>k122 f u9;let u11:=fun f=>k265 f u9;let u12:=dne (fun f=>k7 f u10 a2);let u13:=dne (fun f=>k36 u5 u11 f);let u14:=fun f=>k70 f u12;let u15:=fun f=>k124 u12 f;let u16:=fun f=>k263 u13 f;let u17:=fun f=>k322 f u14 u11 u16;let u18:=fun f=>k363 f u15 u10 u8;let u19:=dne (fun f=>k38 f u6 u16);let u20:=dne (fun f=>k57 f u17 u18);k270 u19 u20
  have k407:T 8 2→F 50 1→F 41 2→F 2 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k149 a0 f;let u1:=fun f=>k309 f;let u2:=dne (fun f=>k49 f u1 u0);let u3:=fun f=>k182 f u2;let u4:=fun f=>k325 f u3 a2;let u5:=dne (fun f=>k3 a3 u4 f);let u6:=fun f=>k98 u5 f;let u7:=dne (fun f=>k399 a0 f u6 u4);let u8:=dne (fun f=>k67 f a1 u6);k292 u7 u8
  have k408:F 2 1→T 8 1→F 50 1→F 2 0→F 5 2→F 40 0→T 45 2→F 34 1→False:=fun a0 a1 a2 a3 a4 a5 a6 a7=>let u0:=dne (fun f=>k3 a3 a0 f);let u1:=fun f=>k98 u0 f;let u2:=dne (fun f=>k67 f a2 u1);let u3:=fun f=>k118 f u2;let u4:=fun f=>k292 f u2;k405 a1 u4 u3 u1 a0 a4 a5 a6 a7
  have k409:F 28 0→T 29 1→F 44 0→F 5 2→F 40 0→T 45 2→F 34 1→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k262 f a1;let u1:=fun f=>k321 f a3 a4;let u2:=dne (fun f=>k398 a1 a2 a0 f a3 a4 a5);let u3:=dne (fun f=>k36 a0 u0 f);let u4:=fun f=>k134 f u3;k361 u2 u1 a3 a6 u4
  have k410:F 50 1→F 41 2→F 2 0→F 5 2→F 40 0→T 45 2→F 34 1→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k238 f a5;let u1:=fun f=>k299 f;let u2:=fun f=>k321 f a3 a4;let u3:=fun f=>k389 f;let u4:=fun f=>k406 f u2 a3 a6;let u5:=fun f=>k407 f a0 a1 a2;let u6:=dne (fun f=>k12 u4 f u5);let u7:=fun f=>k151 u6 f;let u8:=fun f=>k154 u6 f;let u9:=dne (fun f=>k408 f u6 a0 a2 a3 a4 a5 a6);let u10:=dne (fun f=>k69 f u8 u3);let u11:=fun f=>k162 f u10;let u12:=fun f=>k273 f u10;let u13:=dne (fun f=>k325 u9 f a1);let u14:=fun f=>k184 u13 f;let u15:=dne (fun f=>k62 u14 u7 f);let u16:=fun f=>k161 f u15;let u17:=fun f=>k294 u15 f;let u18:=dne (fun f=>k14 u11 f u16);let u19:=dne (fun f=>k67 f a0 u17);let u20:=fun f=>k118 f u19;let u21:=dne (fun f=>k395 u18 f u20);let u22:=fun f=>k42 f u21;let u23:=fun f=>k269 f u21;let u24:=fun f=>k319 f u22 u23;let u25:=dne (fun f=>k38 u12 f u23);let u26:=fun f=>k271 u25 f;let u27:=dne (fun f=>k409 f u25 u24 a3 a4 a5 a6);let u28:=dne (fun f=>k57 u24 u26 f);let u29:=fun f=>k76 f u27;let u30:=fun f=>k81 f u28;let u31:=fun f=>k169 f u28;let u32:=dne (fun f=>k0 u29 f u30);let u33:=dne (fun f=>k16 f u1 u31);let u34:=fun f=>k71 u32 f;let u35:=fun f=>k74 u32 f;let u36:=fun f=>k165 u33 f;let u37:=dne (fun f=>k7 f u34 a3);let u38:=dne (fun f=>k23 u36 u35 f);let u39:=fun f=>k124 u37 f;k318 u38 u39 u0
  have k411:T 18 0→T 23 1→False:=fun a0 a1=>let u0:=fun f=>k170 f a0;let u1:=fun f=>k175 f a0;let u2:=fun f=>k204 a0 f;let u3:=fun f=>k207 a0 f;let u4:=fun f=>k244 a1 f;let u5:=fun f=>k247 a1 f;let u6:=fun f=>k250 a1 f;let u7:=fun f=>k253 a1 f;let u8:=fun f=>k297 f;let u9:=fun f=>k298 f;let u10:=fun f=>k303 f;let u11:=fun f=>k389 f;let u12:=fun f=>k403 f a0 a1;let u13:=dne (fun f=>k51 u2 u5 f);let u14:=dne (fun f=>k59 u3 u7 f);let u15:=fun f=>k145 f u14;let u16:=fun f=>k238 f u14;let u17:=fun f=>k256 f u13;let u18:=dne (fun f=>k11 u9 f u15);let u19:=dne (fun f=>k33 f u10 u17);let u20:=fun f=>k141 u18 f;let u21:=fun f=>k257 u19 f;let u22:=dne (fun f=>k17 u0 u20 f);let u23:=dne (fun f=>k53 u21 u6 f);let u24:=fun f=>k84 f u22;let u25:=fun f=>k101 f u22;let u26:=fun f=>k129 f u23;let u27:=fun f=>k321 f u26 u21;let u28:=fun f=>k350 f u25 u1;let u29:=fun f=>k402 f u28 u26 u21 u14 u4;let u30:=fun f=>k406 f u27 u26 u4;let u31:=dne (fun f=>k2 u8 f u24);let u32:=dne (fun f=>k21 f u29 u12);let u33:=fun f=>k86 u31 f;let u34:=fun f=>k91 f u32;let u35:=fun f=>k187 u32 f;let u36:=fun f=>k193 u32 f;let u37:=dne (fun f=>k64 u36 u33 f);let u38:=fun f=>k291 f u37;let u39:=dne (fun f=>k410 f u38 u34 u26 u21 u14 u4);let u40:=fun f=>k68 u39 f;let u41:=fun f=>k97 f u39;let u42:=fun f=>k229 f u39;let u43:=dne (fun f=>k27 u35 u42 f);let u44:=dne (fun f=>k396 f u30 u43 u41);let u45:=dne (fun f=>k401 f u43 u41 u26 u21 u14);let u46:=fun f=>k42 f u44;let u47:=fun f=>k75 f u45;let u48:=fun f=>k158 f u44;let u49:=fun f=>k269 f u44;let u50:=dne (fun f=>k318 u45 f u16);let u51:=fun f=>k319 f u46 u49;let u52:=fun f=>k124 f u50;let u53:=dne (fun f=>k7 u52 f u26);let u54:=fun f=>k71 f u53;let u55:=dne (fun f=>k0 f u54 u47);let u56:=fun f=>k76 u55 f;let u57:=fun f=>k409 u56 f u51 u26 u21 u14 u4;let u58:=dne (fun f=>k38 f u57 u49);let u59:=fun f=>k273 u58 f;let u60:=dne (fun f=>k69 u59 f u11);let u61:=fun f=>k154 f u60;let u62:=fun f=>k163 f u60;let u63:=dne (fun f=>k12 u30 u61 f);let u64:=dne (fun f=>k14 f u62 u48);let u65:=fun f=>k159 u64 f;k399 u63 u65 u40 u41
  have k412:F 50 2→F 2 1→T 51 1→F 15 1→F 40 0→T 23 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k154 f a2;let u1:=fun f=>k163 f a2;let u2:=fun f=>k244 a5 f;let u3:=fun f=>k250 a5 f;let u4:=fun f=>k314 f;let u5:=dne (fun f=>k327 a5 a4 f);let u6:=fun f=>k52 f u5;let u7:=dne (fun f=>k53 a4 u3 f);let u8:=fun f=>k129 f u7;let u9:=fun f=>k286 u5 f;let u10:=fun f=>k321 f u8 a4;let u11:=fun f=>k406 f u10 u8 u2;let u12:=dne (fun f=>k12 u11 u0 f);let u13:=dne (fun f=>k66 f u4 u9);let u14:=fun f=>k178 f u13;let u15:=dne (fun f=>k399 u12 f a0 a1);let u16:=fun f=>k159 f u15;let u17:=fun f=>k292 u15 f;let u18:=dne (fun f=>k14 u16 u1 f);let u19:=dne (fun f=>k67 u17 f a0);let u20:=fun f=>k158 u18 f;let u21:=fun f=>k229 f u19;let u22:=fun f=>k396 u20 u11 f a1;let u23:=dne (fun f=>k27 f u21 u22);let u24:=fun f=>k187 f u23;let u25:=dne (fun f=>k346 a5 f u6 u14 u22);let u26:=dne (fun f=>k21 u24 a3 f);k195 u26 u25
  have k413:F 2 1→T 51 1→F 15 1→F 40 0→T 23 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k314 f;let u1:=dne (fun f=>k327 a4 a3 f);let u2:=dne (fun f=>k412 f a0 a1 a2 a3 a4);let u3:=fun f=>k52 f u1;let u4:=fun f=>k98 f u2;let u5:=fun f=>k230 f u2;let u6:=fun f=>k286 u1 f;let u7:=dne (fun f=>k3 f a0 u4);let u8:=dne (fun f=>k66 f u0 u6);let u9:=fun f=>k91 u7 f;let u10:=fun f=>k178 f u8;let u11:=dne (fun f=>k346 a4 f u3 u10 u5);let u12:=dne (fun f=>k21 u9 a2 f);k195 u12 u11
  have k414:T 48 1→F 3 2→F 12 1→False:=fun a0 a1 a2=>let u0:=fun f=>k86 f a0;let u1:=fun f=>k109 f a0;let u2:=fun f=>k297 f;let u3:=dne (fun f=>k2 u2 u0 f);let u4:=dne (fun f=>k5 f u1 a1);let u5:=fun f=>k84 u3 f;let u6:=fun f=>k99 u4 f;k17 u6 a2 u5
  have k415:F 48 2→F 15 1→T 39 2→T 23 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k52 f a2;let u1:=fun f=>k206 f a2;let u2:=fun f=>k253 a3 f;let u3:=fun f=>k286 a2 f;let u4:=fun f=>k314 f;let u5:=fun f=>k344 f u1 u2 a0;let u6:=fun f=>k411 f a3;let u7:=dne (fun f=>k25 u6 f u1);let u8:=dne (fun f=>k66 f u4 u3);let u9:=fun f=>k171 f u7;let u10:=fun f=>k178 f u8;let u11:=dne (fun f=>k346 a3 a0 u0 u10 f);let u12:=dne (fun f=>k18 u10 u5 f);let u13:=fun f=>k104 f u12;let u14:=fun f=>k189 f u11;let u15:=fun f=>k414 f u13 u9;let u16:=dne (fun f=>k21 f a1 u14);let u17:=dne (fun f=>k64 f u15 a0);k193 u16 u17
  have k416:T 45 2→F 40 0→T 23 1→False:=fun a0 a1 a2=>let u0:=fun f=>k209 f a0;let u1:=fun f=>k238 f a0;let u2:=fun f=>k244 a2 f;let u3:=fun f=>k250 a2 f;let u4:=fun f=>k314 f;let u5:=dne (fun f=>k327 a2 a1 f);let u6:=fun f=>k389 f;let u7:=fun f=>k411 f a2;let u8:=dne (fun f=>k25 u7 f u0);let u9:=dne (fun f=>k53 a1 u3 f);let u10:=fun f=>k129 f u9;let u11:=fun f=>k176 f u8;let u12:=fun f=>k286 u5 f;let u13:=fun f=>k321 f u10 a1;let u14:=fun f=>k406 f u13 u10 u2;let u15:=dne (fun f=>k66 f u4 u12);let u16:=fun f=>k178 f u15;let u17:=dne (fun f=>k18 u16 u11 f);let u18:=fun f=>k104 f u17;let u19:=fun f=>k350 f u18 u16;let u20:=fun f=>k402 f u19 u10 a1 a0 u2;let u21:=dne (fun f=>k415 f u20 u5 a2);let u22:=fun f=>k195 f u21;let u23:=fun f=>k291 f u21;let u24:=dne (fun f=>k21 f u20 u22);let u25:=fun f=>k91 f u24;let u26:=fun f=>k187 u24 f;let u27:=dne (fun f=>k410 f u23 u25 u10 a1 a0 u2);let u28:=fun f=>k68 u27 f;let u29:=fun f=>k97 f u27;let u30:=fun f=>k229 f u27;let u31:=fun f=>k413 u29 f u20 a1 a2;let u32:=dne (fun f=>k27 u26 u30 f);let u33:=dne (fun f=>k69 f u31 u6);let u34:=fun f=>k273 f u33;let u35:=dne (fun f=>k396 f u14 u32 u29);let u36:=dne (fun f=>k401 f u32 u29 u10 a1 a0);let u37:=fun f=>k75 f u36;let u38:=fun f=>k269 f u35;let u39:=dne (fun f=>k318 u36 f u1);let u40:=dne (fun f=>k38 u34 f u38);let u41:=fun f=>k124 f u39;let u42:=fun f=>k262 f u40;let u43:=dne (fun f=>k404 f u42 u35 u28 u29 u10 a1 a0 u2);let u44:=dne (fun f=>k7 u41 f u10);let u45:=fun f=>k71 f u44;let u46:=fun f=>k76 f u43;k0 u46 u45 u37
  have k417:T 0 1→F 16 0→F 5 2→F 34 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k71 a0 f;let u1:=fun f=>k74 a0 f;let u2:=dne (fun f=>k7 f u0 a2);let u3:=dne (fun f=>k23 a1 u1 f);let u4:=fun f=>k124 u2 f;let u5:=fun f=>k198 u3 f;k45 u4 a3 u5
  have k418:F 2 1→T 20 2→F 15 1→F 40 0→T 23 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k244 a4 f;let u1:=fun f=>k250 a4 f;let u2:=fun f=>k299 f;let u3:=fun f=>k389 f;let u4:=fun f=>k413 a0 f a2 a3 a4;let u5:=dne (fun f=>k53 a3 u1 f);let u6:=dne (fun f=>k69 f u4 u3);let u7:=fun f=>k129 f u5;let u8:=fun f=>k153 f u6;let u9:=fun f=>k273 f u6;let u10:=fun f=>k321 f u7 a3;let u11:=dne (fun f=>k396 f u8 a1 a0);let u12:=fun f=>k42 f u11;let u13:=fun f=>k269 f u11;let u14:=fun f=>k319 f u12 u13;let u15:=dne (fun f=>k38 u9 f u13);let u16:=fun f=>k262 f u15;let u17:=fun f=>k271 u15 f;let u18:=dne (fun f=>k57 u14 u17 f);let u19:=fun f=>k81 f u18;let u20:=fun f=>k169 f u18;let u21:=dne (fun f=>k16 f u2 u20);let u22:=fun f=>k165 u21 f;let u23:=fun f=>k417 f u22 u7 u0;let u24:=dne (fun f=>k0 f u23 u19);let u25:=fun f=>k70 u24 f;let u26:=fun f=>k76 u24 f;let u27:=dne (fun f=>k7 u25 f u7);let u28:=dne (fun f=>k36 u26 u16 f);let u29:=fun f=>k122 u27 f;let u30:=fun f=>k266 u28 f;k40 u10 u29 u30
  have k419:T 20 2→T 15 0→F 41 2→F 40 0→T 23 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k22 a1 f;let u1:=fun f=>k91 f a1;let u2:=fun f=>k244 a4 f;let u3:=fun f=>k250 a4 f;let u4:=fun f=>k299 f;let u5:=fun f=>k389 f;let u6:=dne (fun f=>k418 f a0 u0 a3 a4);let u7:=dne (fun f=>k53 a3 u3 f);let u8:=fun f=>k97 u6 f;let u9:=fun f=>k129 f u7;let u10:=fun f=>k321 f u9 a3;let u11:=fun f=>k406 f u10 u9 u2;let u12:=fun f=>k407 f u8 a2 u1;let u13:=dne (fun f=>k12 u11 f u12);let u14:=fun f=>k154 u13 f;let u15:=dne (fun f=>k393 u13 f a0);let u16:=fun f=>k42 f u15;let u17:=dne (fun f=>k69 f u14 u5);let u18:=fun f=>k269 f u15;let u19:=fun f=>k273 f u17;let u20:=fun f=>k319 f u16 u18;let u21:=dne (fun f=>k38 u19 f u18);let u22:=fun f=>k262 f u21;let u23:=fun f=>k271 u21 f;let u24:=dne (fun f=>k57 u20 u23 f);let u25:=fun f=>k81 f u24;let u26:=fun f=>k169 f u24;let u27:=dne (fun f=>k16 f u4 u26);let u28:=fun f=>k165 u27 f;let u29:=fun f=>k417 f u28 u9 u2;let u30:=dne (fun f=>k0 f u29 u25);let u31:=fun f=>k70 u30 f;let u32:=fun f=>k76 u30 f;let u33:=dne (fun f=>k7 u31 f u9);let u34:=dne (fun f=>k36 u32 u22 f);let u35:=fun f=>k122 u33 f;let u36:=fun f=>k266 u34 f;k40 u10 u35 u36
  have k420:T 47 2→F 31 2→F 10 0→F 50 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k161 f a0;let u1:=fun f=>k294 a0 f;let u2:=dne (fun f=>k14 a2 f u0);let u3:=dne (fun f=>k67 f a3 u1);let u4:=fun f=>k118 f u3;k395 u2 a1 u4
  have k421:T 15 0→F 29 1→F 8 0→F 40 0→T 23 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k22 a0 f;let u1:=fun f=>k91 f a0;let u2:=fun f=>k187 a0 f;let u3:=dne (fun f=>k327 a4 a3 f);let u4:=fun f=>k389 f;let u5:=dne (fun f=>k415 f u0 u3 a4);let u6:=fun f=>k291 f u5;let u7:=fun f=>k419 f a0 u6 a3 a4;let u8:=dne (fun f=>k27 u2 f u7);let u9:=fun f=>k229 u8 f;let u10:=fun f=>k407 f u9 u6 u1;let u11:=dne (fun f=>k12 a2 f u10);let u12:=fun f=>k151 u11 f;let u13:=fun f=>k154 u11 f;let u14:=dne (fun f=>k69 f u13 u4);let u15:=fun f=>k162 f u14;let u16:=fun f=>k273 f u14;let u17:=dne (fun f=>k38 u16 a1 f);let u18:=fun f=>k269 u17 f;let u19:=fun f=>k420 f u18 u15 u9;let u20:=dne (fun f=>k62 f u12 u19);let u21:=fun f=>k184 f u20;let u22:=fun f=>k292 u20 f;let u23:=fun f=>k325 f u21 u6;let u24:=dne (fun f=>k3 u1 u23 f);let u25:=dne (fun f=>k67 u22 u9 f);k98 u24 u25
  have k422:F 20 2→F 15 0→F 35 0→F 13 0→F 39 0→T 23 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=dne (fun f=>k346 a5 f a4 a3 a0);let u1:=fun f=>k355 f a2 a0;let u2:=dne (fun f=>k21 a1 u1 f);k195 u2 u0
  have k423:F 40 0→F 28 0→F 30 1→F 5 2→T 23 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k244 a4 f;let u1:=fun f=>k314 f;let u2:=fun f=>k321 f a3 a0;let u3:=dne (fun f=>k327 a4 a0 f);let u4:=fun f=>k389 f;let u5:=fun f=>k406 f u2 a3 u0;let u6:=fun f=>k411 f a4;let u7:=dne (fun f=>k40 u2 a2 f);let u8:=fun f=>k52 f u3;let u9:=fun f=>k206 f u3;let u10:=fun f=>k266 f u7;let u11:=fun f=>k286 u3 f;let u12:=dne (fun f=>k25 u6 f u9);let u13:=dne (fun f=>k36 a1 f u10);let u14:=dne (fun f=>k66 f u1 u11);let u15:=fun f=>k176 f u12;let u16:=fun f=>k178 f u14;let u17:=fun f=>k262 u13 f;let u18:=fun f=>k421 f u17 u5 a0 a4;let u19:=dne (fun f=>k18 u16 u15 f);let u20:=fun f=>k104 f u19;let u21:=fun f=>k350 f u20 u16;let u22:=dne (fun f=>k422 f u18 u21 u16 u8 a4);let u23:=fun f=>k189 f u22;let u24:=fun f=>k230 u22 f;let u25:=dne (fun f=>k21 u18 f u23);let u26:=fun f=>k92 f u25;let u27:=dne (fun f=>k396 f u5 u22 u26);let u28:=fun f=>k158 f u27;let u29:=fun f=>k269 f u27;let u30:=dne (fun f=>k38 f u17 u29);let u31:=fun f=>k273 u30 f;let u32:=dne (fun f=>k69 u31 f u4);let u33:=fun f=>k154 f u32;let u34:=fun f=>k163 f u32;let u35:=dne (fun f=>k12 u5 u33 f);let u36:=dne (fun f=>k14 f u34 u28);let u37:=fun f=>k159 u36 f;k399 u35 u37 u24 u26
  have k424:T 20 2→F 15 0→F 13 2→F 18 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k189 f a0;let u1:=fun f=>k297 f;let u2:=dne (fun f=>k369 a0 f a1);let u3:=dne (fun f=>k21 a1 f u0);let u4:=fun f=>k47 f u2;let u5:=fun f=>k107 f u2;let u6:=fun f=>k194 u3 f;let u7:=fun f=>k317 f u4 u5;let u8:=dne (fun f=>k18 u7 f a2);let u9:=fun f=>k103 f u8;let u10:=fun f=>k176 u8 f;let u11:=dne (fun f=>k5 f u9 u5);let u12:=dne (fun f=>k25 a3 u10 f);let u13:=fun f=>k108 u11 f;let u14:=dne (fun f=>k356 u12 f u5 u7);let u15:=dne (fun f=>k64 u13 u6 f);let u16:=fun f=>k83 f u14;let u17:=fun f=>k87 f u15;k2 u1 u16 u17
  have k425:T 6 2→F 29 1→T 40 0→F 18 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k134 a0 f;let u1:=fun f=>k136 a0 f;let u2:=fun f=>k257 f a2;let u3:=fun f=>k287 a2 f;let u4:=fun f=>k299 f;let u5:=fun f=>k303 f;let u6:=fun f=>k312 f;let u7:=fun f=>k313 f;let u8:=dne (fun f=>k33 u2 u5 f);let u9:=dne (fun f=>k56 u3 u6 f);let u10:=dne (fun f=>k61 f u7 u1);let u11:=fun f=>k256 u8 f;let u12:=fun f=>k277 f u9;let u13:=fun f=>k278 f u10;let u14:=dne (fun f=>k331 a2 u13 f);let u15:=dne (fun f=>k40 u13 f u12);let u16:=fun f=>k72 f u14;let u17:=fun f=>k265 f u15;let u18:=dne (fun f=>k36 f u17 u0);let u19:=fun f=>k76 f u18;let u20:=fun f=>k261 u18 f;let u21:=dne (fun f=>k0 u19 f u16);let u22:=dne (fun f=>k38 u20 a1 f);let u23:=fun f=>k80 u21 f;let u24:=fun f=>k272 u22 f;let u25:=dne (fun f=>k330 u21 a3 f u11);let u26:=dne (fun f=>k57 f u23 u24);let u27:=fun f=>k166 f u25;let u28:=fun f=>k168 f u26;k16 u28 u4 u27
  have k426:T 0 1→F 44 2→F 39 2→F 18 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k80 a0 f;let u1:=fun f=>k299 f;let u2:=dne (fun f=>k330 a0 a3 f a2);let u3:=dne (fun f=>k57 f u0 a1);let u4:=fun f=>k166 f u2;let u5:=fun f=>k168 f u3;k16 u5 u1 u4
  have k427:T 6 0→F 8 0→False:=fun a0 a1=>let u0:=fun f=>k130 a0 f;let u1:=fun f=>k137 a0 f;let u2:=fun f=>k302 f;let u3:=fun f=>k389 f;let u4:=dne (fun f=>k32 u0 u2 f);let u5:=dne (fun f=>k69 u1 f u3);let u6:=fun f=>k147 f u4;let u7:=fun f=>k154 f u5;k12 a1 u7 u6
  have k428:F 29 1→F 6 0→T 40 0→F 18 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k257 f a2;let u1:=fun f=>k303 f;let u2:=fun f=>k388 a3 f;let u3:=fun f=>k425 f a0 a2 a3;let u4:=dne (fun f=>k9 a1 f u3);let u5:=dne (fun f=>k33 u0 u1 f);let u6:=fun f=>k133 u4 f;let u7:=fun f=>k138 u4 f;let u8:=fun f=>k256 u5 f;let u9:=dne (fun f=>k69 f u7 u2);let u10:=fun f=>k273 f u9;let u11:=dne (fun f=>k38 u10 a0 f);let u12:=fun f=>k263 f u11;let u13:=fun f=>k272 u11 f;let u14:=fun f=>k426 f u13 u8 a3;let u15:=dne (fun f=>k36 f u6 u12);let u16:=fun f=>k76 f u15;let u17:=fun f=>k264 u15 f;let u18:=dne (fun f=>k331 a2 u17 f);let u19:=dne (fun f=>k0 u16 u14 f);k72 u19 u18
  have k429:T 0 2→T 40 0→F 28 1→False:=fun a0 a1 a2=>let u0:=fun f=>k72 a0 f;let u1:=fun f=>k78 a0 f;let u2:=dne (fun f=>k331 a1 f u0);let u3:=dne (fun f=>k36 f a2 u1);k264 u3 u2
  have k430:F 15 0→F 20 0→F 50 2→F 47 1→F 13 2→F 18 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k424 f a0 a4 a5;let u1:=dne (fun f=>k27 a1 f u0);let u2:=fun f=>k188 f u1;let u3:=fun f=>k229 u1 f;let u4:=dne (fun f=>k21 a0 u2 f);let u5:=dne (fun f=>k67 f u3 a2);let u6:=fun f=>k93 f u4;let u7:=fun f=>k96 f u5;let u8:=fun f=>k195 u4 f;let u9:=fun f=>k338 f u8;let u10:=fun f=>k340 f u9 u6;let u11:=fun f=>k366 f a3 u10 a2;k3 u7 u11 u6
  have k431:F 48 2→F 48 0→F 2 0→F 50 2→F 47 1→False:=fun a0 a1 a2 a3 a4=>let u0:=dne (fun f=>k64 a1 f a0);let u1:=fun f=>k290 f u0;let u2:=fun f=>k338 f a0;let u3:=dne (fun f=>k54 u2 u1 f);let u4:=fun f=>k95 f u3;let u5:=fun f=>k340 f u2 u4;let u6:=fun f=>k366 f a4 u5 a3;k3 a2 u6 u4
  have k432:F 31 0→F 13 2→F 31 1→F 18 0→F 10 0→False:=fun a0 a1 a2 a3 a4=>let u0:=dne (fun f=>k41 a0 a2 f);let u1:=fun f=>k158 f u0;let u2:=fun f=>k297 f;let u3:=fun f=>k311 f;let u4:=dne (fun f=>k14 a4 f u1);let u5:=fun f=>k160 u4 f;let u6:=dne (fun f=>k337 u4 a0 f);let u7:=fun f=>k117 u6 f;let u8:=fun f=>k120 u6 f;let u9:=dne (fun f=>k55 f u3 u7);let u10:=fun f=>k226 f u9;let u11:=dne (fun f=>k430 f u10 u8 u5 a1 a3);let u12:=fun f=>k91 f u11;let u13:=fun f=>k190 u11 f;let u14:=fun f=>k193 u11 f;let u15:=dne (fun f=>k431 f u14 u12 u8 u5);let u16:=fun f=>k87 f u15;let u17:=fun f=>k110 f u15;let u18:=fun f=>k317 f u13 u17;let u19:=dne (fun f=>k2 u2 f u16);let u20:=dne (fun f=>k18 u18 f a1);let u21:=fun f=>k83 u19 f;let u22:=fun f=>k176 u20 f;let u23:=fun f=>k356 f u21 u17 u18;k25 a3 u22 u23
  have k433:F 39 2→T 23 1→F 10 0→F 28 1→F 6 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k247 a1 f;let u1:=fun f=>k314 f;let u2:=dne (fun f=>k327 a1 f a0);let u3:=fun f=>k411 f a1;let u4:=dne (fun f=>k428 f a4 u2 u3);let u5:=fun f=>k429 f u2 a3;let u6:=fun f=>k39 u4 f;let u7:=dne (fun f=>k51 f u0 a0);let u8:=fun f=>k268 u4 f;let u9:=fun f=>k285 u7 f;let u10:=dne (fun f=>k66 u9 u1 f);let u11:=fun f=>k179 f u10;let u12:=dne (fun f=>k432 f u11 u8 u3 a2);let u13:=dne (fun f=>k339 u12 f u6);let u14:=fun f=>k58 u13 f;let u15:=fun f=>k79 f u13;let u16:=fun f=>k426 f u14 a0 u3;k0 u15 u16 u5
  have k434:T 15 0→F 31 2→T 39 2→T 23 1→F 10 0→F 8 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k22 a0 f;let u1:=fun f=>k91 f a0;let u2:=fun f=>k187 a0 f;let u3:=fun f=>k256 f a2;let u4:=fun f=>k303 f;let u5:=dne (fun f=>k415 f u0 a2 a3);let u6:=dne (fun f=>k33 f u4 u3);let u7:=fun f=>k257 u6 f;let u8:=fun f=>k291 f u5;let u9:=fun f=>k419 f a0 u8 u7 a3;let u10:=dne (fun f=>k27 u2 f u9);let u11:=fun f=>k229 u10 f;let u12:=fun f=>k407 f u11 u8 u1;let u13:=fun f=>k420 f a1 a4 u11;let u14:=dne (fun f=>k12 a5 f u12);let u15:=fun f=>k151 u14 f;let u16:=dne (fun f=>k62 f u15 u13);let u17:=fun f=>k184 f u16;let u18:=fun f=>k292 u16 f;let u19:=fun f=>k325 f u17 u8;let u20:=dne (fun f=>k3 u1 u19 f);let u21:=dne (fun f=>k67 u18 u11 f);k98 u20 u21
  have k435:F 31 2→T 39 2→T 23 1→F 10 0→F 8 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k52 f a1;let u1:=fun f=>k206 f a1;let u2:=fun f=>k286 a1 f;let u3:=fun f=>k314 f;let u4:=fun f=>k411 f a2;let u5:=fun f=>k434 f a0 a1 a2 a3 a4;let u6:=dne (fun f=>k25 u4 f u1);let u7:=dne (fun f=>k66 f u3 u2);let u8:=fun f=>k176 f u6;let u9:=fun f=>k178 f u7;let u10:=dne (fun f=>k18 u9 u8 f);let u11:=fun f=>k104 f u10;let u12:=fun f=>k350 f u11 u9;let u13:=dne (fun f=>k422 f u5 u12 u9 u0 a2);let u14:=fun f=>k189 f u13;let u15:=dne (fun f=>k396 a0 a4 u13 f);let u16:=dne (fun f=>k21 u5 f u14);k92 u15 u16
  have k436:T 0 0→F 40 0→T 23 1→False:=fun a0 a1 a2=>let u0:=fun f=>k70 a0 f;let u1:=fun f=>k76 a0 f;let u2:=fun f=>k250 a2 f;let u3:=dne (fun f=>k53 a1 u2 f);let u4:=fun f=>k129 f u3;let u5:=dne (fun f=>k423 a1 u1 f u4 a2);let u6:=dne (fun f=>k7 u0 f u4);k122 u6 u5
  have k437:T 23 1→F 10 0→F 28 1→F 6 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k244 a0 f;let u1:=fun f=>k250 a0 f;let u2:=fun f=>k299 f;let u3:=fun f=>k303 f;let u4:=fun f=>k391 f a3;let u5:=dne (fun f=>k433 f a0 a1 a2 a3);let u6:=dne (fun f=>k435 f u5 a0 a1 u4);let u7:=fun f=>k42 f u6;let u8:=fun f=>k256 f u5;let u9:=fun f=>k269 f u6;let u10:=fun f=>k319 f u7 u9;let u11:=dne (fun f=>k33 f u3 u8);let u12:=fun f=>k257 u11 f;let u13:=fun f=>k436 f u12 a0;let u14:=dne (fun f=>k53 u12 u1 f);let u15:=fun f=>k129 f u14;let u16:=fun f=>k322 f u13 a2 u9;let u17:=dne (fun f=>k57 u10 u16 f);let u18:=fun f=>k81 f u17;let u19:=fun f=>k169 f u17;let u20:=dne (fun f=>k0 u13 f u18);let u21:=dne (fun f=>k16 f u2 u19);let u22:=fun f=>k165 u21 f;k417 u20 u22 u15 u0
  have k438:T 2 1→F 41 0→F 50 2→F 47 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k4 a0 f;let u1:=fun f=>k340 f a1 u0;k366 a0 a3 u1 a2
  have k439:T 20 2→F 15 0→T 12 1→False:=fun a0 a1 a2=>let u0:=fun f=>k83 f a2;let u1:=fun f=>k100 f a2;let u2:=fun f=>k189 f a0;let u3:=fun f=>k297 f;let u4:=dne (fun f=>k369 a0 f a1);let u5:=dne (fun f=>k2 u3 u0 f);let u6:=dne (fun f=>k21 a1 f u2);let u7:=fun f=>k87 u5 f;let u8:=fun f=>k107 f u4;let u9:=fun f=>k194 u6 f;let u10:=dne (fun f=>k5 f u1 u8);let u11:=dne (fun f=>k64 f u9 u7);k108 u10 u11
  have k440:F 15 0→F 2 1→T 12 1→F 20 0→F 50 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k439 f a0 a2;let u1:=dne (fun f=>k27 a3 f u0);let u2:=fun f=>k188 f u1;let u3:=fun f=>k229 u1 f;let u4:=dne (fun f=>k21 a0 u2 f);let u5:=dne (fun f=>k67 f u3 a4);let u6:=fun f=>k93 f u4;let u7:=fun f=>k96 f u5;k3 u7 a1 u6
  have k441:F 2 1→T 15 0→T 45 2→F 16 2→F 47 2→F 5 2→F 40 0→F 8 0→False:=fun a0 a1 a2 a3 a4 a5 a6 a7=>let u0:=fun f=>k91 f a1;let u1:=fun f=>k187 a1 f;let u2:=fun f=>k401 a3 f a0 a5 a6 a2;let u3:=dne (fun f=>k3 u0 a0 f);let u4:=dne (fun f=>k27 u1 f u2);let u5:=fun f=>k95 u3 f;let u6:=fun f=>k98 u3 f;let u7:=fun f=>k229 u4 f;let u8:=fun f=>k407 f u7 u5 u0;let u9:=dne (fun f=>k12 a7 f u8);let u10:=dne (fun f=>k67 f u7 u6);let u11:=fun f=>k151 u9 f;let u12:=fun f=>k292 f u10;k62 u12 u11 a4
  have k442:F 48 2→F 48 0→F 12 1→F 45 1→F 13 0→F 18 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=dne (fun f=>k64 a1 f a0);let u1:=fun f=>k344 f a5 a3 a0;let u2:=dne (fun f=>k414 u0 f a2);let u3:=dne (fun f=>k18 a4 u1 f);k104 u2 u3
  have k443:T 15 0→T 45 2→F 45 1→F 16 2→F 47 2→F 13 0→F 18 2→F 5 2→F 40 0→F 8 0→False:=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>let u0:=fun f=>k91 f a0;let u1:=fun f=>k145 f a1;let u2:=fun f=>k193 a0 f;let u3:=fun f=>k298 f;let u4:=dne (fun f=>k441 f a0 a1 a3 a4 a7 a8 a9);let u5:=dne (fun f=>k11 u3 f u1);let u6:=fun f=>k97 u4 f;let u7:=fun f=>k141 u5 f;let u8:=dne (fun f=>k442 f u2 u7 a2 a5 a6);let u9:=fun f=>k291 f u8;let u10:=dne (fun f=>k325 u4 f u9);let u11:=fun f=>k407 f u6 u9 u0;let u12:=dne (fun f=>k12 a9 f u11);let u13:=fun f=>k151 u12 f;let u14:=fun f=>k184 u10 f;k62 u14 u13 a4
  have k444:T 48 2→F 15 0→T 45 2→F 16 2→F 13 0→F 5 2→F 40 0→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k110 f a0;let u1:=fun f=>k195 f a0;let u2:=fun f=>k350 f u0 a4;let u3:=dne (fun f=>k21 a1 f u1);let u4:=fun f=>k92 f u3;let u5:=dne (fun f=>k355 u3 u2 f);k401 a3 u5 u4 a5 a6 a2
  have k445:F 20 2→F 13 0→F 48 2→F 18 2→F 45 1→F 15 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k298 f;let u1:=fun f=>k314 f;let u2:=fun f=>k344 f a3 a4 a2;let u3:=dne (fun f=>k18 a1 u2 f);let u4:=fun f=>k179 u3 f;let u5:=fun f=>k345 f u3 a0;let u6:=dne (fun f=>k442 a2 u5 f a4 a1 a3);let u7:=dne (fun f=>k66 f u1 u4);let u8:=fun f=>k141 f u6;let u9:=fun f=>k285 f u7;let u10:=fun f=>k346 f a2 u9 a1 a0;let u11:=fun f=>k358 f u10 a3 u9;let u12:=dne (fun f=>k11 u0 u8 f);let u13:=dne (fun f=>k59 u11 a4 f);k145 u12 u13
  have k446:T 23 0→T 45 2→F 2 1→T 20 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k227 a3 f;let u1:=fun f=>k230 a3 f;let u2:=fun f=>k238 f a1;let u3:=fun f=>k243 a0 f;let u4:=fun f=>k249 a0 f;let u5:=fun f=>k311 f;let u6:=fun f=>k318 f u3 u2;let u7:=fun f=>k397 f u6 a3 a2 u4 a1;let u8:=dne (fun f=>k401 u6 a3 a2 f u4 a1);let u9:=fun f=>k8 f u8;let u10:=dne (fun f=>k55 f u5 u0);let u11:=fun f=>k72 f u8;let u12:=fun f=>k116 f u10;let u13:=fun f=>k315 f u3 u9 u11;let u14:=fun f=>k363 f u3 u9 u6;let u15:=dne (fun f=>k23 f u13 u6);let u16:=fun f=>k73 f u15;let u17:=dne (fun f=>k0 u16 f u11);let u18:=fun f=>k77 u17 f;let u19:=fun f=>k80 u17 f;let u20:=dne (fun f=>k36 u7 u18 f);let u21:=dne (fun f=>k57 f u19 u14);let u22:=fun f=>k263 u20 f;let u23:=fun f=>k270 f u21;k390 u22 u21 u23 u12 u1 a2
  have k447:T 45 2→F 2 1→T 20 2→F 39 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k254 f a0;let u1:=fun f=>k303 f;let u2:=fun f=>k446 f a0 a1 a2;let u3:=dne (fun f=>k30 u2 f u0);let u4:=fun f=>k247 u3 f;let u5:=dne (fun f=>k416 a0 f u3);let u6:=dne (fun f=>k51 a3 u4 f);let u7:=fun f=>k256 f u6;let u8:=fun f=>k257 f u5;k33 u8 u1 u7
  have k448:T 28 1→F 40 0→T 23 1→False:=fun a0 a1 a2=>let u0:=fun f=>k37 f a0;let u1:=fun f=>k77 f a0;let u2:=fun f=>k265 a0 f;let u3:=dne (fun f=>k423 a1 u0 u2 f a2);let u4:=fun f=>k436 f a1 a2;let u5:=dne (fun f=>k0 u4 u1 f);k72 u5 u3
  have k449:F 13 0→F 48 2→F 18 2→F 45 1→F 15 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k303 f;let u1:=fun f=>k314 f;let u2:=fun f=>k344 f a2 a3 a1;let u3:=fun f=>k389 f;let u4:=dne (fun f=>k445 f a0 a1 a2 a3 a4);let u5:=dne (fun f=>k18 a0 u2 f);let u6:=fun f=>k179 u5 f;let u7:=fun f=>k189 f u4;let u8:=fun f=>k230 u4 f;let u9:=dne (fun f=>k21 a4 f u7);let u10:=dne (fun f=>k66 f u1 u6);let u11:=fun f=>k92 f u9;let u12:=fun f=>k285 f u10;let u13:=fun f=>k447 f u11 u4 u12;let u14:=dne (fun f=>k59 f a3 u13);let u15:=fun f=>k207 f u14;let u16:=dne (fun f=>k358 u14 f a2 u12);let u17:=dne (fun f=>k25 u15 f a2);let u18:=fun f=>k205 u17 f;let u19:=fun f=>k244 u16 f;let u20:=fun f=>k250 u16 f;let u21:=dne (fun f=>k51 u12 u18 f);let u22:=fun f=>k256 f u21;let u23:=dne (fun f=>k33 f u0 u22);let u24:=fun f=>k257 u23 f;let u25:=fun f=>k448 f u24 u16;let u26:=dne (fun f=>k53 u24 u20 f);let u27:=fun f=>k129 f u26;let u28:=fun f=>k321 f u27 u24;let u29:=fun f=>k406 f u28 u27 u19;let u30:=fun f=>k427 f u29;let u31:=dne (fun f=>k437 u16 f u25 u30);let u32:=fun f=>k159 u31 f;let u33:=fun f=>k162 u31 f;let u34:=fun f=>k399 f u32 u8 u11;let u35:=dne (fun f=>k12 u29 f u34);let u36:=dne (fun f=>k69 u33 f u3);k154 u35 u36
  have k450:F 40 0→F 18 2→F 5 2→T 23 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k244 a3 f;let u1:=fun f=>k314 f;let u2:=fun f=>k321 f a2 a0;let u3:=dne (fun f=>k327 a3 a0 f);let u4:=fun f=>k389 f;let u5:=fun f=>k406 f u2 a2 u0;let u6:=fun f=>k411 f a3;let u7:=fun f=>k427 f u5;let u8:=fun f=>k448 f a0 a3;let u9:=dne (fun f=>k25 u6 f a1);let u10:=fun f=>k52 f u3;let u11:=fun f=>k176 f u9;let u12:=fun f=>k286 u3 f;let u13:=dne (fun f=>k437 a3 f u8 u7);let u14:=dne (fun f=>k66 f u1 u12);let u15:=fun f=>k159 u13 f;let u16:=fun f=>k162 u13 f;let u17:=fun f=>k178 f u14;let u18:=dne (fun f=>k18 u17 u11 f);let u19:=dne (fun f=>k69 u16 f u4);let u20:=fun f=>k104 f u18;let u21:=fun f=>k154 f u19;let u22:=fun f=>k274 f u19;let u23:=fun f=>k350 f u20 u17;let u24:=fun f=>k421 f u22 u5 a0 a3;let u25:=dne (fun f=>k422 f u24 u23 u17 u10 a3);let u26:=dne (fun f=>k12 u5 u21 f);let u27:=fun f=>k189 f u25;let u28:=fun f=>k230 u25 f;let u29:=dne (fun f=>k399 u26 u15 u28 f);let u30:=dne (fun f=>k21 u24 f u27);k92 u29 u30
  have k451:T 8 0→F 14 0→F 47 2→False:=fun a0 a1 a2=>let u0:=fun f=>k13 a0 f;let u1:=fun f=>k150 a0 f;let u2:=fun f=>k336 f a1 u0;k62 u1 u2 a2
  have k452:F 6 0→F 28 1→T 40 0→T 23 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k389 f;let u1:=fun f=>k411 f a3;let u2:=dne (fun f=>k428 f a0 a2 u1);let u3:=dne (fun f=>k437 a3 f a1 a0);let u4:=fun f=>k162 u3 f;let u5:=fun f=>k274 u2 f;k69 u4 u5 u0
  have k453:T 50 2→T 13 0→T 8 0→False:=fun a0 a1 a2=>let u0:=fun f=>k98 f a0;let u1:=fun f=>k294 f a0;let u2:=dne (fun f=>k451 a2 f u1);let u3:=fun f=>k88 f u2;let u4:=dne (fun f=>k340 u2 f u0);let u5:=dne (fun f=>k3 u3 f u0);let u6:=fun f=>k92 u5 f;let u7:=dne (fun f=>k338 u4 f);let u8:=fun f=>k110 f u7;let u9:=fun f=>k195 f u7;let u10:=dne (fun f=>k317 a1 f u8);let u11:=dne (fun f=>k21 f u6 u9);k190 u11 u10
  have k454:T 15 0→F 41 2→T 13 0→False:=fun a0 a1 a2=>let u0:=fun f=>k190 a0 f;let u1:=fun f=>k193 a0 f;let u2:=dne (fun f=>k317 a2 u0 f);let u3:=fun f=>k110 u2 f;let u4:=fun f=>k338 f u3;let u5:=dne (fun f=>k54 u4 f a1);let u6:=dne (fun f=>k64 u1 f u3);k290 u5 u6
  have k455:F 47 2→T 13 0→F 13 2→T 8 0→F 18 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k150 a3 f;let u1:=fun f=>k173 a1 f;let u2:=fun f=>k300 f;let u3:=fun f=>k304 f;let u4:=dne (fun f=>k451 a3 f a0);let u5:=fun f=>k453 f a1 a3;let u6:=dne (fun f=>k24 u1 u2 f);let u7:=dne (fun f=>k62 u0 f a0);let u8:=fun f=>k180 u4 f;let u9:=fun f=>k203 u6 f;let u10:=fun f=>k293 u7 f;let u11:=dne (fun f=>k34 u8 u3 f);let u12:=dne (fun f=>k67 f u10 u5);let u13:=fun f=>k228 f u12;let u14:=fun f=>k260 u11 f;let u15:=fun f=>k454 f u14 a1;let u16:=fun f=>k369 f u9 u15;let u17:=dne (fun f=>k27 u13 f u16);let u18:=fun f=>k188 f u17;let u19:=dne (fun f=>k21 u15 u18 f);let u20:=fun f=>k93 f u19;let u21:=fun f=>k195 u19 f;let u22:=fun f=>k338 f u21;k340 u4 u22 u20
  have k456:T 8 0→T 13 0→F 15 0→False:=fun a0 a1 a2=>let u0:=fun f=>k19 a1 f;let u1:=fun f=>k153 a0 f;let u2:=fun f=>k175 a1 f;let u3:=fun f=>k311 f;let u4:=fun f=>k388 u2 f;let u5:=fun f=>k453 f a1 a0;let u6:=dne (fun f=>k455 f a1 u0 a0 u2);let u7:=fun f=>k63 f u6;let u8:=dne (fun f=>k69 u1 f u4);let u9:=fun f=>k161 f u6;let u10:=fun f=>k163 f u8;let u11:=dne (fun f=>k430 a2 f u5 u7 u0 u2);let u12:=dne (fun f=>k14 f u10 u9);let u13:=fun f=>k156 u12 f;let u14:=fun f=>k226 u11 f;let u15:=fun f=>k228 u11 f;let u16:=dne (fun f=>k55 u14 u3 f);let u17:=dne (fun f=>k67 u15 f u5);let u18:=fun f=>k117 f u16;let u19:=fun f=>k119 f u17;k367 u18 u19 u13 u9
  have k457:T 28 1→F 23 1→F 0 1→F 6 0→F 39 2→F 18 0→F 13 2→F 48 2→False:=fun a0 a1 a2 a3 a4 a5 a6 a7=>let u0:=fun f=>k133 f a0;let u1:=fun f=>k262 a0 f;let u2:=fun f=>k265 a0 f;let u3:=fun f=>k313 f;let u4:=fun f=>k428 u1 a3 f a5;let u5:=dne (fun f=>k9 a3 u0 f);let u6:=fun f=>k136 u5 f;let u7:=fun f=>k335 f u4 a1 a7 a4 a6;let u8:=dne (fun f=>k0 f a2 u7);let u9:=dne (fun f=>k61 f u3 u6);let u10:=fun f=>k70 u8 f;let u11:=fun f=>k278 f u9;let u12:=dne (fun f=>k40 u11 u2 f);let u13:=fun f=>k123 f u12;let u14:=dne (fun f=>k7 u10 f u13);let u15:=fun f=>k125 u14 f;let u16:=fun f=>k128 u14 f;let u17:=dne (fun f=>k53 u4 u16 f);let u18:=fun f=>k251 f u17;let u19:=dne (fun f=>k30 f a1 u18);let u20:=fun f=>k243 u19 f;let u21:=dne (fun f=>k329 u19 f a5 a4);let u22:=dne (fun f=>k45 u20 u15 f);let u23:=fun f=>k233 f u22;k326 u21 u23
  have k458:T 29 0→F 28 1→F 6 0→False:=fun a0 a1 a2=>let u0:=fun f=>k261 f a0;let u1:=fun f=>k270 a0 f;let u2:=fun f=>k273 a0 f;let u3:=fun f=>k381 u1 f;let u4:=dne (fun f=>k36 u0 a1 f);let u5:=dne (fun f=>k69 u2 f u3);let u6:=fun f=>k134 f u4;let u7:=fun f=>k138 f u5;k9 a2 u7 u6
  have k459:T 29 2→F 40 0→F 28 1→F 23 1→T 13 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k175 a4 f;let u1:=fun f=>k178 a4 f;let u2:=fun f=>k263 f a0;let u3:=fun f=>k272 a0 f;let u4:=fun f=>k314 f;let u5:=dne (fun f=>k36 f a2 u2);let u6:=dne (fun f=>k66 u1 u4 f);let u7:=fun f=>k76 f u5;let u8:=fun f=>k286 f u6;let u9:=fun f=>k426 f u3 u8 u0;let u10:=dne (fun f=>k0 u7 u9 f);let u11:=fun f=>k72 u10 f;let u12:=fun f=>k75 u10 f;let u13:=fun f=>k332 f a1 u11 u12;let u14:=fun f=>k347 f a3 u12 a2 u7;let u15:=dne (fun f=>k30 f a3 u13);let u16:=fun f=>k326 f u14;k329 u15 u16 u0 u8
  have k460:F 40 0→F 29 0→F 28 1→F 23 1→F 10 0→T 13 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k19 a5 f;let u1:=fun f=>k175 a5 f;let u2:=fun f=>k178 a5 f;let u3:=fun f=>k314 f;let u4:=fun f=>k459 f a0 a2 a3 a5;let u5:=dne (fun f=>k38 a1 f u4);let u6:=dne (fun f=>k66 u2 u3 f);let u7:=fun f=>k268 u5 f;let u8:=fun f=>k286 f u6;let u9:=dne (fun f=>k432 f u0 u7 u1 a4);let u10:=dne (fun f=>k339 u9 f u4);let u11:=fun f=>k58 u10 f;let u12:=fun f=>k79 f u10;let u13:=fun f=>k426 f u11 u8 u1;let u14:=dne (fun f=>k0 u12 u13 f);let u15:=fun f=>k72 u14 f;let u16:=fun f=>k75 u14 f;let u17:=fun f=>k332 f a0 u15 u16;let u18:=fun f=>k347 f a3 u16 a2 u12;let u19:=dne (fun f=>k30 f a3 u17);let u20:=fun f=>k326 f u18;k329 u19 u20 u1 u8
  have k461:F 28 1→F 10 0→F 6 0→T 13 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k19 a3 f;let u1:=fun f=>k175 a3 f;let u2:=fun f=>k178 a3 f;let u3:=fun f=>k314 f;let u4:=fun f=>k437 f a1 a0 a2;let u5:=fun f=>k458 f a0 a2;let u6:=dne (fun f=>k460 f u5 a0 u4 a1 a3);let u7:=dne (fun f=>k66 u2 u3 f);let u8:=fun f=>k286 f u7;let u9:=dne (fun f=>k428 f a2 u6 u1);let u10:=fun f=>k429 f u6 a0;let u11:=fun f=>k39 u9 f;let u12:=fun f=>k268 u9 f;let u13:=dne (fun f=>k432 f u0 u12 u1 a1);let u14:=dne (fun f=>k339 u13 f u11);let u15:=fun f=>k58 u14 f;let u16:=fun f=>k79 f u14;let u17:=fun f=>k426 f u15 u8 u1;k0 u16 u17 u10
  have k462:T 21 2→F 34 0→F 16 2→False:=fun a0 a1 a2=>let u0:=fun f=>k233 a0 f;let u1:=fun f=>k235 a0 f;let u2:=fun f=>k308 f;let u3:=dne (fun f=>k45 a1 f u0);let u4:=dne (fun f=>k48 f u2 u1);let u5:=fun f=>k197 f u3;let u6:=fun f=>k199 f u4;k23 u6 u5 a2
  have k463:F 16 2→F 39 2→F 47 2→F 23 1→F 40 0→F 5 2→F 8 0→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k332 f a4 a5 a0;let u1:=dne (fun f=>k30 f a3 u0);let u2:=fun f=>k243 u1 f;let u3:=fun f=>k252 u1 f;let u4:=fun f=>k462 f u2 a0;let u5:=fun f=>k326 f u4;let u6:=dne (fun f=>k329 u1 u5 f a1);let u7:=fun f=>k26 u6 f;let u8:=dne (fun f=>k59 u3 u5 f);let u9:=fun f=>k175 f u6;let u10:=fun f=>k443 f u8 u5 a0 a2 u9 u7 a5 a4 a6;let u11:=fun f=>k444 f u10 u8 a0 u9 a5 a4;k449 u9 u11 u7 u5 u10
  have k464:T 16 2→F 23 1→F 40 0→F 5 2→F 0 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k75 f a0;let u1:=fun f=>k198 a0 f;let u2:=dne (fun f=>k0 f a4 u0);let u3:=fun f=>k70 u2 f;let u4:=dne (fun f=>k7 u3 f a3);let u5:=fun f=>k125 u4 f;let u6:=fun f=>k128 u4 f;let u7:=dne (fun f=>k45 f u5 u1);let u8:=dne (fun f=>k53 a2 u6 f);let u9:=fun f=>k243 f u7;let u10:=fun f=>k251 f u8;k30 u9 a1 u10
  have k465:F 47 2→F 16 2→F 23 1→F 40 0→F 5 2→F 8 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k314 f;let u1:=fun f=>k332 f a3 a4 a1;let u2:=dne (fun f=>k463 a1 f a0 a2 a3 a4 a5);let u3:=dne (fun f=>k30 f a2 u1);let u4:=fun f=>k206 f u2;let u5:=fun f=>k243 u3 f;let u6:=fun f=>k252 u3 f;let u7:=fun f=>k286 u2 f;let u8:=fun f=>k462 f u5 a1;let u9:=dne (fun f=>k66 f u0 u7);let u10:=fun f=>k178 f u9;let u11:=fun f=>k326 f u8;let u12:=dne (fun f=>k59 u6 u11 f);let u13:=fun f=>k443 f u12 u11 a1 a0 u10 u4 a4 a3 a5;let u14:=fun f=>k444 f u13 u12 a1 u10 a4 a3;k449 u10 u14 u4 u11 u13
  have k466:F 8 0→T 39 2→F 40 0→F 23 1→F 16 2→T 28 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k52 f a1;let u1:=fun f=>k133 f a5;let u2:=fun f=>k206 f a1;let u3:=fun f=>k248 f a1;let u4:=fun f=>k262 a5 f;let u5:=fun f=>k265 a5 f;let u6:=fun f=>k286 a1 f;let u7:=fun f=>k313 f;let u8:=fun f=>k314 f;let u9:=fun f=>k358 f a3 u2 u0;let u10:=fun f=>k385 a3 f;let u11:=fun f=>k427 f a0;let u12:=dne (fun f=>k9 u11 u1 f);let u13:=dne (fun f=>k30 f a3 u3);let u14:=dne (fun f=>k66 f u8 u6);let u15:=fun f=>k136 u12 f;let u16:=fun f=>k178 f u14;let u17:=fun f=>k243 u13 f;let u18:=fun f=>k462 f u17 a4;let u19:=dne (fun f=>k61 f u7 u15);let u20:=fun f=>k278 f u19;let u21:=fun f=>k326 f u18;let u22:=dne (fun f=>k40 u20 u5 f);let u23:=dne (fun f=>k59 u9 u21 f);let u24:=fun f=>k123 f u22;let u25:=dne (fun f=>k465 f a4 a3 a2 u24 a0);let u26:=fun f=>k152 f u25;let u27:=dne (fun f=>k12 a0 f u26);let u28:=fun f=>k154 u27 f;let u29:=dne (fun f=>k69 f u28 u10);let u30:=fun f=>k162 f u29;let u31:=fun f=>k273 f u29;let u32:=dne (fun f=>k38 u31 u4 f);let u33:=fun f=>k269 u32 f;let u34:=fun f=>k393 u27 u33 f;let u35:=dne (fun f=>k420 u25 u33 u30 f);let u36:=fun f=>k229 f u35;let u37:=dne (fun f=>k27 f u36 u34);let u38:=fun f=>k187 f u37;let u39:=fun f=>k444 f u38 u23 a4 u16 u24 a2;k449 u16 u39 u2 u21 u38
  have k467:T 39 2→F 40 0→F 23 1→F 16 2→T 28 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k37 f a4;let u1:=fun f=>k77 f a4;let u2:=fun f=>k248 f a0;let u3:=fun f=>k265 a4 f;let u4:=dne (fun f=>k466 f a0 a1 a2 a3 a4);let u5:=dne (fun f=>k30 f a2 u2);let u6:=dne (fun f=>k391 u4 f);let u7:=fun f=>k10 u6 f;let u8:=fun f=>k352 f u0 u7;let u9:=fun f=>k353 f u8 u0 u5;let u10:=dne (fun f=>k23 f u9 a3);let u11:=dne (fun f=>k40 f u3 u8);let u12:=fun f=>k73 f u10;let u13:=dne (fun f=>k321 u11 f a1);let u14:=dne (fun f=>k0 u12 u1 f);k72 u14 u13
  have k468:F 18 2→F 13 0→T 45 0→F 23 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k207 f a2;let u1:=fun f=>k314 f;let u2:=dne (fun f=>k358 a2 a3 a0 f);let u3:=dne (fun f=>k25 u0 f a0);let u4:=fun f=>k176 f u3;let u5:=fun f=>k285 u2 f;let u6:=dne (fun f=>k18 a1 u4 f);let u7:=dne (fun f=>k66 u5 u1 f);k179 u6 u7
  have k469:T 6 0→F 48 2→F 48 0→T 18 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k26 f a3;let u1:=dne (fun f=>k64 a2 f a1);let u2:=fun f=>k137 a0 f;let u3:=fun f=>k177 f a3;let u4:=fun f=>k290 f u1;let u5:=fun f=>k311 f;let u6:=fun f=>k338 f a1;let u7:=fun f=>k386 a3 f;let u8:=dne (fun f=>k427 a0 f);let u9:=dne (fun f=>k54 u6 u4 f);let u10:=dne (fun f=>k69 u2 f u7);let u11:=fun f=>k95 f u9;let u12:=fun f=>k163 f u10;let u13:=fun f=>k340 f u6 u11;let u14:=dne (fun f=>k451 u8 u13 f);let u15:=fun f=>k63 f u14;let u16:=fun f=>k161 f u14;let u17:=fun f=>k294 u14 f;let u18:=dne (fun f=>k431 a1 a2 f u17 u15);let u19:=dne (fun f=>k14 f u12 u16);let u20:=fun f=>k91 u18 f;let u21:=fun f=>k96 u18 f;let u22:=fun f=>k156 u19 f;let u23:=dne (fun f=>k430 u20 f u17 u15 u3 u0);let u24:=dne (fun f=>k67 u21 f u17);let u25:=fun f=>k119 f u24;let u26:=fun f=>k226 u23 f;let u27:=dne (fun f=>k367 f u25 u22 u16);let u28:=dne (fun f=>k55 u26 u5 f);k117 u27 u28
  have k470:F 16 2→F 6 0→F 48 2→T 18 2→F 23 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k26 f a3;let u1:=fun f=>k177 f a3;let u2:=fun f=>k206 a3 f;let u3:=fun f=>k330 f u0 a0 u2;let u4:=fun f=>k385 a4 f;let u5:=fun f=>k457 f a4 u3 a1 u2 u0 u1 a2;let u6:=fun f=>k458 f u5 a1;let u7:=dne (fun f=>k342 a4 a0 u5 f a2 u2 u1);let u8:=fun f=>k76 u7 f;let u9:=fun f=>k79 u7 f;let u10:=dne (fun f=>k36 u8 u5 f);let u11:=fun f=>k134 f u10;let u12:=fun f=>k263 u10 f;let u13:=fun f=>k339 f u9 u12;let u14:=dne (fun f=>k9 a1 f u11);let u15:=dne (fun f=>k38 u6 f u12);let u16:=fun f=>k138 u14 f;let u17:=fun f=>k268 u15 f;let u18:=dne (fun f=>k432 u13 u1 u17 u0 f);let u19:=dne (fun f=>k69 f u16 u4);k162 u18 u19
  have k471:T 28 2→F 29 0→F 44 0→F 6 0→T 18 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k26 f a4;let u1:=fun f=>k134 f a0;let u2:=fun f=>k177 f a4;let u3:=fun f=>k263 a0 f;let u4:=fun f=>k339 f a2 u3;let u5:=fun f=>k381 a2 f;let u6:=dne (fun f=>k9 a3 f u1);let u7:=dne (fun f=>k38 a1 f u3);let u8:=fun f=>k138 u6 f;let u9:=fun f=>k268 u7 f;let u10:=dne (fun f=>k432 u4 u2 u9 u0 f);let u11:=dne (fun f=>k69 f u8 u5);k162 u10 u11
  have k472:F 28 1→F 44 0→F 0 2→F 6 0→T 18 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k26 f a4;let u1:=fun f=>k177 f a4;let u2:=fun f=>k206 a4 f;let u3:=fun f=>k381 a1 f;let u4:=fun f=>k458 f a0 a3;let u5:=fun f=>k471 f u4 a1 a3 a4;let u6:=dne (fun f=>k36 f a0 u5);let u7:=fun f=>k76 f u6;let u8:=dne (fun f=>k0 u7 f a2);let u9:=dne (fun f=>k426 u8 f u2 u0);let u10:=fun f=>k272 f u9;let u11:=fun f=>k339 f a1 u10;let u12:=dne (fun f=>k38 u4 f u10);let u13:=fun f=>k268 u12 f;let u14:=fun f=>k274 u12 f;let u15:=dne (fun f=>k432 u11 u1 u13 u0 f);let u16:=dne (fun f=>k69 f u14 u3);k162 u15 u16
  have k473:F 3 2→T 18 2→F 13 0→F 23 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k26 f a1;let u1:=fun f=>k177 f a1;let u2:=fun f=>k206 a1 f;let u3:=fun f=>k297 f;let u4:=fun f=>k299 f;let u5:=dne (fun f=>k356 a1 f a0 a2);let u6:=fun f=>k83 f u5;let u7:=fun f=>k100 f u5;let u8:=dne (fun f=>k2 u3 u6 f);let u9:=dne (fun f=>k5 f u7 a0);let u10:=fun f=>k87 u8 f;let u11:=fun f=>k108 u9 f;let u12:=fun f=>k469 f u10 u11 a1;let u13:=dne (fun f=>k470 f u12 u10 a1 a3);let u14:=fun f=>k75 f u13;let u15:=fun f=>k166 f u13;let u16:=dne (fun f=>k16 f u4 u15);let u17:=fun f=>k168 u16 f;let u18:=dne (fun f=>k472 f u17 u14 u12 a1);let u19:=fun f=>k77 f u18;k457 u18 a3 u19 u12 u2 u0 u1 u10
  have k474:F 6 0→T 28 1→T 18 2→False:=fun a0 a1 a2=>let u0:=fun f=>k26 f a2;let u1:=fun f=>k77 f a1;let u2:=fun f=>k133 f a1;let u3:=fun f=>k206 a2 f;let u4:=fun f=>k262 a1 f;let u5:=fun f=>k265 a1 f;let u6:=fun f=>k313 f;let u7:=fun f=>k428 u4 a0 f u0;let u8:=fun f=>k448 a1 u7 f;let u9:=dne (fun f=>k9 a0 u2 f);let u10:=fun f=>k136 u9 f;let u11:=dne (fun f=>k61 f u6 u10);let u12:=fun f=>k278 f u11;let u13:=dne (fun f=>k40 u12 u5 f);let u14:=fun f=>k123 f u13;let u15:=fun f=>k464 f u8 u7 u14 u1;let u16:=fun f=>k332 f u7 u14 u15;let u17:=dne (fun f=>k30 f u8 u16);let u18:=fun f=>k243 u17 f;let u19:=dne (fun f=>k329 u17 f u0 u3);let u20:=fun f=>k462 f u18 u15;k326 u19 u20
  have k475:T 47 2→T 10 0→F 15 0→T 18 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k15 a1 f;let u1:=fun f=>k26 f a3;let u2:=fun f=>k63 f a0;let u3:=fun f=>k156 a1 f;let u4:=fun f=>k177 f a3;let u5:=fun f=>k294 a0 f;let u6:=fun f=>k311 f;let u7:=dne (fun f=>k430 a2 f u5 u2 u4 u1);let u8:=fun f=>k226 u7 f;let u9:=fun f=>k228 u7 f;let u10:=dne (fun f=>k55 u8 u6 f);let u11:=dne (fun f=>k67 u9 f u5);let u12:=fun f=>k117 f u10;let u13:=fun f=>k119 f u11;k367 u12 u13 u3 u0
  have k476:F 47 2→F 20 2→F 15 0→F 41 0→T 8 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k150 a4 f;let u1:=dne (fun f=>k451 a4 f a0);let u2:=dne (fun f=>k62 u0 f a0);let u3:=fun f=>k293 u2 f;let u4:=dne (fun f=>k340 u1 a3 f);let u5:=fun f=>k93 u4 f;let u6:=fun f=>k98 u4 f;let u7:=dne (fun f=>k21 a2 f u5);let u8:=dne (fun f=>k67 f u3 u6);let u9:=fun f=>k188 u7 f;let u10:=fun f=>k228 f u8;k27 u10 u9 a1
  have k477:F 48 2→T 6 0→T 18 2→False:=fun a0 a1 a2=>let u0:=fun f=>k26 f a2;let u1:=fun f=>k137 a1 f;let u2:=fun f=>k177 f a2;let u3:=fun f=>k338 f a0;let u4:=fun f=>k386 a2 f;let u5:=dne (fun f=>k427 a1 f);let u6:=dne (fun f=>k469 a1 a0 f a2);let u7:=dne (fun f=>k69 u1 f u4);let u8:=fun f=>k163 f u7;let u9:=fun f=>k193 f u6;let u10:=fun f=>k424 f u9 u2 u0;let u11:=dne (fun f=>k476 f u10 u9 u3 u5);let u12:=fun f=>k161 f u11;let u13:=fun f=>k475 u11 f u9 a2;k14 u13 u8 u12
  have k478:T 6 0→T 18 2→False:=fun a0 a1=>let u0:=fun f=>k297 f;let u1:=dne (fun f=>k427 a0 f);let u2:=dne (fun f=>k477 f a0 a1);let u3:=fun f=>k87 f u2;let u4:=fun f=>k110 f u2;let u5:=fun f=>k291 f u2;let u6:=dne (fun f=>k2 u0 f u3);let u7:=fun f=>k83 u6 f;let u8:=dne (fun f=>k356 a1 u7 u4 f);let u9:=fun f=>k454 f u5 u8;k456 u1 u8 u9
  have k479:T 13 0→T 18 2→False:=fun a0 a1=>let u0:=fun f=>k26 f a1;let u1:=fun f=>k206 a1 f;let u2:=fun f=>k386 a1 f;let u3:=fun f=>k478 f a1;let u4:=fun f=>k474 u3 f a1;let u5:=fun f=>k458 f u4 u3;let u6:=dne (fun f=>k461 u4 f u3 a0);let u7:=fun f=>k162 u6 f;let u8:=dne (fun f=>k69 u7 f u2);let u9:=fun f=>k274 f u8;let u10:=fun f=>k428 u9 u3 f u0;let u11:=dne (fun f=>k38 u5 u9 f);let u12:=fun f=>k327 f u10 u1;k459 u11 u10 u4 u12 a0
  have k480:T 23 1→T 18 2→False:=fun a0 a1=>let u0:=fun f=>k206 a1 f;let u1:=dne (fun f=>k327 a0 f u0);let u2:=fun f=>k478 f a1;let u3:=dne (fun f=>k452 u2 f u1 a0);k474 u2 u3 a1
  have k481:T 18 2→False:=fun a0=>let u0:=fun f=>k299 f;let u1:=fun f=>k478 f a0;let u2:=fun f=>k479 f a0;let u3:=fun f=>k480 f a0;let u4:=dne (fun f=>k473 f a0 u2 u3);let u5:=fun f=>k474 u1 f a0;let u6:=fun f=>k110 u4 f;let u7:=dne (fun f=>k470 f u1 u6 a0 u3);let u8:=fun f=>k75 f u7;let u9:=fun f=>k166 f u7;let u10:=dne (fun f=>k472 u5 f u8 u1 a0);let u11:=dne (fun f=>k16 f u0 u9);k168 u11 u10
  have k482:F 31 0→F 31 1→F 10 0→T 12 1→F 48 2→False:=fun a0 a1 a2 a3 a4=>let u0:=dne (fun f=>k41 a0 a1 f);let u1:=fun f=>k158 f u0;let u2:=fun f=>k311 f;let u3:=fun f=>k338 f a4;let u4:=dne (fun f=>k14 a2 f u1);let u5:=fun f=>k160 u4 f;let u6:=dne (fun f=>k337 u4 a0 f);let u7:=fun f=>k117 u6 f;let u8:=fun f=>k120 u6 f;let u9:=fun f=>k438 f u3 u8 u5;let u10:=dne (fun f=>k55 f u2 u7);let u11:=fun f=>k226 f u10;let u12:=dne (fun f=>k440 f u9 a3 u11 u8);let u13:=fun f=>k91 f u12;let u14:=fun f=>k193 u12 f;k431 a4 u14 u13 u8 u5
  have k483:F 29 2→F 44 0→T 12 1→F 48 2→F 29 0→False:=fun a0 a1 a2 a3 a4=>let u0:=dne (fun f=>k38 a4 f a0);let u1:=fun f=>k268 u0 f;let u2:=fun f=>k274 u0 f;let u3:=fun f=>k339 f a1 a0;let u4:=fun f=>k371 a2 u3 f;let u5:=dne (fun f=>k482 u3 u1 f a2 a3);let u6:=dne (fun f=>k69 f u2 u4);k162 u5 u6
  have k484:T 16 2→F 0 0→F 44 2→False:=fun a0 a1 a2=>let u0:=fun f=>k75 f a0;let u1:=fun f=>k166 f a0;let u2:=fun f=>k299 f;let u3:=dne (fun f=>k0 a1 f u0);let u4:=dne (fun f=>k16 f u2 u1);let u5:=fun f=>k80 u3 f;let u6:=fun f=>k168 u4 f;k57 u6 u5 a2
  have k485:T 0 2→F 48 2→T 29 2→F 13 0→F 28 1→F 8 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k1 f a0;let u1:=fun f=>k72 a0 f;let u2:=fun f=>k75 a0 f;let u3:=fun f=>k429 a0 f a4;let u4:=fun f=>k481 f;let u5:=fun f=>k450 u3 u4 u1 f;let u6:=dne (fun f=>k465 f u2 u5 u3 u1 a5);let u7:=fun f=>k63 f u6;let u8:=fun f=>k294 u6 f;let u9:=fun f=>k347 f u5 u2 a4 u0;let u10:=fun f=>k326 f u9;let u11:=dne (fun f=>k449 a3 a1 u4 u10 f);let u12:=fun f=>k91 f u11;let u13:=fun f=>k193 u11 f;k431 a1 u13 u12 u8 u7
  have k486:F 48 2→T 29 2→F 13 0→F 28 1→F 8 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k263 f a1;let u1:=fun f=>k272 a1 f;let u2:=fun f=>k298 f;let u3:=fun f=>k481 f;let u4:=fun f=>k485 f a0 a1 a2 a3 a4;let u5:=dne (fun f=>k36 f a3 u0);let u6:=fun f=>k76 f u5;let u7:=fun f=>k484 f u6 u1;let u8:=dne (fun f=>k0 u6 f u4);let u9:=fun f=>k74 u8 f;let u10:=dne (fun f=>k23 f u9 u7);let u11:=fun f=>k196 u10 f;let u12:=fun f=>k462 f u11 u7;let u13:=fun f=>k326 f u12;let u14:=dne (fun f=>k449 a2 a0 u3 u13 f);let u15:=fun f=>k193 u14 f;let u16:=dne (fun f=>k442 a0 u15 f u13 a2 u3);let u17:=fun f=>k141 f u16;let u18:=fun f=>k171 u16 f;let u19:=dne (fun f=>k11 u2 u17 f);let u20:=dne (fun f=>k25 f u18 u3);let u21:=fun f=>k145 u19 f;let u22:=fun f=>k207 u20 f;k59 u22 u13 u21
  have k487:T 47 2→F 20 0→F 31 2→F 8 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k152 f a0;let u1:=fun f=>k389 f;let u2:=dne (fun f=>k12 a3 f u0);let u3:=fun f=>k154 u2 f;let u4:=fun f=>k393 u2 a2 f;let u5:=dne (fun f=>k27 a1 f u4);let u6:=dne (fun f=>k69 f u3 u1);let u7:=fun f=>k162 f u6;let u8:=fun f=>k229 u5 f;k420 a0 a2 u7 u8
  have k488:T 47 1→F 2 0→F 41 2→F 8 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k151 f a0;let u1:=fun f=>k293 a0 f;let u2:=fun f=>k407 f u1 a2 a1;k12 a3 u0 u2
  have k489:T 15 0→F 41 2→F 31 2→F 8 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k91 f a0;let u1:=fun f=>k187 a0 f;let u2:=fun f=>k487 f u1 a2 a3;let u3:=fun f=>k488 f u0 a1 a3;let u4:=dne (fun f=>k62 f u3 u2);let u5:=fun f=>k184 f u4;let u6:=fun f=>k292 u4 f;let u7:=fun f=>k325 f u5 a1;let u8:=fun f=>k396 a2 a3 f u7;let u9:=dne (fun f=>k3 u0 u7 f);let u10:=dne (fun f=>k27 u1 f u8);let u11:=fun f=>k98 u9 f;let u12:=fun f=>k229 u10 f;k67 u6 u12 u11
  have k490:T 29 2→F 35 0→F 13 0→F 28 1→F 8 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k269 a0 f;let u1:=dne (fun f=>k486 f a0 a2 a3 a4);let u2:=fun f=>k195 f u1;let u3:=fun f=>k291 f u1;let u4:=fun f=>k489 f u3 u0 a4;let u5:=dne (fun f=>k21 u4 f u2);let u6:=fun f=>k92 f u5;let u7:=dne (fun f=>k355 u5 a1 f);k396 u0 a4 u7 u6
  have k491:F 28 1→F 29 2→T 13 0→F 31 2→F 6 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k458 f a0 a4;let u1:=dne (fun f=>k461 a0 f a4 a2);let u2:=dne (fun f=>k38 u0 f a1);let u3:=fun f=>k156 u1 f;let u4:=fun f=>k268 u2 f;k41 u3 u4 a3
  have k492:T 28 1→F 23 0→F 18 0→F 6 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k77 f a0;let u1:=fun f=>k133 f a0;let u2:=fun f=>k262 a0 f;let u3:=fun f=>k265 a0 f;let u4:=fun f=>k313 f;let u5:=fun f=>k428 u2 a3 f a2;let u6:=fun f=>k448 a0 u5 f;let u7:=dne (fun f=>k9 a3 u1 f);let u8:=dne (fun f=>k30 a1 u6 f);let u9:=fun f=>k136 u7 f;let u10:=dne (fun f=>k61 f u4 u9);let u11:=fun f=>k278 f u10;let u12:=dne (fun f=>k40 u11 u3 f);let u13:=fun f=>k123 f u12;let u14:=dne (fun f=>k332 u8 u5 u13 f);k464 u14 u6 u5 u13 u0
  have k493:F 31 2→F 45 1→T 15 1→F 3 2→F 8 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k92 f a2;let u1:=fun f=>k303 f;let u2:=fun f=>k314 f;let u3:=fun f=>k396 a0 a4 f u0;let u4:=fun f=>k427 f a4;let u5:=fun f=>k481 f;let u6:=dne (fun f=>k355 a2 f u3);let u7:=dne (fun f=>k350 u6 a3 f);let u8:=fun f=>k175 u7 f;let u9:=fun f=>k178 u7 f;let u10:=dne (fun f=>k25 u8 f u5);let u11:=dne (fun f=>k66 u9 u2 f);let u12:=fun f=>k205 u10 f;let u13:=fun f=>k286 f u11;let u14:=fun f=>k329 f a1 u8 u13;let u15:=fun f=>k492 f u14 u8 u4;let u16:=dne (fun f=>k51 f u12 u13);let u17:=fun f=>k255 f u16;let u18:=dne (fun f=>k491 u15 f u7 a0 u4);let u19:=dne (fun f=>k33 u17 u1 f);let u20:=fun f=>k39 f u18;let u21:=fun f=>k258 u19 f;let u22:=fun f=>k428 u20 u4 f u8;let u23:=dne (fun f=>k459 u18 u22 u15 f u7);let u24:=dne (fun f=>k53 u22 f u21);k250 u23 u24
  have k494:F 28 1→F 29 2→F 45 1→T 15 1→F 3 2→F 6 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k92 f a3;let u1:=fun f=>k389 f;let u2:=fun f=>k458 f a0 a5;let u3:=fun f=>k481 f;let u4:=dne (fun f=>k38 u2 f a1);let u5:=fun f=>k274 u4 f;let u6:=dne (fun f=>k69 f u5 u1);let u7:=fun f=>k162 f u6;let u8:=fun f=>k437 f u7 a0 a5;let u9:=fun f=>k461 a0 u7 a5 f;let u10:=fun f=>k468 u3 u9 f u8;let u11:=dne (fun f=>k59 u10 a2 f);let u12:=fun f=>k254 f u11;let u13:=fun f=>k350 f a4 u9;let u14:=dne (fun f=>k355 a3 u13 f);let u15:=fun f=>k446 f u11 u0 u14;k30 u15 u8 u12
  have k495:T 48 2→F 8 0→F 15 0→False:=fun a0 a1 a2=>let u0:=fun f=>k87 f a0;let u1:=fun f=>k110 f a0;let u2:=fun f=>k195 f a0;let u3:=fun f=>k297 f;let u4:=fun f=>k313 f;let u5:=fun f=>k389 f;let u6:=fun f=>k427 f a1;let u7:=fun f=>k481 f;let u8:=dne (fun f=>k2 u3 f u0);let u9:=dne (fun f=>k21 a2 f u2);let u10:=fun f=>k83 u8 f;let u11:=fun f=>k360 f u7 u10;let u12:=dne (fun f=>k493 f u11 u9 u1 a1);let u13:=fun f=>k269 f u12;let u14:=dne (fun f=>k494 f u13 u11 u9 u1 u6);let u15:=fun f=>k37 f u14;let u16:=fun f=>k77 f u14;let u17:=fun f=>k133 f u14;let u18:=fun f=>k262 u14 f;let u19:=fun f=>k265 u14 f;let u20:=dne (fun f=>k9 u6 u17 f);let u21:=dne (fun f=>k38 f u18 u13);let u22:=fun f=>k136 u20 f;let u23:=fun f=>k273 u21 f;let u24:=dne (fun f=>k61 f u4 u22);let u25:=dne (fun f=>k69 u23 f u5);let u26:=fun f=>k154 f u25;let u27:=fun f=>k278 f u24;let u28:=dne (fun f=>k12 a1 u26 f);let u29:=dne (fun f=>k40 u27 u19 f);let u30:=fun f=>k123 f u29;let u31:=fun f=>k152 u28 f;let u32:=fun f=>k331 f u27 u30;let u33:=fun f=>k423 u32 u15 u19 u30 f;let u34:=fun f=>k464 f u33 u32 u30 u16;k465 u31 u34 u33 u32 u30 a1
  have k496:T 28 1→F 29 2→F 8 0→False:=fun a0 a1 a2=>let u0:=fun f=>k37 f a0;let u1:=fun f=>k77 f a0;let u2:=fun f=>k133 f a0;let u3:=fun f=>k262 a0 f;let u4:=fun f=>k265 a0 f;let u5:=fun f=>k313 f;let u6:=fun f=>k389 f;let u7:=fun f=>k427 f a2;let u8:=dne (fun f=>k9 u7 u2 f);let u9:=dne (fun f=>k38 f u3 a1);let u10:=fun f=>k136 u8 f;let u11:=fun f=>k273 u9 f;let u12:=dne (fun f=>k61 f u5 u10);let u13:=dne (fun f=>k69 u11 f u6);let u14:=fun f=>k154 f u13;let u15:=fun f=>k278 f u12;let u16:=dne (fun f=>k12 a2 u14 f);let u17:=dne (fun f=>k40 u15 u4 f);let u18:=fun f=>k123 f u17;let u19:=fun f=>k152 u16 f;let u20:=fun f=>k331 f u15 u18;let u21:=fun f=>k423 u20 u0 u4 u18 f;let u22:=fun f=>k464 f u21 u20 u18 u1;k465 u19 u22 u21 u20 u18 a2
  have k497:T 31 2→F 8 0→F 15 0→False:=fun a0 a1 a2=>let u0:=fun f=>k42 f a0;let u1:=fun f=>k269 f a0;let u2:=fun f=>k319 f u0 u1;let u3:=fun f=>k381 u2 f;let u4:=fun f=>k427 f a1;let u5:=fun f=>k481 f;let u6:=fun f=>k495 f a1 a2;let u7:=fun f=>k496 f u1 a1;let u8:=fun f=>k458 f u7 u4;let u9:=fun f=>k483 u1 u2 f u6 u8;let u10:=dne (fun f=>k38 u8 f u1);let u11:=fun f=>k274 u10 f;let u12:=fun f=>k360 f u5 u9;let u13:=dne (fun f=>k449 f u6 u5 u12 a2);let u14:=dne (fun f=>k461 u7 f u4 u13);let u15:=dne (fun f=>k69 f u11 u3);k162 u14 u15
  have k498:F 29 2→F 8 0→F 15 0→False:=fun a0 a1 a2=>let u0:=fun f=>k427 f a1;let u1:=fun f=>k481 f;let u2:=fun f=>k495 f a1 a2;let u3:=fun f=>k496 f a0 a1;let u4:=fun f=>k497 f a1 a2;let u5:=fun f=>k458 f u3 u0;let u6:=fun f=>k491 u3 a0 f u4 u0;let u7:=dne (fun f=>k38 u5 f a0);let u8:=fun f=>k268 u7 f;let u9:=dne (fun f=>k449 u6 u2 u1 f a2);let u10:=dne (fun f=>k41 f u8 u4);let u11:=fun f=>k253 f u9;let u12:=dne (fun f=>k326 u9 f);let u13:=dne (fun f=>k339 u10 f a0);let u14:=fun f=>k58 u13 f;let u15:=fun f=>k79 f u13;let u16:=dne (fun f=>k347 u12 u11 f u3 u15);k484 u16 u15 u14
  have k499:F 28 1→T 29 2→F 48 2→F 8 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k39 f a1;let u1:=fun f=>k314 f;let u2:=fun f=>k427 f a3;let u3:=dne (fun f=>k486 a2 a1 f a0 a3);let u4:=fun f=>k175 u3 f;let u5:=fun f=>k178 u3 f;let u6:=fun f=>k428 u0 u2 f u4;let u7:=dne (fun f=>k459 a1 u6 a0 f u3);let u8:=dne (fun f=>k66 u5 u1 f);let u9:=fun f=>k286 f u8;k327 u7 u6 u9
  have k500:F 8 0→F 15 0→False:=fun a0 a1=>let u0:=fun f=>k313 f;let u1:=fun f=>k427 f a0;let u2:=fun f=>k481 f;let u3:=fun f=>k495 f a0 a1;let u4:=dne (fun f=>k498 f a0 a1);let u5:=dne (fun f=>k499 f u4 u3 a0);let u6:=fun f=>k37 f u5;let u7:=fun f=>k77 f u5;let u8:=fun f=>k133 f u5;let u9:=fun f=>k265 u5 f;let u10:=dne (fun f=>k9 u1 u8 f);let u11:=fun f=>k136 u10 f;let u12:=dne (fun f=>k61 f u0 u11);let u13:=fun f=>k278 f u12;let u14:=dne (fun f=>k40 u13 u9 f);let u15:=fun f=>k123 f u14;let u16:=fun f=>k331 f u13 u15;let u17:=fun f=>k423 u16 u6 u9 u15 f;let u18:=fun f=>k464 f u17 u16 u15 u7;let u19:=fun f=>k467 f u16 u17 u18 u5;let u20:=fun f=>k332 f u16 u15 u18;let u21:=dne (fun f=>k30 f u17 u20);let u22:=fun f=>k243 u21 f;let u23:=fun f=>k462 f u22 u18;let u24:=fun f=>k326 f u23;let u25:=dne (fun f=>k334 u24 u21 u3 u19 f);let u26:=dne (fun f=>k449 f u3 u2 u24 a1);k19 u26 u25
  have k501:F 48 2→F 15 0→False:=fun a0 a1=>let u0:=fun f=>k311 f;let u1:=fun f=>k338 f a0;let u2:=fun f=>k389 f;let u3:=fun f=>k481 f;let u4:=dne (fun f=>k500 f a1);let u5:=fun f=>k153 u4 f;let u6:=fun f=>k456 u4 f a1;let u7:=dne (fun f=>k69 u5 f u2);let u8:=fun f=>k163 f u7;let u9:=dne (fun f=>k449 u6 a0 u3 f a1);let u10:=dne (fun f=>k360 u9 u3 f);let u11:=fun f=>k439 f a1 u10;let u12:=dne (fun f=>k476 f u11 a1 u1 u4);let u13:=fun f=>k63 f u12;let u14:=fun f=>k161 f u12;let u15:=fun f=>k294 u12 f;let u16:=fun f=>k438 f u1 u15 u13;let u17:=dne (fun f=>k440 a1 u16 u10 f u15);let u18:=dne (fun f=>k14 f u8 u14);let u19:=fun f=>k156 u18 f;let u20:=fun f=>k226 u17 f;let u21:=fun f=>k228 u17 f;let u22:=dne (fun f=>k55 u20 u0 f);let u23:=dne (fun f=>k67 u21 f u15);let u24:=fun f=>k117 f u22;let u25:=fun f=>k119 f u23;k367 u24 u25 u19 u14
  have k502:F 23 1→F 15 0→False:=fun a0 a1=>let u0:=fun f=>k297 f;let u1:=fun f=>k481 f;let u2:=dne (fun f=>k500 f a1);let u3:=dne (fun f=>k501 f a1);let u4:=fun f=>k87 f u3;let u5:=fun f=>k110 f u3;let u6:=fun f=>k195 f u3;let u7:=fun f=>k456 u2 f a1;let u8:=fun f=>k468 u1 u7 f a0;let u9:=dne (fun f=>k2 u0 f u4);let u10:=dne (fun f=>k21 a1 f u6);let u11:=fun f=>k83 u9 f;let u12:=fun f=>k92 f u10;let u13:=fun f=>k350 f u5 u7;let u14:=dne (fun f=>k355 u10 u13 f);let u15:=fun f=>k360 f u1 u11;let u16:=dne (fun f=>k59 u8 u15 f);let u17:=fun f=>k254 f u16;let u18:=fun f=>k446 f u16 u12 u14;k30 u18 a0 u17
  have k503:F 15 0→False:=fun a0=>let u0:=fun f=>k303 f;let u1:=fun f=>k314 f;let u2:=fun f=>k481 f;let u3:=dne (fun f=>k500 f a0);let u4:=dne (fun f=>k501 f a0);let u5:=dne (fun f=>k502 f a0);let u6:=fun f=>k110 f u4;let u7:=fun f=>k195 f u4;let u8:=fun f=>k247 u5 f;let u9:=fun f=>k250 u5 f;let u10:=fun f=>k411 f u5;let u11:=fun f=>k456 u3 f a0;let u12:=dne (fun f=>k21 a0 f u7);let u13:=fun f=>k350 f u6 u11;let u14:=dne (fun f=>k355 u12 u13 f);let u15:=dne (fun f=>k424 u14 a0 f u10);let u16:=fun f=>k179 u15 f;let u17:=dne (fun f=>k66 f u1 u16);let u18:=fun f=>k285 f u17;let u19:=dne (fun f=>k51 u18 u8 f);let u20:=fun f=>k256 f u19;let u21:=dne (fun f=>k33 f u0 u20);let u22:=fun f=>k257 u21 f;let u23:=dne (fun f=>k450 u22 u2 f u5);let u24:=dne (fun f=>k53 u22 u9 f);k129 u23 u24
  have k504:T 2 0→False:=fun a0=>let u0:=fun f=>k91 a0 f;k503 u0
  have k505:T 35 0→False:=fun a0=>let u0:=fun f=>k190 f a0;k503 u0
  have k506:T 48 0→False:=fun a0=>let u0:=fun f=>k65 a0 f;let u1:=fun f=>k193 f a0;k501 u0 u1
  have k507:T 8 0→F 28 1→F 16 2→T 23 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k31 a3 f;let u1:=fun f=>k153 a0 f;let u2:=fun f=>k299 f;let u3:=fun f=>k385 u0 f;let u4:=dne (fun f=>k391 a0 f);let u5:=fun f=>k10 u4 f;let u6:=dne (fun f=>k69 u1 f u3);let u7:=fun f=>k132 u4 f;let u8:=fun f=>k274 f u6;let u9:=fun f=>k352 f u7 u5;let u10:=fun f=>k353 f u9 u7 a3;let u11:=dne (fun f=>k23 f u10 a2);let u12:=dne (fun f=>k36 u7 a1 f);let u13:=fun f=>k73 f u11;let u14:=fun f=>k165 f u11;let u15:=fun f=>k263 u12 f;let u16:=fun f=>k322 f u13 a1 u15;let u17:=dne (fun f=>k16 u14 u2 f);let u18:=dne (fun f=>k38 f u8 u15);let u19:=fun f=>k169 u17 f;let u20:=fun f=>k270 u18 f;k57 u20 u16 u19
  have k508:F 28 1→F 41 2→T 23 0→T 45 2→F 13 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k31 a2 f;let u1:=fun f=>k238 f a3;let u2:=fun f=>k243 a2 f;let u3:=fun f=>k249 a2 f;let u4:=fun f=>k318 f u2 u1;let u5:=dne (fun f=>k502 u0 f);let u6:=fun f=>k505 f;let u7:=fun f=>k507 f a0 u4 a2;let u8:=fun f=>k427 f u7;let u9:=fun f=>k458 f a0 u8;let u10:=dne (fun f=>k489 u5 a1 f u7);let u11:=fun f=>k490 f u6 a4 a0 u7;let u12:=dne (fun f=>k38 u9 f u11);let u13:=fun f=>k42 f u10;let u14:=fun f=>k319 f u13 u11;k351 u12 u14 u3 u2 a3 u4
  have k509:F 8 0→T 28 1→F 41 2→False:=fun a0 a1 a2=>let u0:=dne (fun f=>k496 a1 f a0);let u1:=dne (fun f=>k500 a0 f);let u2:=fun f=>k269 u0 f;k489 u1 a2 u2 a0
  have k510:F 23 1→F 45 1→F 13 0→False:=fun a0 a1 a2=>let u0:=fun f=>k298 f;let u1:=fun f=>k481 f;let u2:=fun f=>k506 f;let u3:=fun f=>k468 u1 a2 f a0;let u4:=dne (fun f=>k59 u3 a1 f);let u5:=fun f=>k145 f u4;let u6:=fun f=>k238 f u4;let u7:=fun f=>k254 f u4;let u8:=dne (fun f=>k11 u0 f u5);let u9:=dne (fun f=>k30 f a0 u7);let u10:=fun f=>k141 u8 f;let u11:=fun f=>k243 u9 f;let u12:=fun f=>k249 u9 f;let u13:=fun f=>k318 f u11 u6;let u14:=dne (fun f=>k442 f u2 u10 a1 a2 u1);let u15:=fun f=>k291 f u14;let u16:=dne (fun f=>k508 f u15 u9 u4 a2);let u17:=dne (fun f=>k509 f u16 u15);let u18:=fun f=>k37 f u16;let u19:=fun f=>k77 f u16;let u20:=fun f=>k265 u16 f;let u21:=dne (fun f=>k391 u17 f);let u22:=fun f=>k10 u21 f;let u23:=fun f=>k352 f u18 u22;let u24:=fun f=>k353 f u23 u18 u9;let u25:=dne (fun f=>k23 f u24 u13);let u26:=dne (fun f=>k40 f u20 u23);let u27:=fun f=>k73 f u25;let u28:=dne (fun f=>k321 u26 f u12);let u29:=dne (fun f=>k0 u27 u19 f);k72 u29 u28
  have k511:T 23 1→F 13 0→False:=fun a0 a1=>let u0:=fun f=>k247 a0 f;let u1:=fun f=>k250 a0 f;let u2:=fun f=>k303 f;let u3:=fun f=>k314 f;let u4:=fun f=>k411 f a0;let u5:=fun f=>k480 a0 f;let u6:=dne (fun f=>k25 u4 f u5);let u7:=fun f=>k176 f u6;let u8:=dne (fun f=>k18 a1 u7 f);let u9:=fun f=>k179 u8 f;let u10:=dne (fun f=>k66 f u3 u9);let u11:=fun f=>k285 f u10;let u12:=dne (fun f=>k51 u11 u0 f);let u13:=fun f=>k256 f u12;let u14:=dne (fun f=>k33 f u2 u13);let u15:=fun f=>k257 u14 f;let u16:=dne (fun f=>k450 u15 u5 f a0);let u17:=dne (fun f=>k53 u15 u1 f);k129 u16 u17
  have k512:F 28 1→F 44 0→T 12 1→False:=fun a0 a1 a2=>let u0:=fun f=>k83 f a2;let u1:=fun f=>k171 a2 f;let u2:=fun f=>k297 f;let u3:=fun f=>k481 f;let u4:=fun f=>k504 f;let u5:=fun f=>k505 f;let u6:=fun f=>k506 f;let u7:=dne (fun f=>k2 u2 u0 f);let u8:=dne (fun f=>k25 f u1 u3);let u9:=fun f=>k87 u7 f;let u10:=fun f=>k175 f u8;let u11:=fun f=>k338 f u9;let u12:=dne (fun f=>k64 u6 f u9);let u13:=fun f=>k290 f u12;let u14:=dne (fun f=>k54 u11 u13 f);let u15:=fun f=>k95 f u14;let u16:=fun f=>k340 f u11 u15;let u17:=dne (fun f=>k3 u4 f u15);let u18:=fun f=>k89 u17 f;let u19:=dne (fun f=>k20 u16 u18 f);let u20:=fun f=>k186 u19 f;let u21:=fun f=>k451 f u16 u20;let u22:=fun f=>k490 f u5 u10 a0 u21;let u23:=fun f=>k427 f u21;let u24:=fun f=>k458 f a0 u23;k483 u22 a1 a2 u9 u24
  have k513:T 28 1→F 30 2→F 6 0→False:=fun a0 a1 a2=>let u0:=fun f=>k133 f a0;let u1:=fun f=>k265 a0 f;let u2:=fun f=>k313 f;let u3:=dne (fun f=>k9 a2 u0 f);let u4:=dne (fun f=>k40 f u1 a1);let u5:=fun f=>k136 u3 f;let u6:=fun f=>k278 u4 f;k61 u6 u2 u5
  have k514:F 28 1→F 13 0→False:=fun a0 a1=>let u0:=fun f=>k481 f;let u1:=fun f=>k511 f a1;let u2:=dne (fun f=>k510 u1 f a1);let u3:=dne (fun f=>k326 u2 f);let u4:=dne (fun f=>k360 u2 u0 f);let u5:=dne (fun f=>k512 a0 f u4);let u6:=fun f=>k58 u5 f;let u7:=fun f=>k79 f u5;let u8:=dne (fun f=>k347 u3 u1 f a0 u7);k484 u8 u7 u6
  have k515:F 40 0→F 13 0→False:=fun a0 a1=>let u0:=fun f=>k297 f;let u1:=fun f=>k481 f;let u2:=fun f=>k504 f;let u3:=fun f=>k506 f;let u4:=fun f=>k511 f a1;let u5:=dne (fun f=>k514 f a1);let u6:=fun f=>k77 f u5;let u7:=dne (fun f=>k510 u4 f a1);let u8:=dne (fun f=>k360 u7 u1 f);let u9:=fun f=>k83 f u8;let u10:=dne (fun f=>k2 u0 u9 f);let u11:=fun f=>k87 u10 f;let u12:=fun f=>k338 f u11;let u13:=dne (fun f=>k64 u3 f u11);let u14:=fun f=>k290 f u13;let u15:=dne (fun f=>k54 u12 u14 f);let u16:=fun f=>k95 f u15;let u17:=fun f=>k340 f u12 u16;let u18:=dne (fun f=>k3 u2 f u16);let u19:=fun f=>k89 u18 f;let u20:=dne (fun f=>k20 u17 u19 f);let u21:=fun f=>k186 u20 f;let u22:=fun f=>k451 f u17 u21;let u23:=fun f=>k427 f u22;let u24:=dne (fun f=>k513 u5 f u23);let u25:=fun f=>k123 f u24;let u26:=fun f=>k464 f u4 a0 u25 u6;k465 u21 u26 u4 a0 u25 u22
  have k516:F 13 0→False:=fun a0=>let u0:=fun f=>k297 f;let u1:=fun f=>k309 f;let u2:=fun f=>k312 f;let u3:=fun f=>k481 f;let u4:=fun f=>k504 f;let u5:=fun f=>k506 f;let u6:=fun f=>k511 f a0;let u7:=dne (fun f=>k514 f a0);let u8:=dne (fun f=>k515 f a0);let u9:=fun f=>k287 u8 f;let u10:=dne (fun f=>k510 u6 f a0);let u11:=dne (fun f=>k56 u9 u2 f);let u12:=fun f=>k277 f u11;let u13:=dne (fun f=>k360 u10 u3 f);let u14:=dne (fun f=>k513 u7 u12 f);let u15:=fun f=>k83 f u13;let u16:=dne (fun f=>k427 u14 f);let u17:=dne (fun f=>k2 u0 u15 f);let u18:=fun f=>k87 u17 f;let u19:=fun f=>k148 u16 f;let u20:=fun f=>k338 f u18;let u21:=dne (fun f=>k49 u19 u1 f);let u22:=dne (fun f=>k64 u5 f u18);let u23:=fun f=>k183 f u21;let u24:=fun f=>k290 f u22;let u25:=dne (fun f=>k54 u20 u24 f);let u26:=fun f=>k95 f u25;let u27:=fun f=>k340 f u20 u26;let u28:=dne (fun f=>k3 u4 f u26);let u29:=dne (fun f=>k20 u27 f u23);k89 u28 u29
  have k517:T 13 2→False:=fun a0=>let u0:=fun f=>k19 f a0;k516 u0
  have k518:T 18 0→False:=fun a0=>let u0:=fun f=>k175 f a0;k516 u0
  have k519:T 49 0→False:=fun a0=>let u0:=fun f=>k178 f a0;k516 u0
  have k520:F 41 2→False:=fun a0=>let u0:=dne (fun f=>k503 f);let u1:=dne (fun f=>k516 f);k454 u0 a0 u1
  have k521:F 49 2→False:=fun a0=>let u0:=fun f=>k314 f;let u1:=fun f=>k519 f;k66 u1 u0 a0
  have k522:T 2 2→False:=fun a0=>let u0:=fun f=>k95 a0 f;k520 u0
  have k523:T 26 2→False:=fun a0=>let u0:=fun f=>k260 a0 f;k520 u0
  have k524:T 48 2→False:=fun a0=>let u0:=fun f=>k291 f a0;k520 u0
  have k525:T 39 2→False:=fun a0=>let u0:=fun f=>k286 a0 f;k521 u0
  have k526:F 2 1→False:=fun a0=>let u0:=fun f=>k504 f;let u1:=fun f=>k522 f;k3 u0 a0 u1
  have k527:T 14 0→False:=fun a0=>let u0:=fun f=>k180 a0 f;let u1:=fun f=>k304 f;let u2:=fun f=>k523 f;k34 u0 u1 u2
  have k528:T 14 1→False:=fun a0=>let u0:=fun f=>k89 f a0;k526 u0
  have k529:F 14 2→False:=fun a0=>let u0:=fun f=>k527 f;let u1:=fun f=>k528 f;k20 u0 u1 a0
  have k530:T 37 2→False:=fun a0=>let u0:=fun f=>k183 f a0;k529 u0
  have k531:F 37 0→False:=fun a0=>let u0:=fun f=>k309 f;let u1:=fun f=>k530 f;k49 a0 u0 u1
  have k532:T 8 0→False:=fun a0=>let u0:=fun f=>k148 a0 f;k531 u0
  have k533:T 6 0→False:=fun a0=>let u0:=dne (fun f=>k427 a0 f);k532 u0
  have k534:T 28 1→False:=fun a0=>let u0:=fun f=>k77 f a0;let u1:=fun f=>k133 f a0;let u2:=fun f=>k262 a0 f;let u3:=fun f=>k517 f;let u4:=fun f=>k518 f;let u5:=fun f=>k524 f;let u6:=fun f=>k525 f;let u7:=fun f=>k533 f;let u8:=dne (fun f=>k9 u7 u1 f);let u9:=fun f=>k425 u8 u2 f u4;let u10:=fun f=>k448 a0 u9 f;k457 a0 u10 u0 u7 u6 u4 u3 u5
  have k535:T 29 2→False:=fun a0=>let u0:=fun f=>k524 f;let u1:=fun f=>k532 f;let u2:=fun f=>k534 f;k499 u2 a0 u0 u1
  have k536:T 29 0→False:=fun a0=>let u0:=fun f=>k533 f;let u1:=fun f=>k534 f;k458 a0 u1 u0
  have k537:F 10 0→False:=fun a0=>let u0:=dne (fun f=>k516 f);let u1:=fun f=>k533 f;let u2:=fun f=>k534 f;k461 u2 a0 u1 u0
  have k538:F 29 1→False:=fun a0=>let u0:=fun f=>k535 f;let u1:=fun f=>k536 f;k38 u1 a0 u0
  have k539:T 51 0→False:=fun a0=>let u0:=fun f=>k162 f a0;k537 u0
  have k540:T 51 1→False:=fun a0=>let u0:=fun f=>k274 f a0;k538 u0
  have k541:False:=let u0:=fun f=>k389 f;let u1:=fun f=>k539 f;let u2:=fun f=>k540 f;k69 u1 u2 u0
  exact k541
