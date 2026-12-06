theorem PEqualNP.Outside.L_lib_27799 : (∀ (E : List (Nat × Nat)),
  E = [(0, 6), (0, 16), (1, 13), (1, 32), (1, 37), (2, 8), (2, 18), (2, 31), (2, 52), (3, 33), (3, 38), (3, 50), (3, 51), (4, 21), (4, 24), (4, 29), (5, 13), (5, 37), (5, 40), (6, 19), (6, 20), (6, 29), (6, 45), (7, 15), (7, 39), (7, 41), (7, 43), (8, 10), (8, 42), (8, 45), (8, 46), (9, 24), (9, 31), (9, 34), (10, 25), (10, 47), (10, 52), (11, 14), (11, 16), (11, 26), (11, 44), (12, 37), (12, 38), (12, 51), (13, 33), (13, 50), (14, 20), (14, 25), (14, 52), (15, 33), (15, 48), (15, 51), (16, 20), (16, 42), (16, 45), (17, 21), (17, 24), (17, 34), (17, 43), (17, 50), (18, 27), (18, 28), (18, 30), (19, 23), (19, 28), (19, 30), (20, 28), (21, 25), (21, 47), (22, 24), (22, 26), (22, 44), (23, 24), (23, 29), (24, 27), (24, 30), (24, 36), (25, 44), (25, 46), (26, 36), (26, 42), (27, 31), (28, 49), (28, 52), (29, 47), (31, 36), (31, 42), (32, 39), (32, 43), (32, 50), (33, 40), (34, 35), (34, 48), (34, 49), (35, 37), (35, 38), (37, 39), (37, 41), (37, 49), (38, 44), (40, 48), (40, 49), (41, 51), (43, 48), (45, 47), (46, 48)] →
  ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have mem_step : ∀ {a : Nat × Nat} {l : List (Nat × Nat)},
      (∀ x ∈ a :: l, col x.1 ≠ col x.2) → (col a.1 ≠ col a.2) ∧ (∀ x ∈ l, col x.1 ≠ col x.2) :=
    fun h => ⟨h _ (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩
  have ⟨_,h⟩:=mem_step h
  have ⟨_,h⟩:=mem_step h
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
  have ⟨_,h⟩:=mem_step h
  have ⟨_,h⟩:=mem_step h
  have ⟨_,h⟩:=mem_step h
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
  have ⟨_,h⟩:=mem_step h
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
  have ⟨he102,h⟩:=mem_step h
  have ⟨he103,h⟩:=mem_step h
  have ⟨he104,h⟩:=mem_step h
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
  let c : Nat → Fin 3 := fun v => perm (col 17) (col 24) (col v)
  let T : Nat → Fin 3 → Prop := fun v k => c v = k
  let F : Nat → Fin 3 → Prop := fun v k => c v ≠ k
  have e2:c 1≠c 13:=perm_ne he56 he2
  have e3:c 1≠c 32:=perm_ne he56 he3
  have e4:c 1≠c 37:=perm_ne he56 he4
  have e5:c 2≠c 8:=perm_ne he56 he5
  have e6:c 2≠c 18:=perm_ne he56 he6
  have e7:c 2≠c 31:=perm_ne he56 he7
  have e8:c 2≠c 52:=perm_ne he56 he8
  have e9:c 3≠c 33:=perm_ne he56 he9
  have e10:c 3≠c 38:=perm_ne he56 he10
  have e11:c 3≠c 50:=perm_ne he56 he11
  have e12:c 3≠c 51:=perm_ne he56 he12
  have e13:c 4≠c 21:=perm_ne he56 he13
  have e14:c 4≠c 24:=perm_ne he56 he14
  have e15:c 4≠c 29:=perm_ne he56 he15
  have e16:c 5≠c 13:=perm_ne he56 he16
  have e17:c 5≠c 37:=perm_ne he56 he17
  have e18:c 5≠c 40:=perm_ne he56 he18
  have e19:c 6≠c 19:=perm_ne he56 he19
  have e20:c 6≠c 20:=perm_ne he56 he20
  have e21:c 6≠c 29:=perm_ne he56 he21
  have e22:c 6≠c 45:=perm_ne he56 he22
  have e23:c 7≠c 15:=perm_ne he56 he23
  have e24:c 7≠c 39:=perm_ne he56 he24
  have e25:c 7≠c 41:=perm_ne he56 he25
  have e26:c 7≠c 43:=perm_ne he56 he26
  have e27:c 8≠c 10:=perm_ne he56 he27
  have e28:c 8≠c 42:=perm_ne he56 he28
  have e29:c 8≠c 45:=perm_ne he56 he29
  have e30:c 8≠c 46:=perm_ne he56 he30
  have e34:c 10≠c 25:=perm_ne he56 he34
  have e35:c 10≠c 47:=perm_ne he56 he35
  have e36:c 10≠c 52:=perm_ne he56 he36
  have e37:c 11≠c 14:=perm_ne he56 he37
  have e38:c 11≠c 16:=perm_ne he56 he38
  have e39:c 11≠c 26:=perm_ne he56 he39
  have e40:c 11≠c 44:=perm_ne he56 he40
  have e41:c 12≠c 37:=perm_ne he56 he41
  have e42:c 12≠c 38:=perm_ne he56 he42
  have e43:c 12≠c 51:=perm_ne he56 he43
  have e44:c 13≠c 33:=perm_ne he56 he44
  have e45:c 13≠c 50:=perm_ne he56 he45
  have e46:c 14≠c 20:=perm_ne he56 he46
  have e47:c 14≠c 25:=perm_ne he56 he47
  have e48:c 14≠c 52:=perm_ne he56 he48
  have e49:c 15≠c 33:=perm_ne he56 he49
  have e50:c 15≠c 48:=perm_ne he56 he50
  have e51:c 15≠c 51:=perm_ne he56 he51
  have e52:c 16≠c 20:=perm_ne he56 he52
  have e53:c 16≠c 42:=perm_ne he56 he53
  have e54:c 16≠c 45:=perm_ne he56 he54
  have e55:c 17≠c 21:=perm_ne he56 he55
  have e56:c 17≠c 24:=perm_ne he56 he56
  have e57:c 17≠c 34:=perm_ne he56 he57
  have e58:c 17≠c 43:=perm_ne he56 he58
  have e59:c 17≠c 50:=perm_ne he56 he59
  have e60:c 18≠c 27:=perm_ne he56 he60
  have e61:c 18≠c 28:=perm_ne he56 he61
  have e62:c 18≠c 30:=perm_ne he56 he62
  have e63:c 19≠c 23:=perm_ne he56 he63
  have e64:c 19≠c 28:=perm_ne he56 he64
  have e65:c 19≠c 30:=perm_ne he56 he65
  have e66:c 20≠c 28:=perm_ne he56 he66
  have e67:c 21≠c 25:=perm_ne he56 he67
  have e68:c 21≠c 47:=perm_ne he56 he68
  have e69:c 22≠c 24:=perm_ne he56 he69
  have e70:c 22≠c 26:=perm_ne he56 he70
  have e71:c 22≠c 44:=perm_ne he56 he71
  have e72:c 23≠c 24:=perm_ne he56 he72
  have e73:c 23≠c 29:=perm_ne he56 he73
  have e74:c 24≠c 27:=perm_ne he56 he74
  have e75:c 24≠c 30:=perm_ne he56 he75
  have e76:c 24≠c 36:=perm_ne he56 he76
  have e77:c 25≠c 44:=perm_ne he56 he77
  have e78:c 25≠c 46:=perm_ne he56 he78
  have e79:c 26≠c 36:=perm_ne he56 he79
  have e80:c 26≠c 42:=perm_ne he56 he80
  have e81:c 27≠c 31:=perm_ne he56 he81
  have e83:c 28≠c 52:=perm_ne he56 he83
  have e84:c 29≠c 47:=perm_ne he56 he84
  have e85:c 31≠c 36:=perm_ne he56 he85
  have e86:c 31≠c 42:=perm_ne he56 he86
  have e87:c 32≠c 39:=perm_ne he56 he87
  have e88:c 32≠c 43:=perm_ne he56 he88
  have e89:c 32≠c 50:=perm_ne he56 he89
  have e90:c 33≠c 40:=perm_ne he56 he90
  have e91:c 34≠c 35:=perm_ne he56 he91
  have e92:c 34≠c 48:=perm_ne he56 he92
  have e93:c 34≠c 49:=perm_ne he56 he93
  have e94:c 35≠c 37:=perm_ne he56 he94
  have e95:c 35≠c 38:=perm_ne he56 he95
  have e96:c 37≠c 39:=perm_ne he56 he96
  have e97:c 37≠c 41:=perm_ne he56 he97
  have e98:c 37≠c 49:=perm_ne he56 he98
  have e99:c 38≠c 44:=perm_ne he56 he99
  have e100:c 40≠c 48:=perm_ne he56 he100
  have e101:c 40≠c 49:=perm_ne he56 he101
  have e102:c 41≠c 51:=perm_ne he56 he102
  have e103:c 43≠c 48:=perm_ne he56 he103
  have e104:c 45≠c 47:=perm_ne he56 he104
  have hu0 : c 17 = 0 := perm_a _ _
  have hv0 : c 24 = 1 := perm_b he56
  have k0:F 1 0→F 1 1→F 1 2→False:=@B (c 1)
  have k1:F 2 0→F 2 1→F 2 2→False:=@B (c 2)
  have k2:T 2 1→T 2 2→False:=fun a b=>n12 (a.symm.trans b)
  have k3:F 3 0→F 3 1→F 3 2→False:=@B (c 3)
  have k4:F 4 0→F 4 1→F 4 2→False:=@B (c 4)
  have k5:F 5 0→F 5 1→F 5 2→False:=@B (c 5)
  have k6:F 6 0→F 6 1→F 6 2→False:=@B (c 6)
  have k7:T 6 1→T 6 2→False:=fun a b=>n12 (a.symm.trans b)
  have k8:F 7 0→F 7 1→F 7 2→False:=@B (c 7)
  have k9:F 8 0→F 8 1→F 8 2→False:=@B (c 8)
  have k10:T 8 0→T 8 2→False:=fun a b=>n02 (a.symm.trans b)
  have k11:F 10 0→F 10 1→F 10 2→False:=@B (c 10)
  have k12:F 11 0→F 11 1→F 11 2→False:=@B (c 11)
  have k13:T 11 0→T 11 2→False:=fun a b=>n02 (a.symm.trans b)
  have k14:F 12 0→F 12 1→F 12 2→False:=@B (c 12)
  have k15:F 13 0→F 13 1→F 13 2→False:=@B (c 13)
  have k16:T 13 0→T 13 2→False:=fun a b=>n02 (a.symm.trans b)
  have k17:T 13 1→T 13 2→False:=fun a b=>n12 (a.symm.trans b)
  have k18:F 14 0→F 14 1→F 14 2→False:=@B (c 14)
  have k19:T 14 0→T 14 1→False:=fun a b=>n01 (a.symm.trans b)
  have k20:T 14 0→T 14 2→False:=fun a b=>n02 (a.symm.trans b)
  have k21:F 15 0→F 15 1→F 15 2→False:=@B (c 15)
  have k22:F 16 0→F 16 1→F 16 2→False:=@B (c 16)
  have k23:F 18 0→F 18 1→F 18 2→False:=@B (c 18)
  have k24:F 19 0→F 19 1→F 19 2→False:=@B (c 19)
  have k25:T 19 0→T 19 2→False:=fun a b=>n02 (a.symm.trans b)
  have k26:F 20 0→F 20 1→F 20 2→False:=@B (c 20)
  have k27:T 20 0→T 20 2→False:=fun a b=>n02 (a.symm.trans b)
  have k28:T 20 1→T 20 2→False:=fun a b=>n12 (a.symm.trans b)
  have k29:F 21 0→F 21 1→F 21 2→False:=@B (c 21)
  have k30:F 22 0→F 22 1→F 22 2→False:=@B (c 22)
  have k31:F 23 0→F 23 1→F 23 2→False:=@B (c 23)
  have k32:F 25 0→F 25 1→F 25 2→False:=@B (c 25)
  have k33:T 25 1→T 25 2→False:=fun a b=>n12 (a.symm.trans b)
  have k34:F 26 0→F 26 1→F 26 2→False:=@B (c 26)
  have k35:T 26 0→T 26 2→False:=fun a b=>n02 (a.symm.trans b)
  have k36:F 27 0→F 27 1→F 27 2→False:=@B (c 27)
  have k37:F 28 0→F 28 1→F 28 2→False:=@B (c 28)
  have k38:F 29 0→F 29 1→F 29 2→False:=@B (c 29)
  have k39:F 30 0→F 30 1→F 30 2→False:=@B (c 30)
  have k40:F 31 0→F 31 1→F 31 2→False:=@B (c 31)
  have k41:F 32 0→F 32 1→F 32 2→False:=@B (c 32)
  have k42:T 32 1→T 32 2→False:=fun a b=>n12 (a.symm.trans b)
  have k43:F 33 0→F 33 1→F 33 2→False:=@B (c 33)
  have k44:F 34 0→F 34 1→F 34 2→False:=@B (c 34)
  have k45:F 35 0→F 35 1→F 35 2→False:=@B (c 35)
  have k46:F 36 0→F 36 1→F 36 2→False:=@B (c 36)
  have k47:F 37 0→F 37 1→F 37 2→False:=@B (c 37)
  have k48:F 38 0→F 38 1→F 38 2→False:=@B (c 38)
  have k49:F 39 0→F 39 1→F 39 2→False:=@B (c 39)
  have k50:F 40 0→F 40 1→F 40 2→False:=@B (c 40)
  have k51:F 41 0→F 41 1→F 41 2→False:=@B (c 41)
  have k52:F 42 0→F 42 1→F 42 2→False:=@B (c 42)
  have k53:T 42 1→T 42 2→False:=fun a b=>n12 (a.symm.trans b)
  have k54:F 43 0→F 43 1→F 43 2→False:=@B (c 43)
  have k55:F 44 0→F 44 1→F 44 2→False:=@B (c 44)
  have k56:F 45 0→F 45 1→F 45 2→False:=@B (c 45)
  have k57:T 45 0→T 45 1→False:=fun a b=>n01 (a.symm.trans b)
  have k58:T 45 0→T 45 2→False:=fun a b=>n02 (a.symm.trans b)
  have k59:F 46 0→F 46 1→F 46 2→False:=@B (c 46)
  have k60:F 47 0→F 47 1→F 47 2→False:=@B (c 47)
  have k61:F 48 0→F 48 1→F 48 2→False:=@B (c 48)
  have k62:F 49 0→F 49 1→F 49 2→False:=@B (c 49)
  have k63:F 50 0→F 50 1→F 50 2→False:=@B (c 50)
  have k64:F 51 0→F 51 1→F 51 2→False:=@B (c 51)
  have k65:F 52 0→F 52 1→F 52 2→False:=@B (c 52)
  have k66:T 1 0→T 13 0→False:=fun u v=>e2 (u.trans v.symm)
  have k67:T 1 1→T 13 1→False:=fun u v=>e2 (u.trans v.symm)
  have k68:T 1 2→T 13 2→False:=fun u v=>e2 (u.trans v.symm)
  have k69:T 1 0→T 32 0→False:=fun u v=>e3 (u.trans v.symm)
  have k70:T 1 1→T 32 1→False:=fun u v=>e3 (u.trans v.symm)
  have k71:T 1 2→T 32 2→False:=fun u v=>e3 (u.trans v.symm)
  have k72:T 1 1→T 37 1→False:=fun u v=>e4 (u.trans v.symm)
  have k73:T 1 2→T 37 2→False:=fun u v=>e4 (u.trans v.symm)
  have k74:T 2 0→T 8 0→False:=fun u v=>e5 (u.trans v.symm)
  have k75:T 2 1→T 8 1→False:=fun u v=>e5 (u.trans v.symm)
  have k76:T 2 2→T 8 2→False:=fun u v=>e5 (u.trans v.symm)
  have k77:T 2 0→T 18 0→False:=fun u v=>e6 (u.trans v.symm)
  have k78:T 2 1→T 18 1→False:=fun u v=>e6 (u.trans v.symm)
  have k79:T 2 2→T 18 2→False:=fun u v=>e6 (u.trans v.symm)
  have k80:T 2 0→T 31 0→False:=fun u v=>e7 (u.trans v.symm)
  have k81:T 2 1→T 31 1→False:=fun u v=>e7 (u.trans v.symm)
  have k82:T 2 2→T 31 2→False:=fun u v=>e7 (u.trans v.symm)
  have k83:T 2 0→T 52 0→False:=fun u v=>e8 (u.trans v.symm)
  have k84:T 2 1→T 52 1→False:=fun u v=>e8 (u.trans v.symm)
  have k85:T 2 2→T 52 2→False:=fun u v=>e8 (u.trans v.symm)
  have k86:T 3 0→T 33 0→False:=fun u v=>e9 (u.trans v.symm)
  have k87:T 3 1→T 33 1→False:=fun u v=>e9 (u.trans v.symm)
  have k88:T 3 2→T 33 2→False:=fun u v=>e9 (u.trans v.symm)
  have k89:T 3 1→T 38 1→False:=fun u v=>e10 (u.trans v.symm)
  have k90:T 3 2→T 38 2→False:=fun u v=>e10 (u.trans v.symm)
  have k91:T 3 1→T 50 1→False:=fun u v=>e11 (u.trans v.symm)
  have k92:T 3 2→T 50 2→False:=fun u v=>e11 (u.trans v.symm)
  have k93:T 3 0→T 51 0→False:=fun u v=>e12 (u.trans v.symm)
  have k94:T 3 1→T 51 1→False:=fun u v=>e12 (u.trans v.symm)
  have k95:T 3 2→T 51 2→False:=fun u v=>e12 (u.trans v.symm)
  have k96:T 4 2→T 21 2→False:=fun u v=>e13 (u.trans v.symm)
  have k97:T 4 1→T 24 1→False:=fun u v=>e14 (u.trans v.symm)
  have k98:T 4 0→T 29 0→False:=fun u v=>e15 (u.trans v.symm)
  have k99:T 5 0→T 13 0→False:=fun u v=>e16 (u.trans v.symm)
  have k100:T 5 1→T 13 1→False:=fun u v=>e16 (u.trans v.symm)
  have k101:T 5 2→T 13 2→False:=fun u v=>e16 (u.trans v.symm)
  have k102:T 5 0→T 37 0→False:=fun u v=>e17 (u.trans v.symm)
  have k103:T 5 1→T 37 1→False:=fun u v=>e17 (u.trans v.symm)
  have k104:T 5 2→T 37 2→False:=fun u v=>e17 (u.trans v.symm)
  have k105:T 5 0→T 40 0→False:=fun u v=>e18 (u.trans v.symm)
  have k106:T 5 1→T 40 1→False:=fun u v=>e18 (u.trans v.symm)
  have k107:T 5 2→T 40 2→False:=fun u v=>e18 (u.trans v.symm)
  have k108:T 6 0→T 19 0→False:=fun u v=>e19 (u.trans v.symm)
  have k109:T 6 1→T 19 1→False:=fun u v=>e19 (u.trans v.symm)
  have k110:T 6 2→T 19 2→False:=fun u v=>e19 (u.trans v.symm)
  have k111:T 6 0→T 20 0→False:=fun u v=>e20 (u.trans v.symm)
  have k112:T 6 1→T 20 1→False:=fun u v=>e20 (u.trans v.symm)
  have k113:T 6 2→T 20 2→False:=fun u v=>e20 (u.trans v.symm)
  have k114:T 6 1→T 29 1→False:=fun u v=>e21 (u.trans v.symm)
  have k115:T 6 2→T 29 2→False:=fun u v=>e21 (u.trans v.symm)
  have k116:T 6 0→T 45 0→False:=fun u v=>e22 (u.trans v.symm)
  have k117:T 6 1→T 45 1→False:=fun u v=>e22 (u.trans v.symm)
  have k118:T 6 2→T 45 2→False:=fun u v=>e22 (u.trans v.symm)
  have k119:T 7 0→T 15 0→False:=fun u v=>e23 (u.trans v.symm)
  have k120:T 7 1→T 15 1→False:=fun u v=>e23 (u.trans v.symm)
  have k121:T 7 2→T 15 2→False:=fun u v=>e23 (u.trans v.symm)
  have k122:T 7 0→T 39 0→False:=fun u v=>e24 (u.trans v.symm)
  have k123:T 7 1→T 39 1→False:=fun u v=>e24 (u.trans v.symm)
  have k124:T 7 2→T 39 2→False:=fun u v=>e24 (u.trans v.symm)
  have k125:T 7 0→T 41 0→False:=fun u v=>e25 (u.trans v.symm)
  have k126:T 7 1→T 41 1→False:=fun u v=>e25 (u.trans v.symm)
  have k127:T 7 2→T 41 2→False:=fun u v=>e25 (u.trans v.symm)
  have k128:T 7 1→T 43 1→False:=fun u v=>e26 (u.trans v.symm)
  have k129:T 7 2→T 43 2→False:=fun u v=>e26 (u.trans v.symm)
  have k130:T 8 0→T 10 0→False:=fun u v=>e27 (u.trans v.symm)
  have k131:T 8 1→T 10 1→False:=fun u v=>e27 (u.trans v.symm)
  have k132:T 8 2→T 10 2→False:=fun u v=>e27 (u.trans v.symm)
  have k133:T 8 0→T 42 0→False:=fun u v=>e28 (u.trans v.symm)
  have k134:T 8 1→T 42 1→False:=fun u v=>e28 (u.trans v.symm)
  have k135:T 8 2→T 42 2→False:=fun u v=>e28 (u.trans v.symm)
  have k136:T 8 0→T 45 0→False:=fun u v=>e29 (u.trans v.symm)
  have k137:T 8 1→T 45 1→False:=fun u v=>e29 (u.trans v.symm)
  have k138:T 8 2→T 45 2→False:=fun u v=>e29 (u.trans v.symm)
  have k139:T 8 0→T 46 0→False:=fun u v=>e30 (u.trans v.symm)
  have k140:T 8 1→T 46 1→False:=fun u v=>e30 (u.trans v.symm)
  have k141:T 8 2→T 46 2→False:=fun u v=>e30 (u.trans v.symm)
  have k142:T 10 0→T 25 0→False:=fun u v=>e34 (u.trans v.symm)
  have k143:T 10 1→T 25 1→False:=fun u v=>e34 (u.trans v.symm)
  have k144:T 10 2→T 25 2→False:=fun u v=>e34 (u.trans v.symm)
  have k145:T 10 0→T 47 0→False:=fun u v=>e35 (u.trans v.symm)
  have k146:T 10 1→T 47 1→False:=fun u v=>e35 (u.trans v.symm)
  have k147:T 10 2→T 47 2→False:=fun u v=>e35 (u.trans v.symm)
  have k148:T 10 0→T 52 0→False:=fun u v=>e36 (u.trans v.symm)
  have k149:T 10 1→T 52 1→False:=fun u v=>e36 (u.trans v.symm)
  have k150:T 10 2→T 52 2→False:=fun u v=>e36 (u.trans v.symm)
  have k151:T 11 0→T 14 0→False:=fun u v=>e37 (u.trans v.symm)
  have k152:T 11 1→T 14 1→False:=fun u v=>e37 (u.trans v.symm)
  have k153:T 11 2→T 14 2→False:=fun u v=>e37 (u.trans v.symm)
  have k154:T 11 0→T 16 0→False:=fun u v=>e38 (u.trans v.symm)
  have k155:T 11 1→T 16 1→False:=fun u v=>e38 (u.trans v.symm)
  have k156:T 11 2→T 16 2→False:=fun u v=>e38 (u.trans v.symm)
  have k157:T 11 0→T 26 0→False:=fun u v=>e39 (u.trans v.symm)
  have k158:T 11 1→T 26 1→False:=fun u v=>e39 (u.trans v.symm)
  have k159:T 11 2→T 26 2→False:=fun u v=>e39 (u.trans v.symm)
  have k160:T 11 1→T 44 1→False:=fun u v=>e40 (u.trans v.symm)
  have k161:T 11 2→T 44 2→False:=fun u v=>e40 (u.trans v.symm)
  have k162:T 12 0→T 37 0→False:=fun u v=>e41 (u.trans v.symm)
  have k163:T 12 1→T 37 1→False:=fun u v=>e41 (u.trans v.symm)
  have k164:T 12 2→T 37 2→False:=fun u v=>e41 (u.trans v.symm)
  have k165:T 12 1→T 38 1→False:=fun u v=>e42 (u.trans v.symm)
  have k166:T 12 2→T 38 2→False:=fun u v=>e42 (u.trans v.symm)
  have k167:T 12 0→T 51 0→False:=fun u v=>e43 (u.trans v.symm)
  have k168:T 12 1→T 51 1→False:=fun u v=>e43 (u.trans v.symm)
  have k169:T 12 2→T 51 2→False:=fun u v=>e43 (u.trans v.symm)
  have k170:T 13 0→T 33 0→False:=fun u v=>e44 (u.trans v.symm)
  have k171:T 13 1→T 33 1→False:=fun u v=>e44 (u.trans v.symm)
  have k172:T 13 2→T 33 2→False:=fun u v=>e44 (u.trans v.symm)
  have k173:T 13 1→T 50 1→False:=fun u v=>e45 (u.trans v.symm)
  have k174:T 13 2→T 50 2→False:=fun u v=>e45 (u.trans v.symm)
  have k175:T 14 0→T 20 0→False:=fun u v=>e46 (u.trans v.symm)
  have k176:T 14 1→T 20 1→False:=fun u v=>e46 (u.trans v.symm)
  have k177:T 14 2→T 20 2→False:=fun u v=>e46 (u.trans v.symm)
  have k178:T 14 0→T 25 0→False:=fun u v=>e47 (u.trans v.symm)
  have k179:T 14 1→T 25 1→False:=fun u v=>e47 (u.trans v.symm)
  have k180:T 14 2→T 25 2→False:=fun u v=>e47 (u.trans v.symm)
  have k181:T 14 0→T 52 0→False:=fun u v=>e48 (u.trans v.symm)
  have k182:T 14 1→T 52 1→False:=fun u v=>e48 (u.trans v.symm)
  have k183:T 14 2→T 52 2→False:=fun u v=>e48 (u.trans v.symm)
  have k184:T 15 0→T 33 0→False:=fun u v=>e49 (u.trans v.symm)
  have k185:T 15 1→T 33 1→False:=fun u v=>e49 (u.trans v.symm)
  have k186:T 15 2→T 33 2→False:=fun u v=>e49 (u.trans v.symm)
  have k187:T 15 0→T 48 0→False:=fun u v=>e50 (u.trans v.symm)
  have k188:T 15 1→T 48 1→False:=fun u v=>e50 (u.trans v.symm)
  have k189:T 15 2→T 48 2→False:=fun u v=>e50 (u.trans v.symm)
  have k190:T 15 0→T 51 0→False:=fun u v=>e51 (u.trans v.symm)
  have k191:T 15 1→T 51 1→False:=fun u v=>e51 (u.trans v.symm)
  have k192:T 15 2→T 51 2→False:=fun u v=>e51 (u.trans v.symm)
  have k193:T 16 0→T 20 0→False:=fun u v=>e52 (u.trans v.symm)
  have k194:T 16 1→T 20 1→False:=fun u v=>e52 (u.trans v.symm)
  have k195:T 16 2→T 20 2→False:=fun u v=>e52 (u.trans v.symm)
  have k196:T 16 0→T 42 0→False:=fun u v=>e53 (u.trans v.symm)
  have k197:T 16 1→T 42 1→False:=fun u v=>e53 (u.trans v.symm)
  have k198:T 16 2→T 42 2→False:=fun u v=>e53 (u.trans v.symm)
  have k199:T 16 0→T 45 0→False:=fun u v=>e54 (u.trans v.symm)
  have k200:T 16 1→T 45 1→False:=fun u v=>e54 (u.trans v.symm)
  have k201:T 16 2→T 45 2→False:=fun u v=>e54 (u.trans v.symm)
  have k202:T 17 0→T 21 0→False:=fun u v=>e55 (u.trans v.symm)
  have k203:T 17 0→T 34 0→False:=fun u v=>e57 (u.trans v.symm)
  have k204:T 17 0→T 43 0→False:=fun u v=>e58 (u.trans v.symm)
  have k205:T 17 0→T 50 0→False:=fun u v=>e59 (u.trans v.symm)
  have k206:T 18 0→T 27 0→False:=fun u v=>e60 (u.trans v.symm)
  have k207:T 18 2→T 27 2→False:=fun u v=>e60 (u.trans v.symm)
  have k208:T 18 0→T 28 0→False:=fun u v=>e61 (u.trans v.symm)
  have k209:T 18 1→T 28 1→False:=fun u v=>e61 (u.trans v.symm)
  have k210:T 18 2→T 28 2→False:=fun u v=>e61 (u.trans v.symm)
  have k211:T 18 0→T 30 0→False:=fun u v=>e62 (u.trans v.symm)
  have k212:T 18 2→T 30 2→False:=fun u v=>e62 (u.trans v.symm)
  have k213:T 19 0→T 23 0→False:=fun u v=>e63 (u.trans v.symm)
  have k214:T 19 2→T 23 2→False:=fun u v=>e63 (u.trans v.symm)
  have k215:T 19 0→T 28 0→False:=fun u v=>e64 (u.trans v.symm)
  have k216:T 19 1→T 28 1→False:=fun u v=>e64 (u.trans v.symm)
  have k217:T 19 2→T 28 2→False:=fun u v=>e64 (u.trans v.symm)
  have k218:T 19 0→T 30 0→False:=fun u v=>e65 (u.trans v.symm)
  have k219:T 19 2→T 30 2→False:=fun u v=>e65 (u.trans v.symm)
  have k220:T 20 0→T 28 0→False:=fun u v=>e66 (u.trans v.symm)
  have k221:T 20 1→T 28 1→False:=fun u v=>e66 (u.trans v.symm)
  have k222:T 20 2→T 28 2→False:=fun u v=>e66 (u.trans v.symm)
  have k223:T 21 1→T 25 1→False:=fun u v=>e67 (u.trans v.symm)
  have k224:T 21 2→T 25 2→False:=fun u v=>e67 (u.trans v.symm)
  have k225:T 21 1→T 47 1→False:=fun u v=>e68 (u.trans v.symm)
  have k226:T 21 2→T 47 2→False:=fun u v=>e68 (u.trans v.symm)
  have k227:T 22 1→T 24 1→False:=fun u v=>e69 (u.trans v.symm)
  have k228:T 22 0→T 26 0→False:=fun u v=>e70 (u.trans v.symm)
  have k229:T 22 2→T 26 2→False:=fun u v=>e70 (u.trans v.symm)
  have k230:T 22 0→T 44 0→False:=fun u v=>e71 (u.trans v.symm)
  have k231:T 22 2→T 44 2→False:=fun u v=>e71 (u.trans v.symm)
  have k232:T 23 1→T 24 1→False:=fun u v=>e72 (u.trans v.symm)
  have k233:T 23 0→T 29 0→False:=fun u v=>e73 (u.trans v.symm)
  have k234:T 23 2→T 29 2→False:=fun u v=>e73 (u.trans v.symm)
  have k235:T 24 1→T 27 1→False:=fun u v=>e74 (u.trans v.symm)
  have k236:T 24 1→T 30 1→False:=fun u v=>e75 (u.trans v.symm)
  have k237:T 24 1→T 36 1→False:=fun u v=>e76 (u.trans v.symm)
  have k238:T 25 1→T 44 1→False:=fun u v=>e77 (u.trans v.symm)
  have k239:T 25 2→T 44 2→False:=fun u v=>e77 (u.trans v.symm)
  have k240:T 25 0→T 46 0→False:=fun u v=>e78 (u.trans v.symm)
  have k241:T 25 1→T 46 1→False:=fun u v=>e78 (u.trans v.symm)
  have k242:T 25 2→T 46 2→False:=fun u v=>e78 (u.trans v.symm)
  have k243:T 26 0→T 36 0→False:=fun u v=>e79 (u.trans v.symm)
  have k244:T 26 2→T 36 2→False:=fun u v=>e79 (u.trans v.symm)
  have k245:T 26 0→T 42 0→False:=fun u v=>e80 (u.trans v.symm)
  have k246:T 26 1→T 42 1→False:=fun u v=>e80 (u.trans v.symm)
  have k247:T 26 2→T 42 2→False:=fun u v=>e80 (u.trans v.symm)
  have k248:T 27 0→T 31 0→False:=fun u v=>e81 (u.trans v.symm)
  have k249:T 27 2→T 31 2→False:=fun u v=>e81 (u.trans v.symm)
  have k250:T 28 0→T 52 0→False:=fun u v=>e83 (u.trans v.symm)
  have k251:T 28 1→T 52 1→False:=fun u v=>e83 (u.trans v.symm)
  have k252:T 28 2→T 52 2→False:=fun u v=>e83 (u.trans v.symm)
  have k253:T 29 0→T 47 0→False:=fun u v=>e84 (u.trans v.symm)
  have k254:T 29 1→T 47 1→False:=fun u v=>e84 (u.trans v.symm)
  have k255:T 29 2→T 47 2→False:=fun u v=>e84 (u.trans v.symm)
  have k256:T 31 0→T 36 0→False:=fun u v=>e85 (u.trans v.symm)
  have k257:T 31 2→T 36 2→False:=fun u v=>e85 (u.trans v.symm)
  have k258:T 31 0→T 42 0→False:=fun u v=>e86 (u.trans v.symm)
  have k259:T 31 1→T 42 1→False:=fun u v=>e86 (u.trans v.symm)
  have k260:T 31 2→T 42 2→False:=fun u v=>e86 (u.trans v.symm)
  have k261:T 32 0→T 39 0→False:=fun u v=>e87 (u.trans v.symm)
  have k262:T 32 1→T 39 1→False:=fun u v=>e87 (u.trans v.symm)
  have k263:T 32 2→T 39 2→False:=fun u v=>e87 (u.trans v.symm)
  have k264:T 32 0→T 43 0→False:=fun u v=>e88 (u.trans v.symm)
  have k265:T 32 1→T 43 1→False:=fun u v=>e88 (u.trans v.symm)
  have k266:T 32 2→T 43 2→False:=fun u v=>e88 (u.trans v.symm)
  have k267:T 32 1→T 50 1→False:=fun u v=>e89 (u.trans v.symm)
  have k268:T 32 2→T 50 2→False:=fun u v=>e89 (u.trans v.symm)
  have k269:T 33 0→T 40 0→False:=fun u v=>e90 (u.trans v.symm)
  have k270:T 33 1→T 40 1→False:=fun u v=>e90 (u.trans v.symm)
  have k271:T 33 2→T 40 2→False:=fun u v=>e90 (u.trans v.symm)
  have k272:T 34 1→T 35 1→False:=fun u v=>e91 (u.trans v.symm)
  have k273:T 34 2→T 35 2→False:=fun u v=>e91 (u.trans v.symm)
  have k274:T 34 1→T 48 1→False:=fun u v=>e92 (u.trans v.symm)
  have k275:T 34 2→T 48 2→False:=fun u v=>e92 (u.trans v.symm)
  have k276:T 34 1→T 49 1→False:=fun u v=>e93 (u.trans v.symm)
  have k277:T 34 2→T 49 2→False:=fun u v=>e93 (u.trans v.symm)
  have k278:T 35 0→T 37 0→False:=fun u v=>e94 (u.trans v.symm)
  have k279:T 35 1→T 38 1→False:=fun u v=>e95 (u.trans v.symm)
  have k280:T 35 2→T 38 2→False:=fun u v=>e95 (u.trans v.symm)
  have k281:T 37 1→T 39 1→False:=fun u v=>e96 (u.trans v.symm)
  have k282:T 37 2→T 39 2→False:=fun u v=>e96 (u.trans v.symm)
  have k283:T 37 0→T 41 0→False:=fun u v=>e97 (u.trans v.symm)
  have k284:T 37 1→T 41 1→False:=fun u v=>e97 (u.trans v.symm)
  have k285:T 37 2→T 41 2→False:=fun u v=>e97 (u.trans v.symm)
  have k286:T 37 0→T 49 0→False:=fun u v=>e98 (u.trans v.symm)
  have k287:T 37 1→T 49 1→False:=fun u v=>e98 (u.trans v.symm)
  have k288:T 37 2→T 49 2→False:=fun u v=>e98 (u.trans v.symm)
  have k289:T 38 0→T 44 0→False:=fun u v=>e99 (u.trans v.symm)
  have k290:T 40 0→T 48 0→False:=fun u v=>e100 (u.trans v.symm)
  have k291:T 40 1→T 48 1→False:=fun u v=>e100 (u.trans v.symm)
  have k292:T 40 2→T 48 2→False:=fun u v=>e100 (u.trans v.symm)
  have k293:T 40 0→T 49 0→False:=fun u v=>e101 (u.trans v.symm)
  have k294:T 40 1→T 49 1→False:=fun u v=>e101 (u.trans v.symm)
  have k295:T 40 2→T 49 2→False:=fun u v=>e101 (u.trans v.symm)
  have k296:T 41 0→T 51 0→False:=fun u v=>e102 (u.trans v.symm)
  have k297:T 41 1→T 51 1→False:=fun u v=>e102 (u.trans v.symm)
  have k298:T 41 2→T 51 2→False:=fun u v=>e102 (u.trans v.symm)
  have k299:T 43 1→T 48 1→False:=fun u v=>e103 (u.trans v.symm)
  have k300:T 43 2→T 48 2→False:=fun u v=>e103 (u.trans v.symm)
  have k301:T 45 0→T 47 0→False:=fun u v=>e104 (u.trans v.symm)
  have k302:T 45 1→T 47 1→False:=fun u v=>e104 (u.trans v.symm)
  have k303:T 45 2→T 47 2→False:=fun u v=>e104 (u.trans v.symm)
  have k304:F 17 0→False:=fun h=>h hu0
  have k305:F 24 1→False:=fun h=>h hv0
  have k306:T 21 0→False:=fun a0=>let u0:=fun f=>k202 f a0;k304 u0
  have k307:T 34 0→False:=fun a0=>let u0:=fun f=>k203 f a0;k304 u0
  have k308:T 43 0→False:=fun a0=>let u0:=fun f=>k204 f a0;k304 u0
  have k309:T 50 0→False:=fun a0=>let u0:=fun f=>k205 f a0;k304 u0
  have k310:T 4 1→False:=fun a0=>let u0:=fun f=>k97 a0 f;k305 u0
  have k311:T 22 1→False:=fun a0=>let u0:=fun f=>k227 a0 f;k305 u0
  have k312:T 23 1→False:=fun a0=>let u0:=fun f=>k232 a0 f;k305 u0
  have k313:T 27 1→False:=fun a0=>let u0:=fun f=>k235 f a0;k305 u0
  have k314:T 30 1→False:=fun a0=>let u0:=fun f=>k236 f a0;k305 u0
  have k315:T 36 1→False:=fun a0=>let u0:=fun f=>k237 f a0;k305 u0
  have k316:T 44 2→T 45 1→F 25 1→T 52 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k85 f a3;let u1:=fun f=>k117 f a1;let u2:=fun f=>k161 f a0;let u3:=fun f=>k183 f a3;let u4:=fun f=>k200 f a1;let u5:=fun f=>k231 f a0;let u6:=fun f=>k239 f a0;let u7:=fun f=>k252 f a3;let u8:=fun f=>k311 f;let u9:=fun f=>k313 f;let u10:=fun f=>k314 f;let u11:=fun f=>k315 f;let u12:=dne (fun f=>k30 f u8 u5);let u13:=dne (fun f=>k32 f a2 u6);let u14:=fun f=>k178 f u13;let u15:=fun f=>k228 u12 f;let u16:=dne (fun f=>k18 u14 f u3);let u17:=fun f=>k152 f u16;let u18:=fun f=>k176 u16 f;let u19:=dne (fun f=>k12 f u17 u2);let u20:=fun f=>k154 u19 f;let u21:=dne (fun f=>k22 u20 u4 f);let u22:=fun f=>k195 u21 f;let u23:=fun f=>k198 u21 f;let u24:=dne (fun f=>k26 f u18 u22);let u25:=fun f=>k111 f u24;let u26:=fun f=>k220 u24 f;let u27:=dne (fun f=>k6 u25 u1 f);let u28:=dne (fun f=>k37 u26 f u7);let u29:=fun f=>k110 u27 f;let u30:=fun f=>k209 f u28;let u31:=fun f=>k216 f u28;let u32:=dne (fun f=>k24 f u31 u29);let u33:=fun f=>k218 u32 f;let u34:=dne (fun f=>k39 u33 u10 f);let u35:=fun f=>k212 f u34;let u36:=dne (fun f=>k23 f u30 u35);let u37:=fun f=>k77 f u36;let u38:=fun f=>k206 u36 f;let u39:=dne (fun f=>k1 u37 f u0);let u40:=dne (fun f=>k36 u38 u9 f);let u41:=fun f=>k81 u39 f;let u42:=fun f=>k249 u40 f;let u43:=dne (fun f=>k40 f u41 u42);let u44:=fun f=>k256 u43 f;let u45:=fun f=>k258 u43 f;let u46:=dne (fun f=>k46 u44 u11 f);let u47:=dne (fun f=>k52 u45 f u23);let u48:=fun f=>k244 f u46;let u49:=fun f=>k246 f u47;k34 u15 u49 u48
  have k317:T 36 2→T 42 1→T 45 1→T 52 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k85 f a3;let u1:=fun f=>k117 f a2;let u2:=fun f=>k183 f a3;let u3:=fun f=>k197 f a1;let u4:=fun f=>k244 f a0;let u5:=fun f=>k246 f a1;let u6:=fun f=>k252 f a3;let u7:=fun f=>k257 f a0;let u8:=fun f=>k259 f a1;let u9:=fun f=>k313 f;let u10:=fun f=>k314 f;let u11:=dne (fun f=>k34 f u5 u4);let u12:=dne (fun f=>k40 f u8 u7);let u13:=fun f=>k80 f u12;let u14:=fun f=>k157 f u11;let u15:=fun f=>k248 f u12;let u16:=dne (fun f=>k1 u13 f u0);let u17:=dne (fun f=>k36 u15 u9 f);let u18:=fun f=>k78 u16 f;let u19:=fun f=>k207 f u17;let u20:=dne (fun f=>k23 f u18 u19);let u21:=fun f=>k208 u20 f;let u22:=fun f=>k211 u20 f;let u23:=dne (fun f=>k37 u21 f u6);let u24:=dne (fun f=>k39 u22 u10 f);let u25:=fun f=>k216 f u23;let u26:=fun f=>k219 f u24;let u27:=fun f=>k221 f u23;let u28:=dne (fun f=>k24 f u25 u26);let u29:=fun f=>k108 f u28;let u30:=dne (fun f=>k6 u29 u1 f);let u31:=fun f=>k113 u30 f;let u32:=dne (fun f=>k26 f u27 u31);let u33:=fun f=>k175 f u32;let u34:=fun f=>k193 f u32;let u35:=dne (fun f=>k18 u33 f u2);let u36:=dne (fun f=>k22 u34 u3 f);let u37:=fun f=>k152 f u35;let u38:=fun f=>k156 f u36;k12 u14 u37 u38
  have k318:T 42 1→F 44 2→T 45 1→T 52 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k117 f a2;let u1:=fun f=>k183 f a3;let u2:=fun f=>k197 f a0;let u3:=fun f=>k246 f a0;let u4:=fun f=>k252 f a3;let u5:=fun f=>k259 f a0;let u6:=fun f=>k311 f;let u7:=fun f=>k313 f;let u8:=fun f=>k314 f;let u9:=fun f=>k315 f;let u10:=fun f=>k317 f a0 a2 a3;let u11:=dne (fun f=>k46 f u9 u10);let u12:=fun f=>k243 f u11;let u13:=fun f=>k256 f u11;let u14:=dne (fun f=>k34 u12 u3 f);let u15:=dne (fun f=>k40 u13 u5 f);let u16:=fun f=>k159 f u14;let u17:=fun f=>k229 f u14;let u18:=fun f=>k249 f u15;let u19:=dne (fun f=>k30 f u6 u17);let u20:=dne (fun f=>k36 f u7 u18);let u21:=fun f=>k206 f u20;let u22:=fun f=>k230 u19 f;let u23:=dne (fun f=>k55 u22 f a1);let u24:=fun f=>k160 f u23;let u25:=dne (fun f=>k12 f u24 u16);let u26:=fun f=>k151 u25 f;let u27:=fun f=>k154 u25 f;let u28:=dne (fun f=>k18 u26 f u1);let u29:=dne (fun f=>k22 u27 u2 f);let u30:=fun f=>k176 u28 f;let u31:=fun f=>k195 u29 f;let u32:=dne (fun f=>k26 f u30 u31);let u33:=fun f=>k111 f u32;let u34:=fun f=>k220 u32 f;let u35:=dne (fun f=>k6 u33 u0 f);let u36:=dne (fun f=>k37 u34 f u4);let u37:=fun f=>k110 u35 f;let u38:=fun f=>k209 f u36;let u39:=fun f=>k216 f u36;let u40:=dne (fun f=>k23 u21 u38 f);let u41:=dne (fun f=>k24 f u39 u37);let u42:=fun f=>k212 u40 f;let u43:=fun f=>k218 u41 f;k39 u43 u8 u42
  have k319:T 28 1→F 19 0→F 20 2→F 6 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k216 f a0;let u1:=fun f=>k221 f a0;let u2:=dne (fun f=>k24 a1 u0 f);let u3:=dne (fun f=>k26 f u1 a2);let u4:=fun f=>k110 f u2;let u5:=fun f=>k111 f u3;k6 u5 a3 u4
  have k320:T 11 1→F 26 0→F 44 2→False:=fun a0 a1 a2=>let u0:=fun f=>k158 a0 f;let u1:=fun f=>k160 a0 f;let u2:=fun f=>k311 f;let u3:=dne (fun f=>k34 a1 u0 f);let u4:=dne (fun f=>k55 f u1 a2);let u5:=fun f=>k229 f u3;let u6:=fun f=>k230 f u4;k30 u6 u2 u5
  have k321:T 42 0→F 44 2→F 16 1→F 6 1→T 52 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k85 f a4;let u1:=fun f=>k183 f a4;let u2:=fun f=>k196 f a0;let u3:=fun f=>k245 f a0;let u4:=fun f=>k252 f a4;let u5:=fun f=>k258 f a0;let u6:=fun f=>k313 f;let u7:=fun f=>k314 f;let u8:=fun f=>k320 f u3 a1;let u9:=dne (fun f=>k22 u2 a2 f);let u10:=fun f=>k156 f u9;let u11:=fun f=>k195 u9 f;let u12:=dne (fun f=>k12 f u8 u10);let u13:=fun f=>k151 u12 f;let u14:=dne (fun f=>k18 u13 f u1);let u15:=fun f=>k176 u14 f;let u16:=dne (fun f=>k26 f u15 u11);let u17:=fun f=>k220 u16 f;let u18:=dne (fun f=>k37 u17 f u4);let u19:=fun f=>k209 f u18;let u20:=dne (fun f=>k319 u18 f u11 a3);let u21:=fun f=>k218 u20 f;let u22:=dne (fun f=>k39 u21 u7 f);let u23:=fun f=>k212 f u22;let u24:=dne (fun f=>k23 f u19 u23);let u25:=fun f=>k77 f u24;let u26:=fun f=>k206 u24 f;let u27:=dne (fun f=>k1 u25 f u0);let u28:=dne (fun f=>k36 u26 u6 f);let u29:=fun f=>k81 u27 f;let u30:=fun f=>k249 u28 f;k40 u5 u29 u30
  have k322:T 45 1→F 8 1→F 25 1→T 52 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k85 f a3;let u1:=fun f=>k117 f a0;let u2:=fun f=>k200 f a0;let u3:=fun f=>k252 f a3;let u4:=fun f=>k313 f;let u5:=fun f=>k314 f;let u6:=fun f=>k316 f a0 a2 a3;let u7:=fun f=>k318 f u6 a0 a3;let u8:=fun f=>k321 f u6 u2 u1 a3;let u9:=dne (fun f=>k52 u8 u7 f);let u10:=fun f=>k135 f u9;let u11:=fun f=>k198 f u9;let u12:=fun f=>k260 f u9;let u13:=dne (fun f=>k9 f a1 u10);let u14:=dne (fun f=>k22 f u2 u11);let u15:=fun f=>k74 f u13;let u16:=fun f=>k193 u14 f;let u17:=dne (fun f=>k1 u15 f u0);let u18:=fun f=>k78 u17 f;let u19:=fun f=>k81 u17 f;let u20:=dne (fun f=>k40 f u19 u12);let u21:=fun f=>k248 f u20;let u22:=dne (fun f=>k36 u21 u4 f);let u23:=fun f=>k207 f u22;let u24:=dne (fun f=>k23 f u18 u23);let u25:=fun f=>k208 u24 f;let u26:=fun f=>k211 u24 f;let u27:=dne (fun f=>k37 u25 f u3);let u28:=dne (fun f=>k39 u26 u5 f);let u29:=fun f=>k216 f u27;let u30:=fun f=>k219 f u28;let u31:=fun f=>k221 f u27;let u32:=dne (fun f=>k24 f u29 u30);let u33:=dne (fun f=>k26 u16 u31 f);let u34:=fun f=>k108 f u32;let u35:=fun f=>k113 f u33;k6 u34 u1 u35
  have k323:T 28 1→F 18 2→F 20 2→F 11 2→F 31 1→F 26 1→F 14 2→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k209 f a0;let u1:=fun f=>k221 f a0;let u2:=fun f=>k313 f;let u3:=fun f=>k315 f;let u4:=dne (fun f=>k23 f u0 a1);let u5:=dne (fun f=>k26 f u1 a2);let u6:=fun f=>k175 f u5;let u7:=fun f=>k206 u4 f;let u8:=dne (fun f=>k18 u6 f a6);let u9:=dne (fun f=>k36 u7 u2 f);let u10:=fun f=>k152 f u8;let u11:=fun f=>k249 u9 f;let u12:=dne (fun f=>k12 f u10 a3);let u13:=dne (fun f=>k40 f a4 u11);let u14:=fun f=>k157 u12 f;let u15:=fun f=>k256 u13 f;let u16:=dne (fun f=>k34 u14 a5 f);let u17:=dne (fun f=>k46 u15 u3 f);k244 u16 u17
  have k324:F 18 2→F 20 2→F 11 2→F 31 1→F 26 1→F 44 2→T 52 2→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k85 f a6;let u1:=fun f=>k183 f a6;let u2:=fun f=>k252 f a6;let u3:=fun f=>k315 f;let u4:=fun f=>k323 f a0 a1 a2 a3 a4 u1;let u5:=dne (fun f=>k37 f u4 u2);let u6:=fun f=>k208 f u5;let u7:=fun f=>k220 f u5;let u8:=dne (fun f=>k23 u6 f a0);let u9:=dne (fun f=>k26 u7 f a1);let u10:=fun f=>k78 f u8;let u11:=fun f=>k176 f u9;let u12:=dne (fun f=>k1 f u10 u0);let u13:=dne (fun f=>k18 f u11 u1);let u14:=fun f=>k80 u12 f;let u15:=fun f=>k151 f u13;let u16:=dne (fun f=>k12 u15 f a2);let u17:=dne (fun f=>k40 u14 a3 f);let u18:=fun f=>k257 u17 f;let u19:=dne (fun f=>k320 u16 f a5);let u20:=dne (fun f=>k46 f u3 u18);k243 u19 u20
  have k325:T 42 1→F 44 2→F 16 0→F 29 2→T 52 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k183 f a4;let u1:=fun f=>k197 f a0;let u2:=fun f=>k246 f a0;let u3:=fun f=>k252 f a4;let u4:=fun f=>k259 f a0;let u5:=fun f=>k312 f;let u6:=fun f=>k313 f;let u7:=fun f=>k314 f;let u8:=fun f=>k315 f;let u9:=dne (fun f=>k22 a2 u1 f);let u10:=fun f=>k156 f u9;let u11:=fun f=>k195 u9 f;let u12:=dne (fun f=>k324 f u11 u10 u4 u2 a1 a4);let u13:=fun f=>k207 u12 f;let u14:=fun f=>k212 u12 f;let u15:=dne (fun f=>k36 f u6 u13);let u16:=dne (fun f=>k39 f u7 u14);let u17:=fun f=>k218 f u16;let u18:=fun f=>k248 u15 f;let u19:=dne (fun f=>k40 u18 u4 f);let u20:=fun f=>k257 u19 f;let u21:=dne (fun f=>k46 f u8 u20);let u22:=fun f=>k243 f u21;let u23:=fun f=>k320 f u22 a1;let u24:=dne (fun f=>k12 f u23 u10);let u25:=fun f=>k151 u24 f;let u26:=dne (fun f=>k18 u25 f u0);let u27:=fun f=>k176 u26 f;let u28:=dne (fun f=>k26 f u27 u11);let u29:=fun f=>k220 u28 f;let u30:=dne (fun f=>k37 u29 f u3);let u31:=fun f=>k216 f u30;let u32:=dne (fun f=>k319 u30 u17 u11 f);let u33:=dne (fun f=>k24 u17 u31 f);let u34:=fun f=>k114 u32 f;let u35:=fun f=>k214 u33 f;let u36:=dne (fun f=>k31 f u5 u35);let u37:=dne (fun f=>k38 f u34 a3);k233 u36 u37
  have k326:T 18 0→F 31 0→F 2 2→False:=fun a0 a1 a2=>let u0:=fun f=>k77 f a0;let u1:=fun f=>k206 a0 f;let u2:=fun f=>k313 f;let u3:=dne (fun f=>k1 u0 f a2);let u4:=dne (fun f=>k36 u1 u2 f);let u5:=fun f=>k81 u3 f;let u6:=fun f=>k249 u4 f;k40 a1 u5 u6
  have k327:T 19 2→F 6 0→F 29 2→False:=fun a0 a1 a2=>let u0:=fun f=>k110 f a0;let u1:=fun f=>k214 a0 f;let u2:=fun f=>k312 f;let u3:=dne (fun f=>k6 a1 f u0);let u4:=dne (fun f=>k31 f u2 u1);let u5:=fun f=>k114 u3 f;let u6:=fun f=>k233 u4 f;k38 u6 u5 a2
  have k328:T 19 1→T 42 0→F 44 2→F 6 0→T 52 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k109 f a0;let u1:=fun f=>k216 a0 f;let u2:=fun f=>k252 f a4;let u3:=dne (fun f=>k321 a1 a2 f u0 a4);let u4:=dne (fun f=>k6 a3 u0 f);let u5:=dne (fun f=>k37 f u1 u2);let u6:=fun f=>k113 u4 f;let u7:=fun f=>k194 u3 f;let u8:=fun f=>k220 f u5;k26 u8 u7 u6
  have k329:F 44 2→F 42 2→F 16 0→F 6 0→F 29 2→T 52 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k85 f a5;let u1:=fun f=>k252 f a5;let u2:=fun f=>k314 f;let u3:=fun f=>k325 f a0 a2 a4 a5;let u4:=fun f=>k327 f a3 a4;let u5:=dne (fun f=>k52 f u3 a1);let u6:=fun f=>k258 f u5;let u7:=fun f=>k326 f u6 u0;let u8:=fun f=>k328 f u5 a0 a3 a5;let u9:=dne (fun f=>k24 f u8 u4);let u10:=fun f=>k215 u9 f;let u11:=fun f=>k218 u9 f;let u12:=dne (fun f=>k37 u10 f u1);let u13:=dne (fun f=>k39 u11 u2 f);let u14:=fun f=>k209 f u12;let u15:=fun f=>k212 f u13;k23 u7 u14 u15
  have k330:T 31 0→F 26 0→F 42 2→False:=fun a0 a1 a2=>let u0:=fun f=>k256 a0 f;let u1:=fun f=>k258 a0 f;let u2:=fun f=>k315 f;let u3:=dne (fun f=>k46 u0 u2 f);let u4:=dne (fun f=>k52 u1 f a2);let u5:=fun f=>k244 f u3;let u6:=fun f=>k246 f u4;k34 a1 u6 u5
  have k331:T 19 0→F 18 0→F 28 2→False:=fun a0 a1 a2=>let u0:=fun f=>k215 a0 f;let u1:=fun f=>k218 a0 f;let u2:=fun f=>k314 f;let u3:=dne (fun f=>k37 u0 f a2);let u4:=dne (fun f=>k39 u1 u2 f);let u5:=fun f=>k209 f u3;let u6:=fun f=>k212 f u4;k23 a1 u5 u6
  have k332:F 8 1→T 47 2→T 52 2→False:=fun a0 a1 a2=>let u0:=fun f=>k85 f a2;let u1:=fun f=>k183 f a2;let u2:=fun f=>k226 f a1;let u3:=fun f=>k252 f a2;let u4:=fun f=>k255 f a1;let u5:=fun f=>k303 f a1;let u6:=fun f=>k306 f;let u7:=fun f=>k311 f;let u8:=dne (fun f=>k29 u6 f u2);let u9:=fun f=>k223 u8 f;let u10:=fun f=>k322 f a0 u9 a2;let u11:=dne (fun f=>k56 f u10 u5);let u12:=fun f=>k116 f u11;let u13:=fun f=>k136 f u11;let u14:=fun f=>k199 f u11;let u15:=fun f=>k327 f u12 u4;let u16:=dne (fun f=>k9 u13 a0 f);let u17:=fun f=>k135 u16 f;let u18:=dne (fun f=>k329 f u17 u14 u12 u4 a2);let u19:=fun f=>k231 f u18;let u20:=fun f=>k239 f u18;let u21:=dne (fun f=>k30 f u7 u19);let u22:=dne (fun f=>k32 f u9 u20);let u23:=fun f=>k178 f u22;let u24:=fun f=>k228 u21 f;let u25:=fun f=>k330 f u24 u17;let u26:=dne (fun f=>k18 u23 f u1);let u27:=fun f=>k176 u26 f;let u28:=fun f=>k326 f u25 u0;let u29:=fun f=>k331 f u28 u3;let u30:=dne (fun f=>k24 u29 f u15);let u31:=fun f=>k109 f u30;let u32:=fun f=>k216 u30 f;let u33:=dne (fun f=>k6 u12 u31 f);let u34:=dne (fun f=>k37 f u32 u3);let u35:=fun f=>k113 u33 f;let u36:=fun f=>k220 f u34;k26 u36 u27 u35
  have k333:T 47 2→T 52 2→False:=fun a0 a1=>let u0:=fun f=>k85 f a1;let u1:=fun f=>k147 f a0;let u2:=fun f=>k226 f a0;let u3:=fun f=>k252 f a1;let u4:=fun f=>k255 f a0;let u5:=fun f=>k303 f a0;let u6:=fun f=>k306 f;let u7:=dne (fun f=>k332 f a0 a1);let u8:=dne (fun f=>k29 u6 f u2);let u9:=fun f=>k75 f u7;let u10:=fun f=>k131 u7 f;let u11:=fun f=>k137 u7 f;let u12:=fun f=>k223 u8 f;let u13:=dne (fun f=>k1 f u9 u0);let u14:=dne (fun f=>k11 f u10 u1);let u15:=dne (fun f=>k56 f u11 u5);let u16:=fun f=>k77 u13 f;let u17:=fun f=>k116 f u15;let u18:=fun f=>k142 u14 f;let u19:=fun f=>k199 f u15;let u20:=fun f=>k327 f u17 u4;let u21:=fun f=>k331 f u16 u3;let u22:=dne (fun f=>k24 u21 f u20);let u23:=dne (fun f=>k32 u18 u12 f);let u24:=fun f=>k109 f u22;let u25:=fun f=>k216 u22 f;let u26:=fun f=>k239 u23 f;let u27:=dne (fun f=>k329 u26 f u19 u17 u4 a1);let u28:=dne (fun f=>k6 u17 u24 f);let u29:=dne (fun f=>k37 f u25 u3);let u30:=fun f=>k113 u28 f;let u31:=fun f=>k198 f u27;let u32:=fun f=>k220 f u29;let u33:=dne (fun f=>k22 u19 f u31);let u34:=dne (fun f=>k26 u32 f u30);k194 u33 u34
  have k334:T 45 0→F 6 1→F 16 2→F 20 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k116 f a0;let u1:=fun f=>k199 f a0;let u2:=dne (fun f=>k6 u0 a1 f);let u3:=dne (fun f=>k22 u1 f a2);let u4:=fun f=>k113 u2 f;let u5:=fun f=>k194 u3 f;k26 a3 u5 u4
  have k335:T 45 1→F 8 2→T 52 2→False:=fun a0 a1 a2=>let u0:=fun f=>k137 f a0;let u1:=fun f=>k150 f a2;let u2:=dne (fun f=>k322 a0 u0 f a2);let u3:=dne (fun f=>k9 f u0 a1);let u4:=fun f=>k130 u3 f;let u5:=fun f=>k143 f u2;k11 u4 u5 u1
  have k336:T 37 0→F 38 0→F 35 1→F 12 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k162 f a0;let u1:=fun f=>k278 f a0;let u2:=dne (fun f=>k14 u0 f a3);let u3:=dne (fun f=>k45 u1 a2 f);let u4:=fun f=>k165 u2 f;let u5:=fun f=>k280 u3 f;k48 a1 u4 u5
  have k337:T 37 1→F 39 0→F 7 1→F 41 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k281 a0 f;let u1:=fun f=>k284 a0 f;let u2:=dne (fun f=>k49 a1 u0 f);let u3:=dne (fun f=>k51 f u1 a3);let u4:=fun f=>k124 f u2;let u5:=fun f=>k125 f u3;k8 u5 a2 u4
  have k338:T 25 1→F 26 2→F 44 0→F 14 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k179 f a0;let u1:=fun f=>k238 a0 f;let u2:=fun f=>k311 f;let u3:=dne (fun f=>k18 f u0 a3);let u4:=dne (fun f=>k55 a2 u1 f);let u5:=fun f=>k151 f u3;let u6:=fun f=>k161 f u4;let u7:=fun f=>k231 f u4;let u8:=dne (fun f=>k12 u5 f u6);let u9:=dne (fun f=>k30 f u2 u7);let u10:=fun f=>k158 u8 f;let u11:=fun f=>k228 u9 f;k34 u11 u10 a1
  have k339:T 2 1→F 31 2→F 18 0→False:=fun a0 a1 a2=>let u0:=fun f=>k78 a0 f;let u1:=fun f=>k81 a0 f;let u2:=fun f=>k313 f;let u3:=dne (fun f=>k23 a2 u0 f);let u4:=dne (fun f=>k40 f u1 a1);let u5:=fun f=>k207 u3 f;let u6:=fun f=>k248 f u4;k36 u6 u2 u5
  have k340:T 42 2→F 18 0→F 44 0→T 52 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k85 f a3;let u1:=fun f=>k135 f a0;let u2:=fun f=>k150 f a3;let u3:=fun f=>k183 f a3;let u4:=fun f=>k247 f a0;let u5:=fun f=>k260 f a0;let u6:=fun f=>k306 f;let u7:=fun f=>k333 f a3;let u8:=fun f=>k338 f u4 a2 u3;let u9:=fun f=>k339 f u5 a1;let u10:=dne (fun f=>k1 f u9 u0);let u11:=fun f=>k74 u10 f;let u12:=dne (fun f=>k9 u11 f u1);let u13:=fun f=>k131 u12 f;let u14:=dne (fun f=>k11 f u13 u2);let u15:=fun f=>k142 u14 f;let u16:=fun f=>k145 u14 f;let u17:=dne (fun f=>k32 u15 u8 f);let u18:=dne (fun f=>k60 u16 f u7);let u19:=fun f=>k224 f u17;let u20:=fun f=>k225 f u18;k29 u6 u20 u19
  have k341:T 10 0→F 25 1→F 47 2→False:=fun a0 a1 a2=>let u0:=fun f=>k142 a0 f;let u1:=fun f=>k145 a0 f;let u2:=fun f=>k306 f;let u3:=dne (fun f=>k32 u0 a1 f);let u4:=dne (fun f=>k60 u1 f a2);let u5:=fun f=>k224 f u3;let u6:=fun f=>k225 f u4;k29 u2 u6 u5
  have k342:F 25 1→F 8 0→T 52 2→False:=fun a0 a1 a2=>let u0:=fun f=>k150 f a2;let u1:=fun f=>k333 f a2;let u2:=fun f=>k341 f a0 u1;let u3:=dne (fun f=>k11 u2 f u0);let u4:=fun f=>k131 f u3;let u5:=fun f=>k146 u3 f;let u6:=fun f=>k322 f u4 a0 a2;let u7:=dne (fun f=>k9 a1 u4 f);let u8:=dne (fun f=>k60 f u5 u1);let u9:=fun f=>k138 u7 f;let u10:=fun f=>k301 f u8;k56 u10 u6 u9
  have k343:T 16 2→F 6 2→F 45 1→F 20 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k195 a0 f;let u1:=fun f=>k201 a0 f;let u2:=dne (fun f=>k26 a3 f u0);let u3:=dne (fun f=>k56 f a2 u1);let u4:=fun f=>k112 f u2;let u5:=fun f=>k116 f u3;k6 u5 u4 a1
  have k344:F 8 0→T 28 0→F 44 0→T 52 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k150 f a3;let u1:=fun f=>k183 f a3;let u2:=fun f=>k208 f a1;let u3:=fun f=>k220 f a1;let u4:=fun f=>k306 f;let u5:=fun f=>k310 f;let u6:=fun f=>k333 f a3;let u7:=fun f=>k340 f u2 a2 a3;let u8:=dne (fun f=>k342 f a0 a3);let u9:=fun f=>k143 f u8;let u10:=fun f=>k179 f u8;let u11:=fun f=>k223 f u8;let u12:=dne (fun f=>k338 u8 f a2 u1);let u13:=dne (fun f=>k11 f u9 u0);let u14:=dne (fun f=>k18 f u10 u1);let u15:=dne (fun f=>k29 u4 u11 f);let u16:=fun f=>k96 f u15;let u17:=fun f=>k145 u13 f;let u18:=fun f=>k151 f u14;let u19:=fun f=>k159 f u12;let u20:=dne (fun f=>k4 f u5 u16);let u21:=dne (fun f=>k12 u18 f u19);let u22:=dne (fun f=>k60 u17 f u6);let u23:=fun f=>k98 u20 f;let u24:=fun f=>k155 u21 f;let u25:=fun f=>k254 f u22;let u26:=fun f=>k302 f u22;let u27:=dne (fun f=>k38 u23 u25 f);let u28:=fun f=>k115 f u27;let u29:=fun f=>k343 f u28 u26 u3;let u30:=dne (fun f=>k22 f u24 u29);let u31:=fun f=>k196 u30 f;let u32:=fun f=>k199 u30 f;let u33:=dne (fun f=>k52 u31 f u7);let u34:=dne (fun f=>k56 u32 u26 f);let u35:=fun f=>k134 f u33;let u36:=fun f=>k138 f u34;k9 a0 u35 u36
  have k345:T 28 0→F 44 0→T 52 2→False:=fun a0 a1 a2=>let u0:=fun f=>k85 f a2;let u1:=fun f=>k150 f a2;let u2:=fun f=>k183 f a2;let u3:=fun f=>k208 f a0;let u4:=fun f=>k315 f;let u5:=fun f=>k340 f u3 a1 a2;let u6:=dne (fun f=>k344 f a0 a1 a2);let u7:=fun f=>k10 u6 f;let u8:=fun f=>k74 f u6;let u9:=fun f=>k130 u6 f;let u10:=fun f=>k133 u6 f;let u11:=fun f=>k136 u6 f;let u12:=fun f=>k335 f u7 a2;let u13:=dne (fun f=>k1 u8 f u0);let u14:=dne (fun f=>k11 u9 f u1);let u15:=dne (fun f=>k52 u10 f u5);let u16:=dne (fun f=>k56 u11 u12 f);let u17:=fun f=>k143 u14 f;let u18:=fun f=>k197 f u15;let u19:=fun f=>k201 f u16;let u20:=fun f=>k246 f u15;let u21:=dne (fun f=>k339 u13 f u3);let u22:=dne (fun f=>k22 f u18 u19);let u23:=fun f=>k154 f u22;let u24:=fun f=>k257 u21 f;let u25:=dne (fun f=>k46 f u4 u24);let u26:=fun f=>k243 f u25;let u27:=dne (fun f=>k34 u26 u20 f);let u28:=fun f=>k159 f u27;let u29:=dne (fun f=>k12 u23 f u28);let u30:=fun f=>k152 u29 f;let u31:=dne (fun f=>k320 u29 u26 f);let u32:=dne (fun f=>k18 f u30 u2);let u33:=fun f=>k178 u32 f;let u34:=fun f=>k239 f u31;k32 u33 u17 u34
  have k346:T 16 0→F 8 2→F 31 0→F 42 2→T 52 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k150 f a4;let u1:=fun f=>k154 f a0;let u2:=fun f=>k183 f a4;let u3:=fun f=>k196 a0 f;let u4:=fun f=>k315 f;let u5:=dne (fun f=>k52 u3 f a3);let u6:=fun f=>k134 f u5;let u7:=fun f=>k246 f u5;let u8:=fun f=>k259 f u5;let u9:=dne (fun f=>k9 f u6 a1);let u10:=dne (fun f=>k40 a2 u8 f);let u11:=fun f=>k130 u9 f;let u12:=fun f=>k257 u10 f;let u13:=dne (fun f=>k11 u11 f u0);let u14:=dne (fun f=>k46 f u4 u12);let u15:=fun f=>k143 u13 f;let u16:=fun f=>k243 f u14;let u17:=dne (fun f=>k34 u16 u7 f);let u18:=fun f=>k159 f u17;let u19:=dne (fun f=>k12 u1 f u18);let u20:=fun f=>k152 u19 f;let u21:=dne (fun f=>k320 u19 u16 f);let u22:=dne (fun f=>k18 f u20 u2);let u23:=fun f=>k178 u22 f;let u24:=fun f=>k239 f u21;k32 u23 u15 u24
  have k347:T 16 1→F 42 2→F 44 0→T 52 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k155 f a0;let u1:=fun f=>k183 f a3;let u2:=fun f=>k197 a0 f;let u3:=dne (fun f=>k52 f u2 a1);let u4:=fun f=>k133 f u3;let u5:=dne (fun f=>k342 f u4 a3);let u6:=fun f=>k179 f u5;let u7:=dne (fun f=>k338 u5 f a2 u1);let u8:=dne (fun f=>k18 f u6 u1);let u9:=fun f=>k151 f u8;let u10:=fun f=>k159 f u7;k12 u9 u0 u10
  have k348:T 16 2→F 45 0→F 19 0→T 28 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k195 a0 f;let u1:=fun f=>k201 a0 f;let u2:=dne (fun f=>k319 a3 a2 u0 f);let u3:=dne (fun f=>k56 a1 f u1);k117 u2 u3
  have k349:F 45 0→F 16 1→F 42 2→F 19 0→T 28 1→T 52 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k150 f a5;let u1:=fun f=>k209 f a4;let u2:=fun f=>k216 f a4;let u3:=fun f=>k313 f;let u4:=fun f=>k314 f;let u5:=fun f=>k333 f a5;let u6:=fun f=>k348 f a0 a3 a4;let u7:=dne (fun f=>k22 f a1 u6);let u8:=dne (fun f=>k24 a3 u2 f);let u9:=fun f=>k219 u8 f;let u10:=dne (fun f=>k39 f u4 u9);let u11:=fun f=>k211 f u10;let u12:=dne (fun f=>k23 u11 u1 f);let u13:=fun f=>k207 u12 f;let u14:=dne (fun f=>k36 f u3 u13);let u15:=fun f=>k248 u14 f;let u16:=dne (fun f=>k346 u7 f u15 a2 a5);let u17:=fun f=>k10 f u16;let u18:=fun f=>k138 u16 f;let u19:=dne (fun f=>k342 f u17 a5);let u20:=dne (fun f=>k56 a0 f u18);let u21:=fun f=>k143 f u19;let u22:=fun f=>k302 u20 f;let u23:=dne (fun f=>k11 f u21 u0);let u24:=dne (fun f=>k60 f u22 u5);k145 u23 u24
  have k350:F 19 0→F 44 0→T 52 2→False:=fun a0 a1 a2=>let u0:=fun f=>k183 f a2;let u1:=fun f=>k252 f a2;let u2:=fun f=>k314 f;let u3:=fun f=>k345 f a1 a2;let u4:=dne (fun f=>k37 u3 f u1);let u5:=fun f=>k216 f u4;let u6:=dne (fun f=>k24 a0 u5 f);let u7:=fun f=>k110 f u6;let u8:=fun f=>k219 u6 f;let u9:=dne (fun f=>k39 f u2 u8);let u10:=fun f=>k211 f u9;let u11:=fun f=>k340 f u10 a1 a2;let u12:=fun f=>k347 f u11 a1 a2;let u13:=dne (fun f=>k349 f u12 u11 a0 u4 a2);let u14:=fun f=>k57 u13 f;let u15:=fun f=>k136 f u13;let u16:=fun f=>k199 f u13;let u17:=dne (fun f=>k342 f u15 a2);let u18:=dne (fun f=>k22 u16 u12 f);let u19:=fun f=>k179 f u17;let u20:=dne (fun f=>k343 u18 u7 u14 f);let u21:=dne (fun f=>k18 f u19 u0);k175 u21 u20
  have k351:F 44 0→T 52 2→False:=fun a0 a1=>let u0:=fun f=>k85 f a1;let u1:=fun f=>k150 f a1;let u2:=fun f=>k183 f a1;let u3:=fun f=>k252 f a1;let u4:=fun f=>k312 f;let u5:=fun f=>k315 f;let u6:=fun f=>k333 f a1;let u7:=dne (fun f=>k350 f a0 a1);let u8:=fun f=>k108 f u7;let u9:=fun f=>k213 u7 f;let u10:=dne (fun f=>k331 u7 f u3);let u11:=dne (fun f=>k31 u9 u4 f);let u12:=fun f=>k77 f u10;let u13:=fun f=>k234 u11 f;let u14:=dne (fun f=>k326 u10 f u0);let u15:=dne (fun f=>k1 u12 f u0);let u16:=fun f=>k75 u15 f;let u17:=fun f=>k256 u14 f;let u18:=dne (fun f=>k46 u17 u5 f);let u19:=fun f=>k244 f u18;let u20:=fun f=>k338 f u19 a0 u2;let u21:=fun f=>k341 f u20 u6;let u22:=dne (fun f=>k342 u20 f a1);let u23:=dne (fun f=>k11 u21 f u1);let u24:=fun f=>k136 u22 f;let u25:=fun f=>k146 u23 f;let u26:=fun f=>k322 f u16 u20 a1;let u27:=dne (fun f=>k56 u24 u26 f);let u28:=dne (fun f=>k60 f u25 u6);let u29:=fun f=>k118 f u27;let u30:=fun f=>k253 f u28;let u31:=dne (fun f=>k6 u8 f u29);let u32:=dne (fun f=>k38 u30 f u13);k114 u31 u32
  have k352:T 18 0→F 19 0→F 28 2→False:=fun a0 a1 a2=>let u0:=fun f=>k208 a0 f;let u1:=fun f=>k211 a0 f;let u2:=fun f=>k314 f;let u3:=dne (fun f=>k37 u0 f a2);let u4:=dne (fun f=>k39 u1 u2 f);let u5:=fun f=>k216 f u3;let u6:=fun f=>k219 f u4;k24 a1 u5 u6
  have k353:T 43 1→T 37 1→F 32 2→F 41 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k128 f a0;let u1:=fun f=>k265 f a0;let u2:=dne (fun f=>k337 a1 f u0 a3);let u3:=dne (fun f=>k41 f u1 a2);k261 u3 u2
  have k354:T 49 2→F 32 2→T 51 2→F 38 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k169 f a2;let u1:=fun f=>k192 f a2;let u2:=fun f=>k277 f a0;let u3:=fun f=>k288 f a0;let u4:=fun f=>k298 f a2;let u5:=fun f=>k307 f;let u6:=fun f=>k308 f;let u7:=dne (fun f=>k44 u5 f u2);let u8:=fun f=>k272 u7 f;let u9:=fun f=>k274 u7 f;let u10:=fun f=>k336 f a3 u8 u0;let u11:=dne (fun f=>k47 u10 f u3);let u12:=fun f=>k284 u11 f;let u13:=fun f=>k353 f u11 a1 u4;let u14:=dne (fun f=>k51 f u12 u4);let u15:=dne (fun f=>k54 u6 u13 f);let u16:=fun f=>k125 f u14;let u17:=fun f=>k129 f u15;let u18:=fun f=>k300 u15 f;let u19:=dne (fun f=>k8 u16 f u17);let u20:=dne (fun f=>k61 f u9 u18);let u21:=fun f=>k120 u19 f;let u22:=fun f=>k187 f u20;k21 u22 u21 u1
  have k355:T 37 1→F 49 2→F 32 2→F 13 2→T 51 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k103 f a0;let u1:=fun f=>k192 f a4;let u2:=fun f=>k284 a0 f;let u3:=fun f=>k287 a0 f;let u4:=fun f=>k298 f a4;let u5:=fun f=>k308 f;let u6:=fun f=>k353 f a0 a2 u4;let u7:=dne (fun f=>k51 f u2 u4);let u8:=dne (fun f=>k54 u5 u6 f);let u9:=dne (fun f=>k62 f u3 a1);let u10:=fun f=>k125 f u7;let u11:=fun f=>k129 f u8;let u12:=fun f=>k293 f u9;let u13:=fun f=>k300 u8 f;let u14:=dne (fun f=>k8 u10 f u11);let u15:=fun f=>k120 u14 f;let u16:=dne (fun f=>k21 f u15 u1);let u17:=fun f=>k184 u16 f;let u18:=fun f=>k187 u16 f;let u19:=dne (fun f=>k61 u18 f u13);let u20:=fun f=>k291 f u19;let u21:=dne (fun f=>k50 u12 u20 f);let u22:=fun f=>k107 f u21;let u23:=fun f=>k271 f u21;let u24:=dne (fun f=>k5 f u0 u22);let u25:=dne (fun f=>k43 u17 f u23);let u26:=fun f=>k99 u24 f;let u27:=fun f=>k171 f u25;k15 u26 u27 a3
  have k356:T 15 1→F 48 2→F 40 1→F 5 0→F 13 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k185 a0 f;let u1:=fun f=>k188 a0 f;let u2:=dne (fun f=>k61 f u1 a1);let u3:=fun f=>k290 f u2;let u4:=dne (fun f=>k50 u3 a2 f);let u5:=fun f=>k107 f u4;let u6:=fun f=>k271 f u4;let u7:=dne (fun f=>k5 a3 f u5);let u8:=dne (fun f=>k43 f u0 u6);let u9:=fun f=>k100 u7 f;let u10:=fun f=>k170 f u8;k15 u10 u9 a4
  have k357:T 37 0→T 50 2→T 51 2→F 38 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k102 f a0;let u1:=fun f=>k169 f a2;let u2:=fun f=>k174 f a1;let u3:=fun f=>k192 f a2;let u4:=fun f=>k268 f a1;let u5:=fun f=>k283 a0 f;let u6:=fun f=>k286 a0 f;let u7:=fun f=>k298 f a2;let u8:=fun f=>k307 f;let u9:=fun f=>k308 f;let u10:=dne (fun f=>k336 a0 a3 f u1);let u11:=fun f=>k354 f u4 a2 a3;let u12:=dne (fun f=>k51 u5 f u7);let u13:=dne (fun f=>k62 u6 f u11);let u14:=fun f=>k126 f u12;let u15:=fun f=>k272 f u10;let u16:=fun f=>k294 f u13;let u17:=dne (fun f=>k44 u8 u15 f);let u18:=fun f=>k275 u17 f;let u19:=fun f=>k356 f u18 u16 u0 u2;let u20:=dne (fun f=>k21 f u19 u3);let u21:=fun f=>k119 f u20;let u22:=fun f=>k187 u20 f;let u23:=dne (fun f=>k8 u21 u14 f);let u24:=dne (fun f=>k61 u22 f u18);let u25:=fun f=>k129 u23 f;let u26:=fun f=>k299 f u24;k54 u9 u26 u25
  have k358:T 48 1→F 39 2→F 5 2→F 1 2→F 32 2→F 13 2→F 15 2→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k188 f a0;let u1:=fun f=>k291 f a0;let u2:=fun f=>k299 f a0;let u3:=fun f=>k308 f;let u4:=dne (fun f=>k21 f u0 a6);let u5:=dne (fun f=>k54 u3 u2 f);let u6:=fun f=>k119 f u4;let u7:=fun f=>k129 f u5;let u8:=fun f=>k184 u4 f;let u9:=dne (fun f=>k8 u6 f u7);let u10:=fun f=>k123 u9 f;let u11:=dne (fun f=>k49 f u10 a1);let u12:=fun f=>k261 f u11;let u13:=dne (fun f=>k41 u12 f a4);let u14:=fun f=>k70 f u13;let u15:=dne (fun f=>k0 f u14 a3);let u16:=fun f=>k66 u15 f;let u17:=dne (fun f=>k15 u16 f a5);let u18:=fun f=>k100 f u17;let u19:=fun f=>k171 u17 f;let u20:=dne (fun f=>k5 f u18 a2);let u21:=dne (fun f=>k43 u8 u19 f);let u22:=fun f=>k105 u20 f;let u23:=fun f=>k271 u21 f;k50 u22 u1 u23
  have k359:T 32 1→F 7 1→F 39 2→False:=fun a0 a1 a2=>let u0:=fun f=>k262 a0 f;let u1:=fun f=>k265 a0 f;let u2:=fun f=>k308 f;let u3:=dne (fun f=>k49 f u0 a2);let u4:=dne (fun f=>k54 u2 u1 f);let u5:=fun f=>k122 f u3;let u6:=fun f=>k129 f u4;k8 u5 a1 u6
  have k360:F 48 2→F 39 2→F 5 2→F 1 2→F 32 2→F 13 2→F 15 2→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k358 f a1 a2 a3 a4 a5 a6;let u1:=dne (fun f=>k61 f u0 a0);let u2:=fun f=>k187 f u1;let u3:=dne (fun f=>k21 u2 f a6);let u4:=fun f=>k120 f u3;let u5:=fun f=>k359 f u4 a1;let u6:=dne (fun f=>k41 f u5 a4);let u7:=fun f=>k69 f u6;let u8:=dne (fun f=>k0 u7 f a3);let u9:=fun f=>k67 u8 f;let u10:=dne (fun f=>k15 f u9 a5);let u11:=fun f=>k99 f u10;let u12:=dne (fun f=>k356 u3 a0 f u11 a5);let u13:=dne (fun f=>k5 u11 f a2);k106 u13 u12
  have k361:T 50 2→T 51 2→F 38 0→False:=fun a0 a1 a2=>let u0:=fun f=>k174 f a0;let u1:=fun f=>k192 f a1;let u2:=fun f=>k268 f a0;let u3:=fun f=>k307 f;let u4:=fun f=>k308 f;let u5:=fun f=>k354 f u2 a1 a2;let u6:=fun f=>k355 f u5 u2 u0 a1;let u7:=fun f=>k357 f a0 a1 a2;let u8:=dne (fun f=>k47 u7 u6 f);let u9:=fun f=>k73 f u8;let u10:=fun f=>k104 f u8;let u11:=fun f=>k282 u8 f;let u12:=dne (fun f=>k360 f u11 u10 u9 u2 u0 u1);let u13:=fun f=>k275 f u12;let u14:=fun f=>k292 f u12;let u15:=fun f=>k300 f u12;let u16:=dne (fun f=>k44 u3 f u13);let u17:=dne (fun f=>k54 u4 f u15);let u18:=fun f=>k265 f u17;let u19:=fun f=>k276 u16 f;let u20:=dne (fun f=>k41 f u18 u2);let u21:=dne (fun f=>k62 f u19 u5);let u22:=fun f=>k69 f u20;let u23:=fun f=>k293 f u21;let u24:=dne (fun f=>k0 u22 f u9);let u25:=dne (fun f=>k50 u23 f u14);let u26:=fun f=>k67 u24 f;let u27:=fun f=>k106 f u25;let u28:=dne (fun f=>k5 f u27 u10);let u29:=dne (fun f=>k15 f u26 u0);k99 u28 u29
  have k362:T 40 1→F 5 2→F 33 0→F 13 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k106 f a0;let u1:=fun f=>k270 f a0;let u2:=dne (fun f=>k5 f u0 a1);let u3:=dne (fun f=>k43 a2 u1 f);let u4:=fun f=>k99 u2 f;let u5:=fun f=>k172 f u3;k15 u4 a3 u5
  have k363:T 48 2→F 40 1→F 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k275 f a0;let u1:=fun f=>k292 f a0;let u2:=fun f=>k307 f;let u3:=dne (fun f=>k44 u2 f u0);let u4:=dne (fun f=>k50 f a1 u1);let u5:=fun f=>k276 u3 f;let u6:=fun f=>k293 u4 f;k62 u6 u5 a2
  have k364:F 32 2→F 48 2→F 39 2→F 5 2→F 1 2→F 33 0→F 32 1→F 15 2→False:=fun a0 a1 a2 a3 a4 a5 a6 a7=>let u0:=dne (fun f=>k41 f a6 a0);let u1:=fun f=>k261 u0 f;let u2:=fun f=>k264 u0 f;let u3:=dne (fun f=>k360 a1 a2 a3 a4 a0 f a7);let u4:=dne (fun f=>k49 u1 f a2);let u5:=fun f=>k123 f u4;let u6:=fun f=>k172 u3 f;let u7:=dne (fun f=>k43 a5 f u6);let u8:=fun f=>k185 f u7;let u9:=dne (fun f=>k21 f u8 a7);let u10:=fun f=>k119 f u9;let u11:=fun f=>k187 u9 f;let u12:=dne (fun f=>k8 u10 u5 f);let u13:=dne (fun f=>k61 u11 f a1);let u14:=fun f=>k129 u12 f;let u15:=fun f=>k299 f u13;k54 u2 u15 u14
  have k365:T 37 2→F 33 0→F 32 1→F 13 1→F 15 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k73 f a0;let u1:=fun f=>k104 f a0;let u2:=fun f=>k282 a0 f;let u3:=fun f=>k288 a0 f;let u4:=fun f=>k308 f;let u5:=fun f=>k362 f u1 a1 a3;let u6:=fun f=>k363 f u5 u3;let u7:=dne (fun f=>k364 f u6 u2 u1 u0 a1 a2 a4);let u8:=fun f=>k266 u7 f;let u9:=dne (fun f=>k54 u4 f u8);let u10:=fun f=>k299 u9 f;let u11:=dne (fun f=>k61 f u10 u6);let u12:=fun f=>k187 f u11;let u13:=fun f=>k290 f u11;let u14:=dne (fun f=>k21 u12 f a4);let u15:=dne (fun f=>k50 u13 u5 f);let u16:=fun f=>k185 u14 f;let u17:=fun f=>k271 f u15;k43 a1 u16 u17
  have k366:T 48 0→F 40 1→F 33 0→F 15 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k187 f a0;let u1:=fun f=>k290 f a0;let u2:=dne (fun f=>k21 u0 f a3);let u3:=dne (fun f=>k50 u1 a1 f);let u4:=fun f=>k185 u2 f;let u5:=fun f=>k271 f u3;k43 a2 u4 u5
  have k367:T 48 2→F 5 2→F 40 1→T 51 2→F 38 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k169 f a3;let u1:=fun f=>k275 f a0;let u2:=fun f=>k292 f a0;let u3:=fun f=>k307 f;let u4:=dne (fun f=>k363 a0 a2 f);let u5:=dne (fun f=>k44 u3 f u1);let u6:=dne (fun f=>k50 f a2 u2);let u7:=fun f=>k105 f u6;let u8:=fun f=>k272 u5 f;let u9:=fun f=>k288 f u4;let u10:=fun f=>k336 f a4 u8 u0;let u11:=dne (fun f=>k5 u7 f a1);let u12:=dne (fun f=>k47 u10 f u9);k103 u11 u12
  have k368:T 48 1→F 37 2→F 32 1→T 51 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k188 f a0;let u1:=fun f=>k192 f a3;let u2:=fun f=>k274 f a0;let u3:=fun f=>k298 f a3;let u4:=fun f=>k299 f a0;let u5:=fun f=>k307 f;let u6:=fun f=>k308 f;let u7:=dne (fun f=>k21 f u0 u1);let u8:=dne (fun f=>k44 u5 u2 f);let u9:=dne (fun f=>k54 u6 u4 f);let u10:=fun f=>k119 f u7;let u11:=fun f=>k129 f u9;let u12:=fun f=>k266 f u9;let u13:=fun f=>k277 u8 f;let u14:=dne (fun f=>k8 u10 f u11);let u15:=dne (fun f=>k41 f a2 u12);let u16:=fun f=>k69 f u15;let u17:=fun f=>k126 u14 f;let u18:=dne (fun f=>k51 f u17 u3);let u19:=fun f=>k283 f u18;let u20:=dne (fun f=>k47 u19 f a1);let u21:=fun f=>k72 f u20;let u22:=dne (fun f=>k355 u20 u13 u12 f a3);let u23:=dne (fun f=>k0 u16 u21 f);k68 u23 u22
  have k369:F 40 1→T 51 2→F 38 0→False:=fun a0 a1 a2=>let u0:=fun f=>k95 f a1;let u1:=fun f=>k169 f a1;let u2:=fun f=>k192 f a1;let u3:=fun f=>k307 f;let u4:=fun f=>k309 f;let u5:=fun f=>k361 f a1 a2;let u6:=dne (fun f=>k63 u4 f u5);let u7:=fun f=>k91 f u6;let u8:=fun f=>k173 f u6;let u9:=fun f=>k267 f u6;let u10:=dne (fun f=>k3 f u7 u0);let u11:=fun f=>k86 u10 f;let u12:=fun f=>k365 f u11 u9 u8 u2;let u13:=fun f=>k366 f a0 u11 u2;let u14:=fun f=>k368 f u12 u9 a1;let u15:=dne (fun f=>k61 u13 u14 f);let u16:=fun f=>k275 f u15;let u17:=dne (fun f=>k363 u15 a0 f);let u18:=dne (fun f=>k367 u15 f a0 a1 a2);let u19:=dne (fun f=>k44 u3 f u16);let u20:=fun f=>k101 u18 f;let u21:=fun f=>k272 u19 f;let u22:=fun f=>k336 f a2 u21 u1;let u23:=dne (fun f=>k354 u17 f a1 a2);let u24:=dne (fun f=>k15 f u8 u20);let u25:=dne (fun f=>k47 u22 f u12);let u26:=fun f=>k66 f u24;let u27:=fun f=>k71 f u23;let u28:=fun f=>k72 f u25;k0 u26 u28 u27
  have k370:T 48 2→T 51 2→F 38 0→False:=fun a0 a1 a2=>let u0:=fun f=>k95 f a1;let u1:=fun f=>k169 f a1;let u2:=fun f=>k189 f a0;let u3:=fun f=>k275 f a0;let u4:=fun f=>k298 f a1;let u5:=fun f=>k300 f a0;let u6:=fun f=>k307 f;let u7:=fun f=>k308 f;let u8:=fun f=>k309 f;let u9:=fun f=>k361 f a1 a2;let u10:=dne (fun f=>k369 f a1 a2);let u11:=dne (fun f=>k44 u6 f u3);let u12:=dne (fun f=>k54 u7 f u5);let u13:=dne (fun f=>k63 u8 f u9);let u14:=fun f=>k91 f u13;let u15:=fun f=>k173 f u13;let u16:=fun f=>k265 f u12;let u17:=fun f=>k272 u11 f;let u18:=fun f=>k336 f a2 u17 u1;let u19:=dne (fun f=>k3 f u14 u0);let u20:=fun f=>k86 u19 f;let u21:=dne (fun f=>k362 u10 f u20 u15);let u22:=fun f=>k365 f u20 u16 u15 u2;let u23:=dne (fun f=>k47 u18 f u22);let u24:=fun f=>k72 f u23;let u25:=fun f=>k101 u21 f;let u26:=dne (fun f=>k353 u12 u23 f u4);let u27:=dne (fun f=>k15 f u15 u25);let u28:=fun f=>k66 f u27;let u29:=fun f=>k71 f u26;k0 u28 u24 u29
  have k371:T 37 1→F 7 1→F 1 0→F 32 1→F 41 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k72 f a0;let u1:=dne (fun f=>k337 a0 f a1 a4);let u2:=dne (fun f=>k0 a2 u0 f);let u3:=fun f=>k71 u2 f;let u4:=fun f=>k261 f u1;k41 u4 a3 u3
  have k372:T 51 2→F 38 0→False:=fun a0 a1=>let u0:=fun f=>k95 f a0;let u1:=fun f=>k169 f a0;let u2:=fun f=>k192 f a0;let u3:=fun f=>k298 f a0;let u4:=fun f=>k307 f;let u5:=fun f=>k309 f;let u6:=fun f=>k361 f a0 a1;let u7:=dne (fun f=>k369 f a0 a1);let u8:=fun f=>k370 f a0 a1;let u9:=dne (fun f=>k63 u5 f u6);let u10:=fun f=>k91 f u9;let u11:=fun f=>k173 f u9;let u12:=fun f=>k267 f u9;let u13:=fun f=>k291 u7 f;let u14:=fun f=>k294 u7 f;let u15:=dne (fun f=>k3 f u10 u0);let u16:=dne (fun f=>k61 f u13 u8);let u17:=fun f=>k86 u15 f;let u18:=fun f=>k187 f u16;let u19:=dne (fun f=>k362 u7 f u17 u11);let u20:=fun f=>k365 f u17 u12 u11 u2;let u21:=dne (fun f=>k21 u18 f u2);let u22:=fun f=>k101 u19 f;let u23:=fun f=>k120 f u21;let u24:=dne (fun f=>k15 f u11 u22);let u25:=fun f=>k66 f u24;let u26:=fun f=>k371 f u23 u25 u12 u3;let u27:=dne (fun f=>k47 f u26 u20);let u28:=fun f=>k286 u27 f;let u29:=dne (fun f=>k336 u27 a1 f u1);let u30:=dne (fun f=>k62 u28 u14 f);let u31:=fun f=>k272 f u29;let u32:=fun f=>k277 f u30;k44 u4 u31 u32
  have k373:T 15 1→T 13 0→F 3 0→T 37 0→F 38 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k16 a1 f;let u1:=fun f=>k99 f a1;let u2:=fun f=>k170 a1 f;let u3:=fun f=>k185 a0 f;let u4:=fun f=>k286 a3 f;let u5:=fun f=>k307 f;let u6:=dne (fun f=>k43 u2 u3 f);let u7:=fun f=>k88 f u6;let u8:=dne (fun f=>k3 a2 f u7);let u9:=fun f=>k89 u8 f;let u10:=dne (fun f=>k48 a4 u9 f);let u11:=fun f=>k166 f u10;let u12:=dne (fun f=>k336 a3 a4 f u11);let u13:=fun f=>k272 f u12;let u14:=dne (fun f=>k44 u5 u13 f);let u15:=fun f=>k275 u14 f;let u16:=fun f=>k277 u14 f;let u17:=dne (fun f=>k356 a0 u15 f u1 u0);let u18:=dne (fun f=>k62 u4 f u16);k294 u17 u18
  have k374:T 13 0→T 51 0→T 37 0→F 38 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k93 f a1;let u1:=fun f=>k170 a0 f;let u2:=fun f=>k190 f a1;let u3:=fun f=>k278 f a2;let u4:=fun f=>k286 a2 f;let u5:=fun f=>k307 f;let u6:=fun f=>k373 f a0 u0 a2 a3;let u7:=dne (fun f=>k21 u2 u6 f);let u8:=fun f=>k186 u7 f;let u9:=fun f=>k189 u7 f;let u10:=dne (fun f=>k43 u1 f u8);let u11:=fun f=>k87 f u10;let u12:=fun f=>k270 u10 f;let u13:=dne (fun f=>k3 u0 u11 f);let u14:=fun f=>k90 u13 f;let u15:=dne (fun f=>k48 a3 f u14);let u16:=fun f=>k279 f u15;let u17:=dne (fun f=>k45 u3 u16 f);let u18:=fun f=>k273 f u17;let u19:=dne (fun f=>k44 u5 f u18);let u20:=fun f=>k274 u19 f;let u21:=fun f=>k276 u19 f;let u22:=dne (fun f=>k61 f u20 u9);let u23:=dne (fun f=>k62 u4 u21 f);let u24:=fun f=>k290 f u22;let u25:=fun f=>k295 f u23;k50 u24 u12 u25
  have k375:T 34 1→F 48 2→T 51 0→T 37 0→F 38 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k93 f a2;let u1:=fun f=>k102 f a3;let u2:=fun f=>k272 a0 f;let u3:=fun f=>k274 a0 f;let u4:=fun f=>k276 a0 f;let u5:=fun f=>k286 a3 f;let u6:=fun f=>k309 f;let u7:=dne (fun f=>k336 a3 a4 u2 f);let u8:=fun f=>k374 f a2 a3 a4;let u9:=dne (fun f=>k61 f u3 a1);let u10:=dne (fun f=>k62 u5 u4 f);let u11:=fun f=>k166 u7 f;let u12:=fun f=>k290 f u9;let u13:=fun f=>k295 f u10;let u14:=dne (fun f=>k48 a4 f u11);let u15:=dne (fun f=>k50 u12 f u13);let u16:=fun f=>k89 f u14;let u17:=fun f=>k106 f u15;let u18:=dne (fun f=>k3 u0 u16 f);let u19:=dne (fun f=>k5 u1 u17 f);let u20:=fun f=>k92 u18 f;let u21:=fun f=>k101 u19 f;let u22:=dne (fun f=>k15 u8 f u21);let u23:=dne (fun f=>k63 u6 f u20);k173 u22 u23
  have k376:T 15 2→T 51 0→T 37 0→F 38 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k93 f a1;let u1:=fun f=>k102 f a2;let u2:=fun f=>k186 a0 f;let u3:=fun f=>k189 a0 f;let u4:=fun f=>k278 f a2;let u5:=fun f=>k286 a2 f;let u6:=fun f=>k307 f;let u7:=fun f=>k309 f;let u8:=fun f=>k374 f a1 a2 a3;let u9:=fun f=>k375 f u3 a1 a2 a3;let u10:=dne (fun f=>k44 u6 u9 f);let u11:=fun f=>k273 u10 f;let u12:=fun f=>k277 u10 f;let u13:=dne (fun f=>k45 u4 f u11);let u14:=dne (fun f=>k62 u5 f u12);let u15:=fun f=>k279 u13 f;let u16:=fun f=>k294 f u14;let u17:=dne (fun f=>k48 a3 u15 f);let u18:=fun f=>k90 f u17;let u19:=dne (fun f=>k3 u0 f u18);let u20:=fun f=>k87 u19 f;let u21:=fun f=>k91 u19 f;let u22:=dne (fun f=>k43 f u20 u2);let u23:=dne (fun f=>k63 u7 u21 f);let u24:=fun f=>k174 f u23;let u25:=fun f=>k269 u22 f;let u26:=dne (fun f=>k15 u8 f u24);let u27:=dne (fun f=>k50 u25 u16 f);let u28:=fun f=>k100 f u26;let u29:=fun f=>k107 f u27;k5 u1 u28 u29
  have k377:F 48 2→T 51 0→T 37 0→F 38 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k93 f a1;let u1:=fun f=>k102 f a2;let u2:=fun f=>k190 f a1;let u3:=fun f=>k278 f a2;let u4:=fun f=>k286 a2 f;let u5:=fun f=>k307 f;let u6:=fun f=>k309 f;let u7:=fun f=>k375 f a0 a1 a2 a3;let u8:=fun f=>k376 f a1 a2 a3;let u9:=dne (fun f=>k21 u2 f u8);let u10:=dne (fun f=>k44 u5 u7 f);let u11:=fun f=>k273 u10 f;let u12:=fun f=>k277 u10 f;let u13:=dne (fun f=>k45 u3 f u11);let u14:=dne (fun f=>k62 u4 f u12);let u15:=fun f=>k279 u13 f;let u16:=fun f=>k294 f u14;let u17:=dne (fun f=>k356 u9 a0 u16 u1 f);let u18:=dne (fun f=>k48 a3 u15 f);let u19:=fun f=>k90 f u18;let u20:=fun f=>k174 u17 f;let u21:=dne (fun f=>k3 u0 f u19);let u22:=dne (fun f=>k63 u6 f u20);k91 u21 u22
  have k378:T 51 0→T 37 0→F 38 0→False:=fun a0 a1 a2=>let u0:=fun f=>k93 f a0;let u1:=fun f=>k102 f a1;let u2:=fun f=>k190 f a0;let u3:=fun f=>k307 f;let u4:=fun f=>k309 f;let u5:=fun f=>k374 f a0 a1 a2;let u6:=fun f=>k376 f a0 a1 a2;let u7:=dne (fun f=>k377 f a0 a1 a2);let u8:=dne (fun f=>k21 u2 f u6);let u9:=fun f=>k185 u8 f;let u10:=fun f=>k275 f u7;let u11:=fun f=>k292 f u7;let u12:=dne (fun f=>k44 u3 f u10);let u13:=fun f=>k272 u12 f;let u14:=dne (fun f=>k336 a1 a2 u13 f);let u15:=fun f=>k166 u14 f;let u16:=dne (fun f=>k48 a2 f u15);let u17:=fun f=>k89 f u16;let u18:=dne (fun f=>k3 u0 u17 f);let u19:=fun f=>k88 u18 f;let u20:=fun f=>k92 u18 f;let u21:=dne (fun f=>k43 f u9 u19);let u22:=dne (fun f=>k63 u4 f u20);let u23:=fun f=>k173 f u22;let u24:=fun f=>k269 u21 f;let u25:=dne (fun f=>k15 u5 u23 f);let u26:=dne (fun f=>k50 u24 f u11);let u27:=fun f=>k101 f u25;let u28:=fun f=>k106 f u26;k5 u1 u28 u27
  have k379:T 48 2→F 7 2→F 15 1→False:=fun a0 a1 a2=>let u0:=fun f=>k189 f a0;let u1:=fun f=>k300 f a0;let u2:=fun f=>k308 f;let u3:=dne (fun f=>k21 f a2 u0);let u4:=dne (fun f=>k54 u2 f u1);let u5:=fun f=>k119 f u3;let u6:=fun f=>k128 f u4;k8 u5 u6 a1
  have k380:T 37 0→F 38 0→False:=fun a0 a1=>let u0:=fun f=>k102 f a0;let u1:=fun f=>k162 f a0;let u2:=fun f=>k278 f a0;let u3:=fun f=>k283 a0 f;let u4:=fun f=>k286 a0 f;let u5:=fun f=>k307 f;let u6:=fun f=>k309 f;let u7:=fun f=>k372 f a1;let u8:=fun f=>k378 f a0 a1;let u9:=dne (fun f=>k64 u8 f u7);let u10:=fun f=>k94 f u9;let u11:=fun f=>k168 f u9;let u12:=fun f=>k191 f u9;let u13:=fun f=>k297 f u9;let u14:=dne (fun f=>k14 u1 u11 f);let u15:=dne (fun f=>k51 u3 u13 f);let u16:=fun f=>k127 f u15;let u17:=fun f=>k166 u14 f;let u18:=fun f=>k379 f u16 u12;let u19:=dne (fun f=>k48 a1 f u17);let u20:=fun f=>k279 f u19;let u21:=dne (fun f=>k45 u2 u20 f);let u22:=fun f=>k273 f u21;let u23:=dne (fun f=>k44 u5 f u22);let u24:=fun f=>k274 u23 f;let u25:=fun f=>k276 u23 f;let u26:=dne (fun f=>k61 f u24 u18);let u27:=dne (fun f=>k62 u4 u25 f);let u28:=fun f=>k187 f u26;let u29:=fun f=>k290 f u26;let u30:=fun f=>k295 f u27;let u31:=dne (fun f=>k21 u28 u12 f);let u32:=dne (fun f=>k50 u29 f u30);let u33:=fun f=>k106 f u32;let u34:=fun f=>k186 u31 f;let u35:=fun f=>k270 f u32;let u36:=dne (fun f=>k5 u0 u33 f);let u37:=dne (fun f=>k43 f u35 u34);let u38:=fun f=>k86 f u37;let u39:=fun f=>k101 u36 f;let u40:=fun f=>k170 f u37;let u41:=dne (fun f=>k3 u38 u10 f);let u42:=dne (fun f=>k15 u40 f u39);let u43:=fun f=>k92 u41 f;let u44:=fun f=>k173 u42 f;k63 u6 u44 u43
  have k381:T 32 2→F 7 2→F 39 1→False:=fun a0 a1 a2=>let u0:=fun f=>k263 a0 f;let u1:=fun f=>k266 a0 f;let u2:=fun f=>k308 f;let u3:=dne (fun f=>k49 f a2 u0);let u4:=dne (fun f=>k54 u2 f u1);let u5:=fun f=>k122 f u3;let u6:=fun f=>k128 f u4;k8 u5 u6 a1
  have k382:T 33 0→F 13 2→F 3 1→False:=fun a0 a1 a2=>let u0:=fun f=>k86 f a0;let u1:=fun f=>k170 f a0;let u2:=fun f=>k309 f;let u3:=dne (fun f=>k3 u0 a2 f);let u4:=dne (fun f=>k15 u1 f a1);let u5:=fun f=>k92 u3 f;let u6:=fun f=>k173 u4 f;k63 u2 u6 u5
  have k383:F 13 2→F 40 0→F 33 2→F 3 1→F 5 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k382 f a0 a3;let u1:=dne (fun f=>k43 u0 f a2);let u2:=fun f=>k171 f u1;let u3:=fun f=>k270 u1 f;let u4:=dne (fun f=>k15 f u2 a0);let u5:=dne (fun f=>k50 a1 u3 f);let u6:=fun f=>k99 f u4;let u7:=fun f=>k107 f u5;k5 u6 a4 u7
  have k384:T 13 2→F 32 2→F 1 1→False:=fun a0 a1 a2=>let u0:=fun f=>k68 f a0;let u1:=fun f=>k174 a0 f;let u2:=fun f=>k309 f;let u3:=dne (fun f=>k0 f a2 u0);let u4:=dne (fun f=>k63 u2 f u1);let u5:=fun f=>k69 u3 f;let u6:=fun f=>k267 f u4;k41 u5 u6 a1
  have k385:T 40 0→F 48 2→F 49 1→False:=fun a0 a1 a2=>let u0:=fun f=>k290 a0 f;let u1:=fun f=>k293 a0 f;let u2:=fun f=>k307 f;let u3:=dne (fun f=>k61 u0 f a1);let u4:=dne (fun f=>k62 u1 a2 f);let u5:=fun f=>k274 f u3;let u6:=fun f=>k277 f u4;k44 u2 u5 u6
  have k386:T 33 2→F 15 1→F 40 0→F 48 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k186 f a0;let u1:=fun f=>k271 a0 f;let u2:=dne (fun f=>k21 f a1 u0);let u3:=dne (fun f=>k50 a2 f u1);let u4:=fun f=>k187 u2 f;let u5:=fun f=>k291 u3 f;k61 u4 u5 a3
  have k387:T 51 1→F 48 2→T 37 1→False:=fun a0 a1 a2=>let u0:=fun f=>k72 f a2;let u1:=fun f=>k94 f a0;let u2:=fun f=>k103 f a2;let u3:=fun f=>k191 f a0;let u4:=fun f=>k281 a2 f;let u5:=fun f=>k287 a2 f;let u6:=fun f=>k308 f;let u7:=fun f=>k385 f a1 u5;let u8:=fun f=>k386 f u3 u7 a1;let u9:=dne (fun f=>k383 f u7 u8 u1 u2);let u10:=dne (fun f=>k384 u9 f u0);let u11:=fun f=>k266 u10 f;let u12:=dne (fun f=>k381 u10 f u4);let u13:=dne (fun f=>k54 u6 f u11);let u14:=fun f=>k121 u12 f;let u15:=fun f=>k299 u13 f;let u16:=dne (fun f=>k21 f u3 u14);let u17:=dne (fun f=>k61 f u15 a1);k187 u16 u17
  have k388:F 48 2→T 37 1→F 38 0→False:=fun a0 a1 a2=>let u0:=fun f=>k72 f a1;let u1:=fun f=>k103 f a1;let u2:=fun f=>k163 f a1;let u3:=fun f=>k281 a1 f;let u4:=fun f=>k284 a1 f;let u5:=fun f=>k287 a1 f;let u6:=fun f=>k372 f a2;let u7:=fun f=>k385 f a0 u5;let u8:=fun f=>k387 f a0 a1;let u9:=dne (fun f=>k64 f u8 u6);let u10:=fun f=>k93 f u9;let u11:=fun f=>k167 f u9;let u12:=fun f=>k296 f u9;let u13:=dne (fun f=>k14 u11 u2 f);let u14:=dne (fun f=>k51 u12 u4 f);let u15:=fun f=>k127 f u14;let u16:=fun f=>k166 u13 f;let u17:=fun f=>k381 f u15 u3;let u18:=fun f=>k384 f u17 u0;let u19:=dne (fun f=>k48 a2 f u16);let u20:=fun f=>k89 f u19;let u21:=dne (fun f=>k383 u18 u7 f u20 u1);let u22:=dne (fun f=>k3 u10 u20 f);k88 u22 u21
  have k389:F 41 2→F 13 2→T 43 1→T 37 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k128 f a2;let u1:=fun f=>k265 f a2;let u2:=fun f=>k309 f;let u3:=dne (fun f=>k353 a2 a3 f a0);let u4:=dne (fun f=>k371 a3 u0 f u1 a0);let u5:=fun f=>k66 u4 f;let u6:=fun f=>k268 u3 f;let u7:=dne (fun f=>k15 u5 f a1);let u8:=dne (fun f=>k63 u2 f u6);k173 u7 u8
  have k390:F 13 2→F 3 1→T 48 2→T 37 1→F 51 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k300 f a2;let u1:=fun f=>k308 f;let u2:=fun f=>k382 f a0 a1;let u3:=dne (fun f=>k54 u1 f u0);let u4:=dne (fun f=>k389 f a0 u3 a3);let u5:=fun f=>k127 f u4;let u6:=dne (fun f=>k379 a2 u5 f);let u7:=fun f=>k185 u6 f;let u8:=fun f=>k191 u6 f;let u9:=dne (fun f=>k43 u2 u7 f);let u10:=dne (fun f=>k64 f u8 a4);let u11:=fun f=>k88 f u9;let u12:=fun f=>k93 f u10;k3 u12 a1 u11
  have k391:T 13 2→F 40 2→F 15 2→F 41 1→F 39 1→F 5 1→F 1 1→F 51 2→False:=fun a0 a1 a2 a3 a4 a5 a6 a7=>let u0:=fun f=>k17 f a0;let u1:=fun f=>k101 f a0;let u2:=dne (fun f=>k384 a0 f a6);let u3:=dne (fun f=>k5 f a5 u1);let u4:=fun f=>k105 u3 f;let u5:=dne (fun f=>k381 u2 f a4);let u6:=dne (fun f=>k50 u4 f a1);let u7:=fun f=>k127 u5 f;let u8:=dne (fun f=>k362 u6 u1 f u0);let u9:=dne (fun f=>k51 f a3 u7);let u10:=fun f=>k184 f u8;let u11:=fun f=>k296 u9 f;let u12:=dne (fun f=>k21 u10 f a2);let u13:=dne (fun f=>k64 u11 f a7);k191 u12 u13
  have k392:T 37 1→F 38 0→False:=fun a0 a1=>let u0:=fun f=>k72 f a0;let u1:=fun f=>k103 f a0;let u2:=fun f=>k163 f a0;let u3:=fun f=>k281 a0 f;let u4:=fun f=>k284 a0 f;let u5:=fun f=>k372 f a1;let u6:=dne (fun f=>k388 f a0 a1);let u7:=fun f=>k189 f u6;let u8:=fun f=>k292 f u6;let u9:=fun f=>k391 f u8 u7 u4 u3 u1 u0 u5;let u10:=dne (fun f=>k390 u9 f u6 a0 u5);let u11:=fun f=>k89 u10 f;let u12:=fun f=>k94 u10 f;let u13:=dne (fun f=>k48 a1 u11 f);let u14:=dne (fun f=>k64 f u12 u5);let u15:=fun f=>k166 f u13;let u16:=fun f=>k167 f u14;k14 u16 u2 u15
  have k393:T 3 1→F 13 2→F 38 0→False:=fun a0 a1 a2=>let u0:=fun f=>k87 a0 f;let u1:=fun f=>k91 a0 f;let u2:=fun f=>k94 a0 f;let u3:=fun f=>k309 f;let u4:=fun f=>k372 f a2;let u5:=fun f=>k380 f a2;let u6:=fun f=>k392 f a2;let u7:=dne (fun f=>k47 u5 u6 f);let u8:=dne (fun f=>k63 u3 u1 f);let u9:=dne (fun f=>k64 f u2 u4);let u10:=fun f=>k73 f u7;let u11:=fun f=>k104 f u7;let u12:=fun f=>k268 f u8;let u13:=fun f=>k282 u7 f;let u14:=fun f=>k285 u7 f;let u15:=fun f=>k288 u7 f;let u16:=fun f=>k296 f u9;let u17:=dne (fun f=>k51 u16 f u14);let u18:=fun f=>k126 f u17;let u19:=fun f=>k359 f u18 u13;let u20:=dne (fun f=>k41 f u19 u12);let u21:=fun f=>k69 f u20;let u22:=dne (fun f=>k0 u21 f u10);let u23:=fun f=>k67 u22 f;let u24:=dne (fun f=>k15 f u23 a1);let u25:=fun f=>k170 u24 f;let u26:=fun f=>k362 f u11 u25 u23;let u27:=fun f=>k363 f u26 u15;let u28:=dne (fun f=>k364 u12 u27 u13 u11 u10 u25 u19 f);let u29:=dne (fun f=>k43 u25 u0 f);k186 u28 u29
  have k394:T 51 0→F 3 1→F 38 0→False:=fun a0 a1 a2=>let u0:=fun f=>k93 f a0;let u1:=fun f=>k167 f a0;let u2:=fun f=>k380 f a2;let u3:=fun f=>k392 f a2;let u4:=dne (fun f=>k3 u0 a1 f);let u5:=dne (fun f=>k47 u2 u3 f);let u6:=fun f=>k90 u4 f;let u7:=fun f=>k164 f u5;let u8:=dne (fun f=>k14 u1 f u7);let u9:=dne (fun f=>k48 a2 f u6);k165 u8 u9
  have k395:T 15 2→F 7 0→F 33 0→F 13 2→T 37 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k73 f a4;let u1:=fun f=>k121 f a0;let u2:=fun f=>k186 a0 f;let u3:=fun f=>k282 a4 f;let u4:=dne (fun f=>k8 a1 f u1);let u5:=dne (fun f=>k43 a2 f u2);let u6:=fun f=>k123 u4 f;let u7:=fun f=>k171 f u5;let u8:=fun f=>k381 f u1 u6;let u9:=dne (fun f=>k15 f u7 a3);let u10:=dne (fun f=>k49 f u6 u3);let u11:=fun f=>k66 f u9;let u12:=fun f=>k261 f u10;let u13:=dne (fun f=>k0 u11 f u0);let u14:=dne (fun f=>k41 u12 f u8);k70 u13 u14
  have k396:F 32 2→F 15 2→F 33 0→F 13 2→T 37 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k73 f a4;let u1:=fun f=>k104 f a4;let u2:=fun f=>k282 a4 f;let u3:=fun f=>k288 a4 f;let u4:=fun f=>k308 f;let u5:=dne (fun f=>k360 f u2 u1 u0 a0 a3 a1);let u6:=dne (fun f=>k363 u5 f u3);let u7:=fun f=>k300 f u5;let u8:=dne (fun f=>k362 u6 u1 a2 f);let u9:=dne (fun f=>k54 u4 f u7);let u10:=fun f=>k67 f u8;let u11:=fun f=>k265 f u9;let u12:=dne (fun f=>k0 f u10 u0);let u13:=dne (fun f=>k41 f u11 a0);k69 u12 u13
  have k397:F 13 2→F 38 0→False:=fun a0 a1=>let u0:=fun f=>k309 f;let u1:=fun f=>k372 f a1;let u2:=fun f=>k380 f a1;let u3:=fun f=>k392 f a1;let u4:=fun f=>k393 f a0 a1;let u5:=fun f=>k394 f u4 a1;let u6:=dne (fun f=>k47 u2 u3 f);let u7:=dne (fun f=>k64 u5 f u1);let u8:=fun f=>k285 u6 f;let u9:=fun f=>k297 f u7;let u10:=fun f=>k382 f a0 u4;let u11:=dne (fun f=>k51 f u9 u8);let u12:=fun f=>k125 f u11;let u13:=fun f=>k395 f u12 u10 a0 u6;let u14:=dne (fun f=>k396 f u13 u10 a0 u6);let u15:=fun f=>k42 f u14;let u16:=fun f=>k268 u14 f;let u17:=dne (fun f=>k365 u6 u10 u15 f u13);let u18:=dne (fun f=>k63 u0 f u16);k173 u17 u18
  have k398:F 15 2→F 38 0→False:=fun a0 a1=>let u0:=fun f=>k309 f;let u1:=fun f=>k372 f a1;let u2:=fun f=>k380 f a1;let u3:=fun f=>k392 f a1;let u4:=dne (fun f=>k397 f a1);let u5:=fun f=>k17 f u4;let u6:=dne (fun f=>k47 u2 u3 f);let u7:=fun f=>k174 u4 f;let u8:=dne (fun f=>k63 u0 f u7);let u9:=fun f=>k91 f u8;let u10:=fun f=>k267 f u8;let u11:=dne (fun f=>k365 u6 f u10 u5 a0);let u12:=fun f=>k394 f u9 a1;let u13:=dne (fun f=>k64 u12 f u1);let u14:=fun f=>k184 f u11;let u15:=fun f=>k191 f u13;k21 u14 u15 a0
  have k399:F 38 0→False:=fun a0=>let u0:=fun f=>k309 f;let u1:=fun f=>k372 f a0;let u2:=fun f=>k380 f a0;let u3:=fun f=>k392 f a0;let u4:=dne (fun f=>k397 f a0);let u5:=dne (fun f=>k398 f a0);let u6:=dne (fun f=>k47 u2 u3 f);let u7:=fun f=>k121 f u5;let u8:=fun f=>k174 u4 f;let u9:=fun f=>k282 u6 f;let u10:=fun f=>k285 u6 f;let u11:=dne (fun f=>k63 u0 f u8);let u12:=fun f=>k91 f u11;let u13:=fun f=>k267 f u11;let u14:=fun f=>k394 f u12 a0;let u15:=dne (fun f=>k64 u14 f u1);let u16:=fun f=>k297 f u15;let u17:=dne (fun f=>k51 f u16 u10);let u18:=fun f=>k125 f u17;let u19:=dne (fun f=>k8 u18 f u7);let u20:=fun f=>k123 u19 f;let u21:=fun f=>k381 f u7 u20;let u22:=dne (fun f=>k41 f u13 u21);let u23:=dne (fun f=>k49 f u20 u9);k261 u22 u23
  have k400:T 44 0→False:=fun a0=>let u0:=fun f=>k289 f a0;k399 u0
  have k401:T 52 2→False:=fun a0=>let u0:=dne (fun f=>k351 f a0);k400 u0
  have k402:T 29 0→F 47 2→False:=fun a0 a1=>let u0:=fun f=>k98 f a0;let u1:=fun f=>k253 a0 f;let u2:=fun f=>k306 f;let u3:=fun f=>k310 f;let u4:=dne (fun f=>k4 u0 u3 f);let u5:=dne (fun f=>k60 u1 f a1);let u6:=fun f=>k96 u4 f;let u7:=fun f=>k225 f u5;k29 u2 u7 u6
  have k403:T 25 1→F 26 2→F 11 0→False:=fun a0 a1 a2=>let u0:=fun f=>k238 a0 f;let u1:=fun f=>k311 f;let u2:=fun f=>k400 f;let u3:=dne (fun f=>k55 u2 u0 f);let u4:=fun f=>k161 f u3;let u5:=fun f=>k231 f u3;let u6:=dne (fun f=>k12 a2 f u4);let u7:=dne (fun f=>k30 f u1 u5);let u8:=fun f=>k158 u6 f;let u9:=fun f=>k228 u7 f;k34 u9 u8 a1
  have k404:T 16 0→F 14 1→F 25 2→F 42 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k154 f a0;let u1:=fun f=>k196 a0 f;let u2:=fun f=>k311 f;let u3:=fun f=>k400 f;let u4:=dne (fun f=>k52 u1 a3 f);let u5:=fun f=>k247 f u4;let u6:=fun f=>k403 f u5 u0;let u7:=dne (fun f=>k32 f u6 a2);let u8:=fun f=>k178 f u7;let u9:=dne (fun f=>k18 u8 a1 f);let u10:=fun f=>k153 f u9;let u11:=dne (fun f=>k12 u0 f u10);let u12:=fun f=>k158 u11 f;let u13:=fun f=>k160 u11 f;let u14:=dne (fun f=>k34 f u12 u5);let u15:=dne (fun f=>k55 u3 u13 f);let u16:=fun f=>k228 f u14;let u17:=fun f=>k231 f u15;k30 u16 u2 u17
  have k405:T 52 1→F 25 2→F 42 1→T 45 2→F 28 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k118 f a3;let u1:=fun f=>k182 f a0;let u2:=fun f=>k201 f a3;let u3:=fun f=>k251 f a0;let u4:=fun f=>k303 a3 f;let u5:=fun f=>k312 f;let u6:=fun f=>k402 f u4;let u7:=fun f=>k404 f u1 a1 a2;let u8:=dne (fun f=>k22 u7 f u2);let u9:=dne (fun f=>k37 a4 u3 f);let u10:=fun f=>k194 u8 f;let u11:=fun f=>k217 f u9;let u12:=fun f=>k222 f u9;let u13:=dne (fun f=>k26 f u10 u12);let u14:=fun f=>k111 f u13;let u15:=dne (fun f=>k6 u14 f u0);let u16:=fun f=>k109 u15 f;let u17:=fun f=>k114 u15 f;let u18:=dne (fun f=>k24 f u16 u11);let u19:=dne (fun f=>k38 u6 u17 f);let u20:=fun f=>k213 u18 f;let u21:=fun f=>k234 f u19;k31 u20 u5 u21
  have k406:T 6 1→F 19 2→F 29 0→False:=fun a0 a1 a2=>let u0:=fun f=>k109 a0 f;let u1:=fun f=>k114 a0 f;let u2:=fun f=>k312 f;let u3:=dne (fun f=>k24 f u0 a1);let u4:=dne (fun f=>k38 a2 u1 f);let u5:=fun f=>k213 u3 f;let u6:=fun f=>k234 f u4;k31 u5 u2 u6
  have k407:T 8 1→T 45 2→F 18 0→F 28 0→F 46 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k75 f a0;let u1:=fun f=>k118 f a1;let u2:=fun f=>k134 a0 f;let u3:=fun f=>k140 a0 f;let u4:=fun f=>k201 f a1;let u5:=fun f=>k303 a1 f;let u6:=fun f=>k401 f;let u7:=fun f=>k402 f u5;let u8:=dne (fun f=>k59 a4 u3 f);let u9:=fun f=>k242 f u8;let u10:=fun f=>k405 f u9 u2 a1 a3;let u11:=dne (fun f=>k65 f u10 u6);let u12:=fun f=>k83 f u11;let u13:=dne (fun f=>k1 u12 u0 f);let u14:=fun f=>k79 u13 f;let u15:=dne (fun f=>k23 a2 f u14);let u16:=fun f=>k209 u15 f;let u17:=dne (fun f=>k37 a3 u16 f);let u18:=fun f=>k217 f u17;let u19:=fun f=>k222 f u17;let u20:=fun f=>k406 f u18 u7;let u21:=dne (fun f=>k6 f u20 u1);let u22:=fun f=>k111 u21 f;let u23:=dne (fun f=>k26 u22 f u19);let u24:=fun f=>k176 f u23;let u25:=fun f=>k194 f u23;let u26:=fun f=>k404 f u24 u9 u2;k22 u26 u25 u4
  have k408:T 28 2→F 10 0→F 2 0→F 29 0→F 16 2→F 6 2→F 18 0→F 31 0→False:=fun a0 a1 a2 a3 a4 a5 a6 a7=>let u0:=fun f=>k210 f a0;let u1:=fun f=>k217 f a0;let u2:=fun f=>k222 f a0;let u3:=fun f=>k252 a0 f;let u4:=fun f=>k406 f u1 a3;let u5:=dne (fun f=>k6 f u4 a5);let u6:=dne (fun f=>k23 a6 f u0);let u7:=fun f=>k78 f u6;let u8:=fun f=>k111 u5 f;let u9:=dne (fun f=>k1 a2 u7 f);let u10:=dne (fun f=>k26 u8 f u2);let u11:=fun f=>k82 u9 f;let u12:=fun f=>k176 f u10;let u13:=fun f=>k194 f u10;let u14:=dne (fun f=>k22 f u13 a4);let u15:=dne (fun f=>k40 a7 f u11);let u16:=fun f=>k259 u15 f;let u17:=dne (fun f=>k404 u14 u12 f u16);let u18:=fun f=>k144 f u17;let u19:=fun f=>k180 f u17;let u20:=dne (fun f=>k11 a1 f u18);let u21:=dne (fun f=>k18 f u12 u19);let u22:=fun f=>k149 u20 f;let u23:=fun f=>k181 u21 f;k65 u23 u22 u3
  have k409:T 45 2→F 18 0→F 28 0→F 46 0→F 31 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k118 f a0;let u1:=fun f=>k138 f a0;let u2:=fun f=>k201 f a0;let u3:=fun f=>k303 a0 f;let u4:=fun f=>k315 f;let u5:=fun f=>k401 f;let u6:=fun f=>k402 f u3;let u7:=fun f=>k407 f a0 a1 a2 a3;let u8:=dne (fun f=>k9 f u7 u1);let u9:=fun f=>k74 f u8;let u10:=fun f=>k130 u8 f;let u11:=fun f=>k133 u8 f;let u12:=fun f=>k408 f u10 u9 u6 u2 u0 a1 a4;let u13:=dne (fun f=>k37 a2 f u12);let u14:=fun f=>k209 f u13;let u15:=fun f=>k221 f u13;let u16:=fun f=>k251 u13 f;let u17:=dne (fun f=>k23 a1 u14 f);let u18:=dne (fun f=>k65 f u16 u5);let u19:=fun f=>k79 f u17;let u20:=fun f=>k181 f u18;let u21:=dne (fun f=>k1 u9 f u19);let u22:=dne (fun f=>k339 u21 f a1);let u23:=fun f=>k257 u22 f;let u24:=fun f=>k260 u22 f;let u25:=dne (fun f=>k46 f u4 u23);let u26:=dne (fun f=>k52 u11 f u24);let u27:=fun f=>k197 f u26;let u28:=fun f=>k243 f u25;let u29:=fun f=>k246 f u26;let u30:=dne (fun f=>k22 f u27 u2);let u31:=dne (fun f=>k34 u28 u29 f);let u32:=fun f=>k154 f u30;let u33:=fun f=>k159 f u31;let u34:=fun f=>k193 u30 f;let u35:=dne (fun f=>k12 u32 f u33);let u36:=dne (fun f=>k26 u34 u15 f);let u37:=fun f=>k152 u35 f;let u38:=fun f=>k177 f u36;k18 u20 u37 u38
  have k410:T 16 0→F 26 0→F 42 2→F 14 0→F 20 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k154 f a0;let u1:=fun f=>k193 a0 f;let u2:=fun f=>k196 a0 f;let u3:=dne (fun f=>k26 u1 a4 f);let u4:=dne (fun f=>k52 u2 f a2);let u5:=fun f=>k177 f u3;let u6:=fun f=>k246 f u4;let u7:=dne (fun f=>k18 a3 f u5);let u8:=dne (fun f=>k34 a1 u6 f);let u9:=fun f=>k152 f u7;let u10:=fun f=>k159 f u8;k12 u0 u9 u10
  have k411:T 45 0→F 8 1→F 10 0→T 19 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k116 f a0;let u1:=fun f=>k136 f a0;let u2:=fun f=>k301 a0 f;let u3:=dne (fun f=>k327 a3 u0 f);let u4:=dne (fun f=>k9 u1 a1 f);let u5:=fun f=>k132 u4 f;let u6:=fun f=>k255 u3 f;let u7:=dne (fun f=>k11 a2 f u5);let u8:=dne (fun f=>k60 u2 f u6);k146 u7 u8
  have k412:F 28 2→F 45 2→F 18 0→F 28 0→False:=fun a0 a1 a2 a3=>let u0:=dne (fun f=>k37 a3 f a0);let u1:=fun f=>k209 f u0;let u2:=fun f=>k216 f u0;let u3:=fun f=>k221 f u0;let u4:=fun f=>k251 u0 f;let u5:=fun f=>k315 f;let u6:=fun f=>k331 f a2 a0;let u7:=fun f=>k401 f;let u8:=dne (fun f=>k23 a2 u1 f);let u9:=dne (fun f=>k24 u6 u2 f);let u10:=dne (fun f=>k65 f u4 u7);let u11:=fun f=>k79 f u8;let u12:=fun f=>k83 f u10;let u13:=fun f=>k148 f u10;let u14:=fun f=>k181 f u10;let u15:=dne (fun f=>k1 u12 f u11);let u16:=fun f=>k75 u15 f;let u17:=dne (fun f=>k339 u15 f a2);let u18:=fun f=>k411 f u16 u13 u9;let u19:=dne (fun f=>k56 u18 f a1);let u20:=fun f=>k200 f u19;let u21:=fun f=>k257 u17 f;let u22:=fun f=>k260 u17 f;let u23:=fun f=>k348 f u18 u6 u0;let u24:=dne (fun f=>k22 f u20 u23);let u25:=dne (fun f=>k46 f u5 u21);let u26:=fun f=>k243 f u25;k410 u24 u26 u22 u14 u3
  have k413:T 16 0→F 42 1→F 14 0→F 20 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k193 a0 f;let u1:=dne (fun f=>k26 u0 f a3);let u2:=fun f=>k176 f u1;let u3:=dne (fun f=>k404 a0 u2 f a1);let u4:=dne (fun f=>k18 a2 u2 f);k180 u4 u3
  have k414:F 16 2→T 52 0→F 29 0→T 28 2→F 45 2→F 18 0→F 31 0→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k83 f a1;let u1:=fun f=>k148 f a1;let u2:=fun f=>k181 f a1;let u3:=fun f=>k210 f a3;let u4:=fun f=>k222 f a3;let u5:=dne (fun f=>k408 a3 u1 u0 a2 a0 f a5 a6);let u6:=dne (fun f=>k23 a5 f u3);let u7:=fun f=>k78 f u6;let u8:=fun f=>k115 u5 f;let u9:=dne (fun f=>k1 u0 u7 f);let u10:=dne (fun f=>k38 a2 f u8);let u11:=fun f=>k76 u9 f;let u12:=fun f=>k82 u9 f;let u13:=fun f=>k254 u10 f;let u14:=dne (fun f=>k40 a6 f u12);let u15:=fun f=>k259 u14 f;let u16:=fun f=>k413 f u15 u2 u4;let u17:=dne (fun f=>k22 u16 f a0);let u18:=fun f=>k200 u17 f;let u19:=dne (fun f=>k56 f u18 a4);let u20:=fun f=>k136 f u19;let u21:=fun f=>k301 u19 f;let u22:=dne (fun f=>k9 u20 f u11);let u23:=dne (fun f=>k60 u21 u13 f);let u24:=fun f=>k131 u22 f;let u25:=fun f=>k147 f u23;k11 u1 u24 u25
  have k415:T 52 0→F 29 0→T 28 2→F 45 2→F 18 0→F 31 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k83 f a0;let u1:=fun f=>k148 f a0;let u2:=fun f=>k210 f a2;let u3:=fun f=>k217 f a2;let u4:=fun f=>k406 f u3 a1;let u5:=dne (fun f=>k414 f a0 a1 a2 a3 a4 a5);let u6:=dne (fun f=>k23 a4 f u2);let u7:=fun f=>k78 f u6;let u8:=fun f=>k198 u5 f;let u9:=dne (fun f=>k1 u0 u7 f);let u10:=fun f=>k76 u9 f;let u11:=fun f=>k82 u9 f;let u12:=dne (fun f=>k40 a5 f u11);let u13:=fun f=>k259 u12 f;let u14:=dne (fun f=>k52 f u13 u8);let u15:=fun f=>k133 f u14;let u16:=dne (fun f=>k9 u15 f u10);let u17:=fun f=>k131 u16 f;let u18:=fun f=>k137 u16 f;let u19:=dne (fun f=>k11 u1 u17 f);let u20:=dne (fun f=>k56 f u18 a3);let u21:=fun f=>k116 f u20;let u22:=fun f=>k147 u19 f;let u23:=fun f=>k301 u20 f;let u24:=dne (fun f=>k6 u21 u4 f);let u25:=dne (fun f=>k60 u23 f u22);let u26:=fun f=>k115 u24 f;let u27:=fun f=>k254 f u25;k38 a1 u27 u26
  have k416:T 45 0→F 47 2→F 6 1→F 29 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k116 f a0;let u1:=fun f=>k301 a0 f;let u2:=dne (fun f=>k6 u0 a2 f);let u3:=dne (fun f=>k60 u1 f a1);let u4:=fun f=>k115 u2 f;let u5:=fun f=>k254 f u3;k38 a3 u5 u4
  have k417:T 8 0→F 42 2→F 2 1→F 31 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k74 f a0;let u1:=fun f=>k133 a0 f;let u2:=dne (fun f=>k1 u0 a2 f);let u3:=dne (fun f=>k52 u1 f a1);let u4:=fun f=>k82 u2 f;let u5:=fun f=>k259 f u3;k40 a3 u5 u4
  have k418:T 25 2→F 11 2→F 14 1→False:=fun a0 a1 a2=>let u0:=fun f=>k180 f a0;let u1:=fun f=>k239 a0 f;let u2:=fun f=>k400 f;let u3:=dne (fun f=>k18 f a2 u0);let u4:=dne (fun f=>k55 u2 f u1);let u5:=fun f=>k151 f u3;let u6:=fun f=>k160 f u4;k12 u5 u6 a1
  have k419:T 25 1→F 8 0→F 6 1→F 29 0→F 45 2→F 46 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k223 f a0;let u1:=fun f=>k241 a0 f;let u2:=fun f=>k306 f;let u3:=dne (fun f=>k29 u2 u0 f);let u4:=dne (fun f=>k59 a5 u1 f);let u5:=fun f=>k141 f u4;let u6:=fun f=>k226 u3 f;let u7:=fun f=>k416 f u6 a2 a3;let u8:=dne (fun f=>k9 a1 f u5);let u9:=dne (fun f=>k56 u7 f a4);k137 u8 u9
  have k420:T 16 2→F 14 1→F 10 1→F 6 1→F 29 0→F 2 1→F 45 2→F 46 0→F 31 0→False:=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>let u0:=fun f=>k156 f a0;let u1:=fun f=>k198 a0 f;let u2:=fun f=>k417 f u1 a5 a8;let u3:=fun f=>k418 f u0 a1;let u4:=fun f=>k419 f u2 a3 a4 a6 a7;let u5:=dne (fun f=>k32 f u4 u3);let u6:=fun f=>k142 f u5;let u7:=dne (fun f=>k11 u6 a2 f);let u8:=fun f=>k132 f u7;let u9:=fun f=>k147 u7 f;let u10:=fun f=>k416 f u9 a3 a4;let u11:=dne (fun f=>k9 u2 f u8);let u12:=dne (fun f=>k56 u10 f a6);k137 u11 u12
  have k421:T 25 0→F 16 2→F 10 1→F 6 1→F 29 0→F 2 1→F 20 2→F 45 2→F 31 0→False:=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>let u0:=fun f=>k142 f a0;let u1:=fun f=>k178 f a0;let u2:=dne (fun f=>k11 u0 a2 f);let u3:=fun f=>k132 f u2;let u4:=fun f=>k147 u2 f;let u5:=fun f=>k416 f u4 a3 a4;let u6:=dne (fun f=>k56 u5 f a7);let u7:=fun f=>k137 f u6;let u8:=fun f=>k200 f u6;let u9:=dne (fun f=>k9 f u7 u3);let u10:=dne (fun f=>k22 f u8 a1);let u11:=dne (fun f=>k413 u10 f u1 a6);let u12:=dne (fun f=>k417 u9 f a5 a8);k53 u11 u12
  have k422:F 25 2→F 25 0→F 16 2→F 14 1→F 6 1→F 29 0→F 2 1→F 45 2→F 46 0→F 31 0→False:=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>let u0:=dne (fun f=>k32 a1 f a0);let u1:=dne (fun f=>k419 u0 f a4 a5 a7 a8);let u2:=fun f=>k136 u1 f;let u3:=dne (fun f=>k417 u1 f a6 a9);let u4:=fun f=>k53 f u3;let u5:=dne (fun f=>k56 u2 f a7);let u6:=fun f=>k200 f u5;let u7:=fun f=>k404 f a3 a0 u4;k22 u7 u6 a2
  have k423:F 29 0→T 28 2→F 45 2→F 18 0→F 46 0→F 31 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k210 f a1;let u1:=fun f=>k217 f a1;let u2:=fun f=>k222 f a1;let u3:=fun f=>k252 a1 f;let u4:=fun f=>k315 f;let u5:=fun f=>k406 f u1 a0;let u6:=fun f=>k415 f a0 a1 a2 a3 a5;let u7:=dne (fun f=>k23 a3 f u0);let u8:=dne (fun f=>k65 u6 f u3);let u9:=fun f=>k78 f u7;let u10:=fun f=>k149 f u8;let u11:=fun f=>k182 f u8;let u12:=fun f=>k420 f u11 u10 u5 a0 u9 a2 a4 a5;let u13:=fun f=>k421 f u12 u10 u5 a0 u9 u2 a2 a5;let u14:=dne (fun f=>k422 f u13 u12 u11 u5 a0 u9 a2 a4 a5);let u15:=fun f=>k144 f u14;let u16:=fun f=>k180 f u14;let u17:=fun f=>k242 u14 f;let u18:=dne (fun f=>k418 u14 f u11);let u19:=dne (fun f=>k11 f u10 u15);let u20:=dne (fun f=>k18 f u11 u16);let u21:=dne (fun f=>k59 a4 f u17);let u22:=fun f=>k130 f u19;let u23:=fun f=>k140 f u21;let u24:=fun f=>k159 u18 f;let u25:=fun f=>k175 u20 f;let u26:=dne (fun f=>k9 u22 u23 f);let u27:=dne (fun f=>k26 u25 f u2);let u28:=fun f=>k135 u26 f;let u29:=fun f=>k194 f u27;let u30:=dne (fun f=>k22 f u29 u12);let u31:=fun f=>k196 u30 f;let u32:=dne (fun f=>k52 u31 f u28);let u33:=fun f=>k246 f u32;let u34:=fun f=>k259 f u32;let u35:=dne (fun f=>k34 f u33 u24);let u36:=dne (fun f=>k40 a5 u34 f);let u37:=fun f=>k243 u35 f;let u38:=fun f=>k257 u36 f;k46 u37 u4 u38
  have k424:T 8 2→T 25 2→F 2 1→F 20 2→F 31 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k10 f a0;let u1:=fun f=>k33 f a1;let u2:=fun f=>k76 f a0;let u3:=fun f=>k135 a0 f;let u4:=fun f=>k180 f a1;let u5:=fun f=>k315 f;let u6:=fun f=>k342 u1 u0 f;let u7:=dne (fun f=>k1 f a2 u2);let u8:=fun f=>k83 u7 f;let u9:=dne (fun f=>k65 u8 f u6);let u10:=fun f=>k182 f u9;let u11:=dne (fun f=>k418 a1 f u10);let u12:=dne (fun f=>k18 f u10 u4);let u13:=fun f=>k156 u11 f;let u14:=fun f=>k159 u11 f;let u15:=fun f=>k175 u12 f;let u16:=dne (fun f=>k26 u15 f a3);let u17:=fun f=>k194 f u16;let u18:=dne (fun f=>k22 f u17 u13);let u19:=fun f=>k196 u18 f;let u20:=dne (fun f=>k52 u19 f u3);let u21:=fun f=>k246 f u20;let u22:=fun f=>k259 f u20;let u23:=dne (fun f=>k34 f u21 u14);let u24:=dne (fun f=>k40 a4 u22 f);let u25:=fun f=>k243 u23 f;let u26:=fun f=>k257 u24 f;k46 u25 u5 u26
  have k425:T 8 0→F 10 2→F 2 1→F 20 2→F 45 2→F 31 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k130 a0 f;let u1:=fun f=>k136 a0 f;let u2:=fun f=>k401 f;let u3:=dne (fun f=>k417 a0 f a2 a5);let u4:=dne (fun f=>k11 u0 f a1);let u5:=fun f=>k53 f u3;let u6:=dne (fun f=>k56 u1 f a4);let u7:=fun f=>k149 u4 f;let u8:=fun f=>k198 f u3;let u9:=fun f=>k200 f u6;let u10:=dne (fun f=>k22 f u9 u8);let u11:=dne (fun f=>k65 f u7 u2);let u12:=fun f=>k181 f u11;k413 u10 u5 u12 a3
  have k426:T 8 1→T 47 2→F 46 0→False:=fun a0 a1 a2=>let u0:=fun f=>k131 a0 f;let u1:=fun f=>k140 a0 f;let u2:=fun f=>k147 f a1;let u3:=fun f=>k226 f a1;let u4:=fun f=>k306 f;let u5:=dne (fun f=>k11 f u0 u2);let u6:=dne (fun f=>k29 u4 f u3);let u7:=dne (fun f=>k59 a2 u1 f);let u8:=fun f=>k142 u5 f;let u9:=fun f=>k223 u6 f;let u10:=fun f=>k242 f u7;k32 u8 u9 u10
  have k427:F 18 0→F 28 0→F 46 0→F 31 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k306 f;let u1:=fun f=>k310 f;let u2:=fun f=>k401 f;let u3:=fun f=>k409 f a0 a1 a2 a3;let u4:=dne (fun f=>k412 f u3 a0 a1);let u5:=dne (fun f=>k423 f u4 u3 a0 a2 a3);let u6:=fun f=>k98 f u5;let u7:=fun f=>k210 f u4;let u8:=fun f=>k222 f u4;let u9:=dne (fun f=>k402 u5 f);let u10:=fun f=>k426 f u9 a2;let u11:=dne (fun f=>k4 u6 u1 f);let u12:=dne (fun f=>k23 a0 f u7);let u13:=fun f=>k78 f u12;let u14:=fun f=>k96 u11 f;let u15:=fun f=>k147 f u9;let u16:=fun f=>k425 f u15 u13 u8 u3 a3;let u17:=dne (fun f=>k9 u16 u10 f);let u18:=dne (fun f=>k29 u0 f u14);let u19:=fun f=>k76 f u17;let u20:=fun f=>k223 u18 f;let u21:=fun f=>k424 u17 f u13 u8 a3;let u22:=dne (fun f=>k1 f u13 u19);let u23:=dne (fun f=>k32 f u20 u21);let u24:=fun f=>k83 u22 f;let u25:=fun f=>k142 f u23;let u26:=dne (fun f=>k11 u25 f u15);let u27:=dne (fun f=>k65 u24 f u2);k149 u26 u27
  have k428:F 20 2→F 14 0→F 6 1→F 16 2→F 45 0→F 42 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k413 f a5 a1 a0;let u1:=dne (fun f=>k22 u0 f a3);let u2:=fun f=>k194 u1 f;let u3:=fun f=>k200 u1 f;let u4:=dne (fun f=>k26 f u2 a0);let u5:=dne (fun f=>k56 a4 u3 f);let u6:=fun f=>k111 f u4;let u7:=fun f=>k118 f u5;k6 u6 a2 u7
  have k429:T 20 2→F 6 1→T 18 0→False:=fun a0 a1 a2=>let u0:=fun f=>k113 f a0;let u1:=fun f=>k222 a0 f;let u2:=dne (fun f=>k352 a2 f u1);let u3:=dne (fun f=>k6 f a1 u0);k108 u3 u2
  have k430:T 14 0→F 26 2→F 10 0→False:=fun a0 a1 a2=>let u0:=fun f=>k151 f a0;let u1:=fun f=>k178 a0 f;let u2:=fun f=>k181 a0 f;let u3:=fun f=>k401 f;let u4:=fun f=>k403 f a1 u0;let u5:=dne (fun f=>k32 u1 u4 f);let u6:=dne (fun f=>k65 u2 f u3);let u7:=fun f=>k144 f u5;let u8:=fun f=>k149 f u6;k11 a2 u8 u7
  have k431:T 6 1→F 45 0→F 19 2→False:=fun a0 a1 a2=>let u0:=fun f=>k117 a0 f;let u1:=dne (fun f=>k406 a0 a2 f);let u2:=dne (fun f=>k56 a1 u0 f);let u3:=fun f=>k303 u2 f;k402 u1 u3
  have k432:F 45 0→F 14 0→F 42 1→F 16 2→F 20 2→F 31 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k401 f;let u1:=dne (fun f=>k428 a4 a1 f a3 a0 a2);let u2:=dne (fun f=>k431 u1 a0 f);let u3:=fun f=>k25 f u2;let u4:=fun f=>k112 u1 f;let u5:=fun f=>k117 u1 f;let u6:=fun f=>k217 u2 f;let u7:=fun f=>k352 f u3 u6;let u8:=dne (fun f=>k26 f u4 a4);let u9:=dne (fun f=>k56 a0 u5 f);let u10:=fun f=>k138 f u9;let u11:=fun f=>k220 u8 f;let u12:=dne (fun f=>k427 u7 u11 f a5);let u13:=dne (fun f=>k37 u11 f u6);let u14:=fun f=>k139 f u12;let u15:=fun f=>k209 f u13;let u16:=fun f=>k251 u13 f;let u17:=dne (fun f=>k9 u14 f u10);let u18:=dne (fun f=>k23 u7 u15 f);let u19:=dne (fun f=>k65 f u16 u0);let u20:=fun f=>k75 f u17;let u21:=fun f=>k79 f u18;let u22:=fun f=>k83 f u19;k1 u22 u20 u21
  have k433:T 19 2→F 45 2→F 28 0→False:=fun a0 a1 a2=>let u0:=fun f=>k25 f a0;let u1:=fun f=>k217 a0 f;let u2:=fun f=>k352 f u0 u1;k412 u1 a1 u2 a2
  have k434:T 8 1→T 47 2→F 14 0→False:=fun a0 a1 a2=>let u0:=fun f=>k131 a0 f;let u1:=fun f=>k147 f a1;let u2:=fun f=>k226 f a1;let u3:=fun f=>k306 f;let u4:=fun f=>k333 a1 f;let u5:=dne (fun f=>k11 f u0 u1);let u6:=dne (fun f=>k29 u3 f u2);let u7:=fun f=>k142 u5 f;let u8:=fun f=>k148 u5 f;let u9:=fun f=>k223 u6 f;let u10:=dne (fun f=>k32 u7 u9 f);let u11:=dne (fun f=>k65 u8 f u4);let u12:=fun f=>k180 f u10;let u13:=fun f=>k182 f u11;k18 a2 u13 u12
  have k435:T 6 1→F 19 2→F 8 0→F 28 0→F 14 0→F 20 2→F 31 0→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k109 a0 f;let u1:=fun f=>k306 f;let u2:=fun f=>k310 f;let u3:=fun f=>k314 f;let u4:=dne (fun f=>k406 a0 a1 f);let u5:=dne (fun f=>k24 f u0 a1);let u6:=fun f=>k98 f u4;let u7:=fun f=>k218 u5 f;let u8:=dne (fun f=>k402 u4 f);let u9:=fun f=>k434 f u8 a4;let u10:=dne (fun f=>k4 u6 u2 f);let u11:=dne (fun f=>k9 a2 u9 f);let u12:=dne (fun f=>k39 u7 u3 f);let u13:=fun f=>k76 f u11;let u14:=fun f=>k96 u10 f;let u15:=fun f=>k212 f u12;let u16:=fun f=>k326 f a6 u13;let u17:=dne (fun f=>k427 u16 a3 f a6);let u18:=dne (fun f=>k23 u16 f u15);let u19:=dne (fun f=>k29 u1 f u14);let u20:=fun f=>k78 f u18;let u21:=fun f=>k223 u19 f;let u22:=fun f=>k240 f u17;let u23:=fun f=>k424 u11 f u20 a5 a6;k32 u22 u21 u23
  have k436:F 47 2→F 6 1→T 45 0→False:=fun a0 a1 a2=>let u0:=fun f=>k402 f a0;k416 a2 a0 a1 u0
  have k437:F 14 0→F 42 1→F 16 2→F 20 2→F 31 0→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k306 f;let u1:=fun f=>k413 f a1 a0 a3;let u2:=dne (fun f=>k432 f a0 a1 a2 a3 a4);let u3:=dne (fun f=>k22 u1 f a2);let u4:=fun f=>k58 u2 f;let u5:=fun f=>k136 f u2;let u6:=fun f=>k194 u3 f;let u7:=dne (fun f=>k26 f u6 a3);let u8:=fun f=>k220 u7 f;let u9:=fun f=>k433 f u4 u8;let u10:=fun f=>k435 f u9 u5 u8 a0 a3 a4;let u11:=dne (fun f=>k436 f u10 u2);let u12:=fun f=>k226 f u11;let u13:=fun f=>k434 f u11 a0;let u14:=dne (fun f=>k9 u5 u13 f);let u15:=dne (fun f=>k29 u0 f u12);let u16:=fun f=>k76 f u14;let u17:=fun f=>k223 u15 f;let u18:=fun f=>k326 f a4 u16;let u19:=dne (fun f=>k412 f u4 u18 u8);let u20:=dne (fun f=>k427 u18 u8 f a4);let u21:=fun f=>k210 f u19;let u22:=fun f=>k240 f u20;let u23:=dne (fun f=>k23 u18 f u21);let u24:=dne (fun f=>k32 u22 u17 f);let u25:=fun f=>k78 f u23;k424 u14 u24 u25 a3 a4
  have k438:F 42 1→F 16 2→F 20 2→F 31 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k401 f;let u1:=dne (fun f=>k437 f a0 a1 a2 a3);let u2:=fun f=>k19 u1 f;let u3:=fun f=>k175 u1 f;let u4:=fun f=>k181 u1 f;let u5:=dne (fun f=>k26 u3 f a2);let u6:=dne (fun f=>k65 u4 f u0);let u7:=fun f=>k84 f u6;let u8:=fun f=>k112 f u5;let u9:=fun f=>k194 f u5;let u10:=fun f=>k334 f u8 a1 u3;let u11:=dne (fun f=>k22 f u9 a1);let u12:=dne (fun f=>k404 u11 u2 f a0);let u13:=dne (fun f=>k418 u12 f u2);let u14:=fun f=>k424 f u12 u7 a2 a3;let u15:=fun f=>k33 f u12;let u16:=fun f=>k159 u13 f;let u17:=dne (fun f=>k430 u1 u16 f);let u18:=fun f=>k130 f u17;let u19:=dne (fun f=>k341 u17 u15 f);let u20:=dne (fun f=>k9 u18 f u14);let u21:=fun f=>k137 u20 f;let u22:=fun f=>k303 f u19;k56 u10 u21 u22
  have k439:T 14 0→F 25 2→F 45 0→F 8 1→F 42 2→F 31 0→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k178 a0 f;let u1:=fun f=>k181 a0 f;let u2:=fun f=>k306 f;let u3:=fun f=>k401 f;let u4:=dne (fun f=>k32 u0 f a1);let u5:=dne (fun f=>k65 u1 f u3);let u6:=fun f=>k84 f u5;let u7:=fun f=>k143 f u4;let u8:=fun f=>k223 f u4;let u9:=fun f=>k417 f a4 u6 a5;let u10:=dne (fun f=>k9 u9 a3 f);let u11:=dne (fun f=>k29 u2 u8 f);let u12:=fun f=>k132 u10 f;let u13:=fun f=>k138 u10 f;let u14:=fun f=>k226 u11 f;let u15:=dne (fun f=>k11 f u7 u12);let u16:=dne (fun f=>k56 a2 f u13);let u17:=fun f=>k145 u15 f;let u18:=fun f=>k302 u16 f;k60 u17 u18 u14
  have k440:T 10 1→F 25 2→F 18 0→F 31 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k143 a0 f;let u1:=fun f=>k149 a0 f;let u2:=fun f=>k401 f;let u3:=dne (fun f=>k32 f u0 a1);let u4:=dne (fun f=>k65 f u1 u2);let u5:=fun f=>k240 u3 f;let u6:=fun f=>k250 f u4;k427 a2 u6 u5 a3
  have k441:T 8 2→F 10 1→F 25 2→F 45 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k132 a0 f;let u1:=fun f=>k138 a0 f;let u2:=fun f=>k306 f;let u3:=dne (fun f=>k11 f a1 u0);let u4:=dne (fun f=>k56 a3 f u1);let u5:=fun f=>k142 u3 f;let u6:=fun f=>k145 u3 f;let u7:=fun f=>k302 u4 f;let u8:=dne (fun f=>k32 u5 f a2);let u9:=dne (fun f=>k60 u6 u7 f);let u10:=fun f=>k223 f u8;let u11:=fun f=>k226 f u9;k29 u2 u10 u11
  have k442:F 16 2→F 20 2→F 31 0→False:=fun a0 a1 a2=>let u0:=fun f=>k315 f;let u1:=fun f=>k401 f;let u2:=dne (fun f=>k438 f a0 a1 a2);let u3:=fun f=>k53 u2 f;let u4:=fun f=>k134 f u2;let u5:=fun f=>k197 f u2;let u6:=fun f=>k246 f u2;let u7:=fun f=>k259 f u2;let u8:=dne (fun f=>k22 f u5 a0);let u9:=dne (fun f=>k40 a2 u7 f);let u10:=fun f=>k82 f u9;let u11:=fun f=>k193 u8 f;let u12:=fun f=>k199 u8 f;let u13:=fun f=>k257 u9 f;let u14:=fun f=>k326 f a2 u10;let u15:=dne (fun f=>k26 u11 f a1);let u16:=dne (fun f=>k46 f u0 u13);let u17:=fun f=>k176 f u15;let u18:=fun f=>k243 f u16;let u19:=dne (fun f=>k34 u18 u6 f);let u20:=fun f=>k159 f u19;let u21:=fun f=>k418 f u20 u17;let u22:=fun f=>k440 f u21 u14 a2;let u23:=fun f=>k441 f u22 u21 u12;let u24:=dne (fun f=>k9 f u4 u23);let u25:=fun f=>k139 u24 f;let u26:=dne (fun f=>k417 u24 u3 f a2);let u27:=dne (fun f=>k427 u14 f u25 a2);let u28:=fun f=>k84 u26 f;let u29:=fun f=>k250 u27 f;k65 u29 u28 u1
  have k443:T 8 0→F 18 0→F 42 2→F 31 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k139 a0 f;let u1:=fun f=>k401 f;let u2:=dne (fun f=>k417 a0 a2 f a3);let u3:=dne (fun f=>k427 a1 f u0 a3);let u4:=fun f=>k84 u2 f;let u5:=fun f=>k250 u3 f;k65 u5 u4 u1
  have k444:T 47 2→F 10 1→F 25 2→False:=fun a0 a1 a2=>let u0:=fun f=>k147 f a0;let u1:=fun f=>k226 f a0;let u2:=fun f=>k306 f;let u3:=dne (fun f=>k11 f a1 u0);let u4:=dne (fun f=>k29 u2 f u1);let u5:=fun f=>k142 u3 f;let u6:=fun f=>k223 u4 f;k32 u5 u6 a2
  have k445:F 45 0→F 8 0→F 10 1→F 25 2→F 45 2→False:=fun a0 a1 a2 a3 a4=>let u0:=dne (fun f=>k56 a0 f a4);let u1:=fun f=>k137 f u0;let u2:=fun f=>k441 f a2 a3 a0;k9 a1 u1 u2
  have k446:T 45 0→F 47 2→T 16 2→False:=fun a0 a1 a2=>let u0:=fun f=>k57 a0 f;let u1:=fun f=>k58 a0 f;let u2:=fun f=>k402 f a1;let u3:=dne (fun f=>k416 a0 a1 f u2);let u4:=fun f=>k7 u3 f;let u5:=dne (fun f=>k343 a2 u4 u0 f);let u6:=dne (fun f=>k406 u3 f u2);let u7:=dne (fun f=>k433 u6 u1 f);k220 u5 u7
  have k447:T 8 0→F 42 2→F 31 0→False:=fun a0 a1 a2=>let u0:=dne (fun f=>k417 a0 a1 f a2);let u1:=dne (fun f=>k443 a0 f a1 a2);let u2:=fun f=>k2 u0 f;k326 u1 a2 u2
  have k448:F 10 1→F 25 2→F 8 0→T 16 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k201 a3 f;let u1:=fun f=>k444 f a0 a1;let u2:=dne (fun f=>k445 f a2 a0 a1 u0);k446 u2 u1 a3
  have k449:F 25 2→T 16 2→F 31 0→False:=fun a0 a1 a2=>let u0:=fun f=>k198 a1 f;let u1:=fun f=>k447 f u0 a2;let u2:=dne (fun f=>k448 f a0 u1 a1);let u3:=fun f=>k131 f u2;let u4:=dne (fun f=>k440 u2 a0 f a2);let u5:=dne (fun f=>k9 u1 u3 f);let u6:=fun f=>k76 f u5;k326 u4 a2 u6
  have k450:F 20 2→F 31 0→False:=fun a0 a1=>let u0:=fun f=>k401 f;let u1:=dne (fun f=>k442 f a0 a1);let u2:=dne (fun f=>k449 f u1 a1);let u3:=fun f=>k144 f u2;let u4:=fun f=>k156 f u1;let u5:=fun f=>k198 u1 f;let u6:=fun f=>k201 u1 f;let u7:=dne (fun f=>k418 u2 u4 f);let u8:=fun f=>k447 f u5 a1;let u9:=fun f=>k176 u7 f;let u10:=fun f=>k182 u7 f;let u11:=dne (fun f=>k26 f u9 a0);let u12:=dne (fun f=>k65 f u10 u0);let u13:=fun f=>k148 f u12;let u14:=fun f=>k220 u11 f;let u15:=dne (fun f=>k11 u13 f u3);let u16:=fun f=>k131 f u15;let u17:=dne (fun f=>k9 u8 u16 f);let u18:=fun f=>k76 f u17;let u19:=fun f=>k326 f a1 u18;let u20:=dne (fun f=>k412 f u6 u19 u14);let u21:=dne (fun f=>k424 u17 u2 f a0 a1);let u22:=fun f=>k78 u21 f;let u23:=fun f=>k210 f u20;k23 u19 u22 u23
  have k451:T 8 2→F 28 0→F 31 0→False:=fun a0 a1 a2=>let u0:=fun f=>k76 f a0;let u1:=fun f=>k138 a0 f;let u2:=fun f=>k326 f a2 u0;let u3:=dne (fun f=>k412 f u1 u2 a1);let u4:=dne (fun f=>k450 f a2);k222 u4 u3
  have k452:T 10 1→F 31 0→False:=fun a0 a1=>let u0:=fun f=>k131 f a0;let u1:=fun f=>k149 a0 f;let u2:=fun f=>k401 f;let u3:=dne (fun f=>k450 f a1);let u4:=dne (fun f=>k65 f u1 u2);let u5:=fun f=>k222 u3 f;let u6:=fun f=>k250 f u4;let u7:=fun f=>k451 f u6 a1;let u8:=dne (fun f=>k9 f u0 u7);let u9:=fun f=>k136 u8 f;let u10:=fun f=>k139 u8 f;let u11:=dne (fun f=>k427 f u6 u10 a1);let u12:=dne (fun f=>k429 u3 f u11);let u13:=dne (fun f=>k431 u12 u9 f);let u14:=fun f=>k25 f u13;k352 u11 u14 u5
  have k453:T 42 1→F 26 2→F 31 0→False:=fun a0 a1 a2=>let u0:=fun f=>k246 f a0;let u1:=fun f=>k259 f a0;let u2:=fun f=>k315 f;let u3:=dne (fun f=>k34 f u0 a1);let u4:=dne (fun f=>k40 a2 u1 f);let u5:=fun f=>k243 u3 f;let u6:=fun f=>k257 u4 f;k46 u5 u2 u6
  have k454:T 45 0→F 19 0→F 29 2→T 20 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k27 f a3;let u1:=fun f=>k116 f a0;let u2:=fun f=>k195 f a3;let u3:=fun f=>k327 f u1 a2;let u4:=dne (fun f=>k334 a0 f u2 u0);let u5:=dne (fun f=>k24 a1 f u3);k109 u4 u5
  have k455:T 25 2→F 31 0→False:=fun a0 a1=>let u0:=fun f=>k33 f a0;let u1:=fun f=>k144 f a0;let u2:=fun f=>k401 f;let u3:=dne (fun f=>k450 f a1);let u4:=fun f=>k452 f a1;let u5:=dne (fun f=>k11 f u4 u1);let u6:=fun f=>k130 f u5;let u7:=fun f=>k148 u5 f;let u8:=fun f=>k195 f u3;let u9:=fun f=>k222 u3 f;let u10:=dne (fun f=>k341 u5 u0 f);let u11:=dne (fun f=>k65 u7 f u2);let u12:=fun f=>k182 f u11;let u13:=fun f=>k251 f u11;let u14:=fun f=>k255 f u10;let u15:=fun f=>k303 f u10;let u16:=dne (fun f=>k418 a0 f u12);let u17:=dne (fun f=>k37 f u13 u9);let u18:=fun f=>k159 u16 f;let u19:=fun f=>k215 f u17;let u20:=fun f=>k453 f u18 a1;let u21:=fun f=>k454 f u19 u14 u3;let u22:=dne (fun f=>k56 u21 f u15);let u23:=fun f=>k137 f u22;let u24:=fun f=>k200 f u22;let u25:=dne (fun f=>k9 u6 u23 f);let u26:=dne (fun f=>k22 f u24 u8);let u27:=fun f=>k135 u25 f;let u28:=fun f=>k196 u26 f;k52 u28 u20 u27
  have k456:F 14 1→F 31 0→False:=fun a0 a1=>let u0:=fun f=>k400 f;let u1:=dne (fun f=>k450 f a1);let u2:=fun f=>k455 f a1;let u3:=fun f=>k177 f u1;let u4:=fun f=>k195 f u1;let u5:=dne (fun f=>k18 f a0 u3);let u6:=fun f=>k151 f u5;let u7:=fun f=>k178 u5 f;let u8:=dne (fun f=>k32 u7 f u2);let u9:=dne (fun f=>k338 u8 f u0 u3);let u10:=fun f=>k159 f u9;let u11:=fun f=>k247 u9 f;let u12:=dne (fun f=>k12 u6 f u10);let u13:=fun f=>k155 u12 f;let u14:=dne (fun f=>k22 f u13 u4);let u15:=fun f=>k199 u14 f;let u16:=dne (fun f=>k404 u14 a0 u2 f);let u17:=dne (fun f=>k439 u5 u2 u15 f u11 a1);k134 u17 u16
  have k457:F 31 0→False:=fun a0=>let u0:=fun f=>k401 f;let u1:=dne (fun f=>k450 f a0);let u2:=fun f=>k452 f a0;let u3:=fun f=>k455 f a0;let u4:=dne (fun f=>k456 f a0);let u5:=fun f=>k179 u4 f;let u6:=fun f=>k182 u4 f;let u7:=fun f=>k222 u1 f;let u8:=fun f=>k444 f u2 u3;let u9:=dne (fun f=>k32 f u5 u3);let u10:=dne (fun f=>k65 f u6 u0);let u11:=fun f=>k240 u9 f;let u12:=fun f=>k250 f u10;let u13:=fun f=>k402 f u8;let u14:=dne (fun f=>k427 f u12 u11 a0);let u15:=dne (fun f=>k429 u1 f u14);let u16:=dne (fun f=>k352 u14 f u7);let u17:=dne (fun f=>k406 u15 f u13);k25 u16 u17
  have k458:T 2 0→False:=fun a0=>let u0:=fun f=>k80 a0 f;k457 u0
  have k459:T 27 0→False:=fun a0=>let u0:=fun f=>k248 a0 f;k457 u0
  have k460:T 42 0→False:=fun a0=>let u0:=fun f=>k258 f a0;k457 u0
  have k461:F 27 2→False:=fun a0=>let u0:=fun f=>k313 f;let u1:=fun f=>k459 f;k36 u1 u0 a0
  have k462:T 18 2→False:=fun a0=>let u0:=fun f=>k207 a0 f;k461 u0
  have k463:T 26 2→False:=fun a0=>let u0:=fun f=>k35 f a0;let u1:=fun f=>k247 a0 f;let u2:=fun f=>k330 f u0 u1;k457 u2
  have k464:T 52 0→F 14 2→F 20 0→F 45 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k181 f a0;let u1:=fun f=>k250 f a0;let u2:=fun f=>k462 f;let u3:=dne (fun f=>k18 u0 f a1);let u4:=fun f=>k176 u3 f;let u5:=dne (fun f=>k26 a2 u4 f);let u6:=fun f=>k222 u5 f;let u7:=dne (fun f=>k37 u1 f u6);let u8:=fun f=>k209 f u7;let u9:=dne (fun f=>k23 f u8 u2);let u10:=dne (fun f=>k352 u9 f u6);let u11:=dne (fun f=>k429 u5 f u9);let u12:=dne (fun f=>k431 u11 a3 f);k25 u10 u12
  have k465:F 42 2→F 16 2→F 45 0→False:=fun a0 a1 a2=>let u0:=fun f=>k311 f;let u1:=fun f=>k400 f;let u2:=fun f=>k401 f;let u3:=dne (fun f=>k457 f);let u4:=fun f=>k458 f;let u5:=fun f=>k460 f;let u6:=fun f=>k463 f;let u7:=dne (fun f=>k52 u5 f a0);let u8:=fun f=>k134 f u7;let u9:=fun f=>k197 f u7;let u10:=dne (fun f=>k330 u3 f a0);let u11:=dne (fun f=>k22 f u9 a1);let u12:=fun f=>k154 f u11;let u13:=fun f=>k193 u11 f;let u14:=fun f=>k228 f u10;let u15:=dne (fun f=>k30 u14 u0 f);let u16:=fun f=>k231 u15 f;let u17:=dne (fun f=>k55 u1 f u16);let u18:=fun f=>k160 f u17;let u19:=dne (fun f=>k12 u12 u18 f);let u20:=fun f=>k153 u19 f;let u21:=fun f=>k464 f u20 u13 a2;let u22:=dne (fun f=>k65 u21 f u2);let u23:=fun f=>k84 f u22;let u24:=fun f=>k182 f u22;let u25:=dne (fun f=>k1 u4 u23 f);let u26:=dne (fun f=>k18 f u24 u20);let u27:=fun f=>k76 u25 f;let u28:=dne (fun f=>k430 u26 u6 f);let u29:=dne (fun f=>k9 f u8 u27);k130 u29 u28
  have k466:T 10 0→F 25 1→F 8 2→F 46 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k130 f a0;let u1:=dne (fun f=>k341 a0 a1 f);let u2:=fun f=>k426 f u1 a3;k9 u0 u2 a2
  have k467:T 11 2→F 16 2→F 45 0→F 46 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k13 f a0;let u1:=fun f=>k153 a0 f;let u2:=fun f=>k159 a0 f;let u3:=fun f=>k401 f;let u4:=fun f=>k403 f u2 u0;let u5:=fun f=>k462 f;let u6:=dne (fun f=>k465 f a1 a2);let u7:=fun f=>k53 f u6;let u8:=fun f=>k135 f u6;let u9:=fun f=>k466 f u4 u8 a3;let u10:=fun f=>k430 f u2 u9;let u11:=dne (fun f=>k18 u10 f u1);let u12:=fun f=>k182 u11 f;let u13:=dne (fun f=>k65 f u12 u3);let u14:=fun f=>k250 f u13;let u15:=dne (fun f=>k464 u13 u1 f a2);let u16:=fun f=>k27 u15 f;let u17:=dne (fun f=>k428 u16 u10 f a1 a2 u7);let u18:=dne (fun f=>k431 u17 a2 f);let u19:=fun f=>k25 f u18;let u20:=fun f=>k217 u18 f;let u21:=fun f=>k352 f u19 u20;let u22:=dne (fun f=>k23 u21 f u5);let u23:=dne (fun f=>k37 u14 f u20);k209 u22 u23
  have k468:T 11 1→F 11 2→F 42 1→F 16 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k152 a0 f;let u1:=fun f=>k155 a0 f;let u2:=fun f=>k418 f a1 u0;let u3:=dne (fun f=>k22 f u1 a3);k404 u3 u0 u2 a2
  have k469:F 20 2→F 14 0→F 20 1→F 16 2→F 45 0→False:=fun a0 a1 a2 a3 a4=>let u0:=dne (fun f=>k26 f a2 a0);let u1:=fun f=>k220 u0 f;let u2:=fun f=>k462 f;let u3:=dne (fun f=>k465 f a3 a4);let u4:=fun f=>k53 f u3;let u5:=dne (fun f=>k428 a0 a1 f a3 a4 u4);let u6:=dne (fun f=>k431 u5 a4 f);let u7:=fun f=>k25 f u6;let u8:=fun f=>k217 u6 f;let u9:=fun f=>k352 f u7 u8;let u10:=dne (fun f=>k23 u9 f u2);let u11:=dne (fun f=>k37 u1 f u8);k209 u10 u11
  have k470:F 14 0→F 20 1→F 16 2→F 45 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k401 f;let u1:=dne (fun f=>k469 f a0 a1 a2 a3);let u2:=fun f=>k27 f u1;let u3:=fun f=>k177 f u1;let u4:=fun f=>k464 f u3 u2 a3;let u5:=dne (fun f=>k18 a0 f u3);let u6:=dne (fun f=>k65 u4 f u0);k182 u5 u6
  have k471:F 16 2→F 45 0→F 46 0→False:=fun a0 a1 a2=>let u0:=dne (fun f=>k465 f a0 a1);let u1:=fun f=>k467 f a0 a1 a2;let u2:=fun f=>k53 f u0;let u3:=fun f=>k468 f u1 u2 a0;let u4:=dne (fun f=>k12 f u3 u1);let u5:=fun f=>k151 u4 f;let u6:=fun f=>k154 u4 f;let u7:=dne (fun f=>k470 u5 f a0 a1);let u8:=dne (fun f=>k22 u6 f a0);k194 u8 u7
  have k472:T 16 2→False:=fun a0=>let u0:=fun f=>k156 f a0;let u1:=fun f=>k195 a0 f;let u2:=fun f=>k198 a0 f;let u3:=fun f=>k311 f;let u4:=fun f=>k400 f;let u5:=dne (fun f=>k450 u1 f);let u6:=dne (fun f=>k330 u5 f u2);let u7:=fun f=>k157 f u6;let u8:=fun f=>k228 f u6;let u9:=dne (fun f=>k12 u7 f u0);let u10:=dne (fun f=>k30 u8 u3 f);let u11:=fun f=>k160 u9 f;let u12:=fun f=>k231 u10 f;k55 u4 u11 u12
  have k473:F 46 0→False:=fun a0=>let u0:=fun f=>k400 f;let u1:=fun f=>k401 f;let u2:=fun f=>k460 f;let u3:=fun f=>k463 f;let u4:=fun f=>k472 f;let u5:=dne (fun f=>k471 u4 f a0);let u6:=fun f=>k58 u5 f;let u7:=fun f=>k136 f u5;let u8:=fun f=>k199 f u5;let u9:=dne (fun f=>k22 u8 f u4);let u10:=fun f=>k194 u9 f;let u11:=fun f=>k197 u9 f;let u12:=dne (fun f=>k52 u2 u11 f);let u13:=fun f=>k135 f u12;let u14:=dne (fun f=>k9 u7 f u13);let u15:=fun f=>k426 u14 f a0;let u16:=dne (fun f=>k436 u15 f u5);let u17:=fun f=>k402 f u15;let u18:=dne (fun f=>k406 u16 f u17);let u19:=dne (fun f=>k433 u18 u6 f);let u20:=fun f=>k220 f u19;let u21:=fun f=>k250 u19 f;let u22:=dne (fun f=>k26 u20 u10 f);let u23:=dne (fun f=>k65 u21 f u1);let u24:=fun f=>k177 f u22;let u25:=fun f=>k182 f u23;let u26:=fun f=>k338 f u3 u0 u24;let u27:=fun f=>k341 f u26 u15;let u28:=fun f=>k430 f u3 u27;k18 u28 u25 u24
  have k474:T 8 0→False:=fun a0=>let u0:=fun f=>k136 a0 f;let u1:=fun f=>k139 a0 f;let u2:=dne (fun f=>k471 f u0 u1);k472 u2
  have k475:T 25 0→False:=fun a0=>let u0:=fun f=>k240 a0 f;k473 u0
  have k476:T 14 0→T 45 0→False:=fun a0 a1=>let u0:=fun f=>k20 a0 f;let u1:=fun f=>k175 a0 f;let u2:=fun f=>k181 a0 f;let u3:=fun f=>k199 f a1;let u4:=fun f=>k400 f;let u5:=fun f=>k401 f;let u6:=fun f=>k463 f;let u7:=fun f=>k472 f;let u8:=dne (fun f=>k22 u3 f u7);let u9:=dne (fun f=>k65 u2 f u5);let u10:=fun f=>k194 u8 f;let u11:=fun f=>k251 f u9;let u12:=fun f=>k338 f u6 u4 u0;let u13:=dne (fun f=>k430 a0 u6 f);let u14:=dne (fun f=>k26 u1 u10 f);let u15:=fun f=>k222 u14 f;let u16:=dne (fun f=>k341 u13 u12 f);let u17:=dne (fun f=>k37 f u11 u15);let u18:=fun f=>k215 f u17;let u19:=fun f=>k255 f u16;k454 a1 u18 u19 u14
  have k477:T 45 0→False:=fun a0=>let u0:=fun f=>k58 a0 f;let u1:=fun f=>k136 f a0;let u2:=fun f=>k199 f a0;let u3:=fun f=>k301 a0 f;let u4:=fun f=>k306 f;let u5:=fun f=>k400 f;let u6:=fun f=>k460 f;let u7:=fun f=>k463 f;let u8:=fun f=>k472 f;let u9:=fun f=>k475 f;let u10:=fun f=>k476 f a0;let u11:=dne (fun f=>k22 u2 f u8);let u12:=fun f=>k194 u11 f;let u13:=fun f=>k197 u11 f;let u14:=dne (fun f=>k52 u6 u13 f);let u15:=fun f=>k135 f u14;let u16:=dne (fun f=>k9 u1 f u15);let u17:=fun f=>k434 u16 f u10;let u18:=dne (fun f=>k436 u17 f a0);let u19:=dne (fun f=>k60 u3 f u17);let u20:=fun f=>k225 f u19;let u21:=fun f=>k402 f u17;let u22:=dne (fun f=>k406 u18 f u21);let u23:=dne (fun f=>k433 u22 u0 f);let u24:=dne (fun f=>k29 u4 u20 f);let u25:=fun f=>k220 f u23;let u26:=fun f=>k224 u24 f;let u27:=dne (fun f=>k26 u25 u12 f);let u28:=dne (fun f=>k32 u9 f u26);let u29:=fun f=>k177 f u27;k338 u28 u7 u5 u29
  have k478:F 42 2→False:=fun a0=>let u0:=fun f=>k472 f;let u1:=fun f=>k477 f;k465 a0 u0 u1
  have k479:T 42 1→False:=fun a0=>let u0:=fun f=>k53 a0 f;k478 u0
  have k480:T 8 2→False:=fun a0=>let u0:=fun f=>k135 a0 f;k478 u0
  have k481:F 8 1→False:=fun a0=>let u0:=fun f=>k474 f;let u1:=fun f=>k480 f;k9 u0 a0 u1
  have k482:T 45 1→False:=fun a0=>let u0:=fun f=>k137 f a0;k481 u0
  have k483:F 45 2→False:=fun a0=>let u0:=fun f=>k477 f;let u1:=fun f=>k482 f;k56 u0 u1 a0
  have k484:T 47 2→False:=fun a0=>let u0:=fun f=>k303 f a0;k483 u0
  have k485:F 14 0→False:=fun a0=>let u0:=fun f=>k472 f;let u1:=fun f=>k477 f;let u2:=fun f=>k479 f;let u3:=dne (fun f=>k470 a0 f u0 u1);let u4:=fun f=>k28 u3 f;let u5:=fun f=>k112 f u3;k428 u4 a0 u5 u0 u1 u2
  have k486:T 14 2→False:=fun a0=>let u0:=fun f=>k20 f a0;k485 u0
  have k487:F 10 0→False:=fun a0=>let u0:=fun f=>k463 f;let u1:=dne (fun f=>k485 f);k430 u1 u0 a0
  have k488:T 25 1→False:=fun a0=>let u0:=fun f=>k400 f;let u1:=fun f=>k463 f;let u2:=fun f=>k486 f;k338 a0 u1 u0 u2
  have k489:False:=let u0:=fun f=>k484 f;let u1:=dne (fun f=>k487 f);let u2:=fun f=>k488 f;k341 u1 u2 u0
  exact k489
