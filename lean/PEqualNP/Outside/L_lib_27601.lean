theorem PEqualNP.Outside.L_lib_27601 : (∀ (E : List (Nat × Nat)),
  E = [(0, 10), (0, 20), (0, 24), (0, 28), (1, 3), (1, 4), (1, 12), (1, 40), (2, 23), (2, 27), (2, 34), (2, 43), (3, 29), (3, 36), (3, 47), (4, 15), (4, 42), (5, 7), (5, 15), (5, 31), (6, 13), (6, 23), (6, 38), (6, 48), (7, 13), (7, 23), (7, 34), (8, 20), (8, 26), (8, 44), (8, 49), (9, 15), (9, 39), (9, 44), (10, 15), (10, 38), (11, 13), (11, 21), (11, 35), (11, 48), (12, 25), (12, 47), (13, 31), (14, 15), (14, 21), (14, 39), (15, 16), (15, 17), (15, 27), (15, 28), (15, 33), (15, 34), (15, 37), (15, 41), (16, 32), (16, 45), (17, 26), (17, 44), (18, 22), (18, 39), (18, 44), (18, 49), (19, 25), (19, 40), (19, 47), (20, 32), (20, 43), (21, 30), (21, 33), (22, 30), (22, 45), (22, 46), (23, 24), (24, 38), (24, 43), (25, 29), (25, 36), (25, 45), (25, 46), (26, 27), (26, 43), (28, 32), (29, 42), (30, 35), (30, 39), (31, 35), (31, 37), (32, 49), (33, 48), (35, 46), (36, 40), (37, 46), (38, 41), (40, 42), (41, 48), (42, 47), (45, 49)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 4) (col 15) (col v)
  let T : Nat → Fin 3 → Prop := fun v k => c v = k
  let F : Nat → Fin 3 → Prop := fun v k => c v ≠ k
  have e0:c 0≠c 10:=perm_ne he15 he0
  have e1:c 0≠c 20:=perm_ne he15 he1
  have e2:c 0≠c 24:=perm_ne he15 he2
  have e3:c 0≠c 28:=perm_ne he15 he3
  have e4:c 1≠c 3:=perm_ne he15 he4
  have e5:c 1≠c 4:=perm_ne he15 he5
  have e6:c 1≠c 12:=perm_ne he15 he6
  have e7:c 1≠c 40:=perm_ne he15 he7
  have e8:c 2≠c 23:=perm_ne he15 he8
  have e9:c 2≠c 27:=perm_ne he15 he9
  have e10:c 2≠c 34:=perm_ne he15 he10
  have e11:c 2≠c 43:=perm_ne he15 he11
  have e12:c 3≠c 29:=perm_ne he15 he12
  have e13:c 3≠c 36:=perm_ne he15 he13
  have e14:c 3≠c 47:=perm_ne he15 he14
  have e15:c 4≠c 15:=perm_ne he15 he15
  have e16:c 4≠c 42:=perm_ne he15 he16
  have e17:c 5≠c 7:=perm_ne he15 he17
  have e18:c 5≠c 15:=perm_ne he15 he18
  have e19:c 5≠c 31:=perm_ne he15 he19
  have e20:c 6≠c 13:=perm_ne he15 he20
  have e21:c 6≠c 23:=perm_ne he15 he21
  have e22:c 6≠c 38:=perm_ne he15 he22
  have e23:c 6≠c 48:=perm_ne he15 he23
  have e24:c 7≠c 13:=perm_ne he15 he24
  have e25:c 7≠c 23:=perm_ne he15 he25
  have e26:c 7≠c 34:=perm_ne he15 he26
  have e27:c 8≠c 20:=perm_ne he15 he27
  have e28:c 8≠c 26:=perm_ne he15 he28
  have e29:c 8≠c 44:=perm_ne he15 he29
  have e30:c 8≠c 49:=perm_ne he15 he30
  have e31:c 9≠c 15:=perm_ne he15 he31
  have e32:c 9≠c 39:=perm_ne he15 he32
  have e33:c 9≠c 44:=perm_ne he15 he33
  have e34:c 10≠c 15:=perm_ne he15 he34
  have e35:c 10≠c 38:=perm_ne he15 he35
  have e36:c 11≠c 13:=perm_ne he15 he36
  have e37:c 11≠c 21:=perm_ne he15 he37
  have e38:c 11≠c 35:=perm_ne he15 he38
  have e39:c 11≠c 48:=perm_ne he15 he39
  have e40:c 12≠c 25:=perm_ne he15 he40
  have e41:c 12≠c 47:=perm_ne he15 he41
  have e42:c 13≠c 31:=perm_ne he15 he42
  have e43:c 14≠c 15:=perm_ne he15 he43
  have e44:c 14≠c 21:=perm_ne he15 he44
  have e45:c 14≠c 39:=perm_ne he15 he45
  have e46:c 15≠c 16:=perm_ne he15 he46
  have e47:c 15≠c 17:=perm_ne he15 he47
  have e48:c 15≠c 27:=perm_ne he15 he48
  have e49:c 15≠c 28:=perm_ne he15 he49
  have e50:c 15≠c 33:=perm_ne he15 he50
  have e51:c 15≠c 34:=perm_ne he15 he51
  have e52:c 15≠c 37:=perm_ne he15 he52
  have e53:c 15≠c 41:=perm_ne he15 he53
  have e54:c 16≠c 32:=perm_ne he15 he54
  have e55:c 16≠c 45:=perm_ne he15 he55
  have e56:c 17≠c 26:=perm_ne he15 he56
  have e57:c 17≠c 44:=perm_ne he15 he57
  have e58:c 18≠c 22:=perm_ne he15 he58
  have e59:c 18≠c 39:=perm_ne he15 he59
  have e60:c 18≠c 44:=perm_ne he15 he60
  have e61:c 18≠c 49:=perm_ne he15 he61
  have e62:c 19≠c 25:=perm_ne he15 he62
  have e63:c 19≠c 40:=perm_ne he15 he63
  have e64:c 19≠c 47:=perm_ne he15 he64
  have e65:c 20≠c 32:=perm_ne he15 he65
  have e66:c 20≠c 43:=perm_ne he15 he66
  have e67:c 21≠c 30:=perm_ne he15 he67
  have e68:c 21≠c 33:=perm_ne he15 he68
  have e69:c 22≠c 30:=perm_ne he15 he69
  have e70:c 22≠c 45:=perm_ne he15 he70
  have e71:c 22≠c 46:=perm_ne he15 he71
  have e72:c 23≠c 24:=perm_ne he15 he72
  have e73:c 24≠c 38:=perm_ne he15 he73
  have e74:c 24≠c 43:=perm_ne he15 he74
  have e75:c 25≠c 29:=perm_ne he15 he75
  have e76:c 25≠c 36:=perm_ne he15 he76
  have e77:c 25≠c 45:=perm_ne he15 he77
  have e78:c 25≠c 46:=perm_ne he15 he78
  have e79:c 26≠c 27:=perm_ne he15 he79
  have e80:c 26≠c 43:=perm_ne he15 he80
  have e81:c 28≠c 32:=perm_ne he15 he81
  have e82:c 29≠c 42:=perm_ne he15 he82
  have e83:c 30≠c 35:=perm_ne he15 he83
  have e84:c 30≠c 39:=perm_ne he15 he84
  have e85:c 31≠c 35:=perm_ne he15 he85
  have e86:c 31≠c 37:=perm_ne he15 he86
  have e87:c 32≠c 49:=perm_ne he15 he87
  have e88:c 33≠c 48:=perm_ne he15 he88
  have e89:c 35≠c 46:=perm_ne he15 he89
  have e90:c 36≠c 40:=perm_ne he15 he90
  have e91:c 37≠c 46:=perm_ne he15 he91
  have e92:c 38≠c 41:=perm_ne he15 he92
  have e93:c 40≠c 42:=perm_ne he15 he93
  have e94:c 41≠c 48:=perm_ne he15 he94
  have e95:c 42≠c 47:=perm_ne he15 he95
  have e96:c 45≠c 49:=perm_ne he15 he96
  have hu0 : c 4 = 0 := perm_a _ _
  have hv0 : c 15 = 1 := perm_b he15
  have k0:F 0 0→F 0 1→F 0 2→False:=@B (c 0)
  have k1:T 0 0→T 0 2→False:=fun a b=>n02 (a.symm.trans b)
  have k2:F 1 0→F 1 1→F 1 2→False:=@B (c 1)
  have k3:F 2 0→F 2 1→F 2 2→False:=@B (c 2)
  have k4:T 2 0→T 2 2→False:=fun a b=>n02 (a.symm.trans b)
  have k5:F 3 0→F 3 1→F 3 2→False:=@B (c 3)
  have k6:F 5 0→F 5 1→F 5 2→False:=@B (c 5)
  have k7:F 6 0→F 6 1→F 6 2→False:=@B (c 6)
  have k8:F 7 0→F 7 1→F 7 2→False:=@B (c 7)
  have k9:T 7 0→T 7 2→False:=fun a b=>n02 (a.symm.trans b)
  have k10:F 8 0→F 8 1→F 8 2→False:=@B (c 8)
  have k11:T 8 1→T 8 2→False:=fun a b=>n12 (a.symm.trans b)
  have k12:F 9 0→F 9 1→F 9 2→False:=@B (c 9)
  have k13:F 10 0→F 10 1→F 10 2→False:=@B (c 10)
  have k14:F 11 0→F 11 1→F 11 2→False:=@B (c 11)
  have k15:F 12 0→F 12 1→F 12 2→False:=@B (c 12)
  have k16:F 13 0→F 13 1→F 13 2→False:=@B (c 13)
  have k17:T 13 1→T 13 2→False:=fun a b=>n12 (a.symm.trans b)
  have k18:F 14 0→F 14 1→F 14 2→False:=@B (c 14)
  have k19:F 16 0→F 16 1→F 16 2→False:=@B (c 16)
  have k20:F 17 0→F 17 1→F 17 2→False:=@B (c 17)
  have k21:F 18 0→F 18 1→F 18 2→False:=@B (c 18)
  have k22:F 19 0→F 19 1→F 19 2→False:=@B (c 19)
  have k23:F 20 0→F 20 1→F 20 2→False:=@B (c 20)
  have k24:T 20 1→T 20 2→False:=fun a b=>n12 (a.symm.trans b)
  have k25:F 21 0→F 21 1→F 21 2→False:=@B (c 21)
  have k26:F 22 0→F 22 1→F 22 2→False:=@B (c 22)
  have k27:F 23 0→F 23 1→F 23 2→False:=@B (c 23)
  have k28:F 24 0→F 24 1→F 24 2→False:=@B (c 24)
  have k29:F 25 0→F 25 1→F 25 2→False:=@B (c 25)
  have k30:F 26 0→F 26 1→F 26 2→False:=@B (c 26)
  have k31:T 26 0→T 26 2→False:=fun a b=>n02 (a.symm.trans b)
  have k32:F 27 0→F 27 1→F 27 2→False:=@B (c 27)
  have k33:F 28 0→F 28 1→F 28 2→False:=@B (c 28)
  have k34:F 29 0→F 29 1→F 29 2→False:=@B (c 29)
  have k35:F 30 0→F 30 1→F 30 2→False:=@B (c 30)
  have k36:F 31 0→F 31 1→F 31 2→False:=@B (c 31)
  have k37:T 31 0→T 31 2→False:=fun a b=>n02 (a.symm.trans b)
  have k38:F 32 0→F 32 1→F 32 2→False:=@B (c 32)
  have k39:F 33 0→F 33 1→F 33 2→False:=@B (c 33)
  have k40:F 34 0→F 34 1→F 34 2→False:=@B (c 34)
  have k41:F 35 0→F 35 1→F 35 2→False:=@B (c 35)
  have k42:T 35 0→T 35 2→False:=fun a b=>n02 (a.symm.trans b)
  have k43:T 35 1→T 35 2→False:=fun a b=>n12 (a.symm.trans b)
  have k44:F 36 0→F 36 1→F 36 2→False:=@B (c 36)
  have k45:F 37 0→F 37 1→F 37 2→False:=@B (c 37)
  have k46:F 38 0→F 38 1→F 38 2→False:=@B (c 38)
  have k47:F 39 0→F 39 1→F 39 2→False:=@B (c 39)
  have k48:T 39 0→T 39 1→False:=fun a b=>n01 (a.symm.trans b)
  have k49:T 39 0→T 39 2→False:=fun a b=>n02 (a.symm.trans b)
  have k50:F 40 0→F 40 1→F 40 2→False:=@B (c 40)
  have k51:F 41 0→F 41 1→F 41 2→False:=@B (c 41)
  have k52:F 42 0→F 42 1→F 42 2→False:=@B (c 42)
  have k53:F 43 0→F 43 1→F 43 2→False:=@B (c 43)
  have k54:F 44 0→F 44 1→F 44 2→False:=@B (c 44)
  have k55:F 45 0→F 45 1→F 45 2→False:=@B (c 45)
  have k56:F 46 0→F 46 1→F 46 2→False:=@B (c 46)
  have k57:F 47 0→F 47 1→F 47 2→False:=@B (c 47)
  have k58:F 48 0→F 48 1→F 48 2→False:=@B (c 48)
  have k59:F 49 0→F 49 1→F 49 2→False:=@B (c 49)
  have k60:T 0 0→T 10 0→False:=fun u v=>e0 (u.trans v.symm)
  have k61:T 0 2→T 10 2→False:=fun u v=>e0 (u.trans v.symm)
  have k62:T 0 0→T 20 0→False:=fun u v=>e1 (u.trans v.symm)
  have k63:T 0 1→T 20 1→False:=fun u v=>e1 (u.trans v.symm)
  have k64:T 0 2→T 20 2→False:=fun u v=>e1 (u.trans v.symm)
  have k65:T 0 0→T 24 0→False:=fun u v=>e2 (u.trans v.symm)
  have k66:T 0 1→T 24 1→False:=fun u v=>e2 (u.trans v.symm)
  have k67:T 0 2→T 24 2→False:=fun u v=>e2 (u.trans v.symm)
  have k68:T 0 0→T 28 0→False:=fun u v=>e3 (u.trans v.symm)
  have k69:T 0 2→T 28 2→False:=fun u v=>e3 (u.trans v.symm)
  have k70:T 1 1→T 3 1→False:=fun u v=>e4 (u.trans v.symm)
  have k71:T 1 2→T 3 2→False:=fun u v=>e4 (u.trans v.symm)
  have k72:T 1 0→T 4 0→False:=fun u v=>e5 (u.trans v.symm)
  have k73:T 1 1→T 12 1→False:=fun u v=>e6 (u.trans v.symm)
  have k74:T 1 2→T 12 2→False:=fun u v=>e6 (u.trans v.symm)
  have k75:T 1 1→T 40 1→False:=fun u v=>e7 (u.trans v.symm)
  have k76:T 1 2→T 40 2→False:=fun u v=>e7 (u.trans v.symm)
  have k77:T 2 0→T 23 0→False:=fun u v=>e8 (u.trans v.symm)
  have k78:T 2 1→T 23 1→False:=fun u v=>e8 (u.trans v.symm)
  have k79:T 2 2→T 23 2→False:=fun u v=>e8 (u.trans v.symm)
  have k80:T 2 0→T 27 0→False:=fun u v=>e9 (u.trans v.symm)
  have k81:T 2 2→T 27 2→False:=fun u v=>e9 (u.trans v.symm)
  have k82:T 2 0→T 34 0→False:=fun u v=>e10 (u.trans v.symm)
  have k83:T 2 2→T 34 2→False:=fun u v=>e10 (u.trans v.symm)
  have k84:T 2 0→T 43 0→False:=fun u v=>e11 (u.trans v.symm)
  have k85:T 2 1→T 43 1→False:=fun u v=>e11 (u.trans v.symm)
  have k86:T 2 2→T 43 2→False:=fun u v=>e11 (u.trans v.symm)
  have k87:T 3 0→T 29 0→False:=fun u v=>e12 (u.trans v.symm)
  have k88:T 3 0→T 36 0→False:=fun u v=>e13 (u.trans v.symm)
  have k89:T 3 1→T 36 1→False:=fun u v=>e13 (u.trans v.symm)
  have k90:T 3 2→T 36 2→False:=fun u v=>e13 (u.trans v.symm)
  have k91:T 3 0→T 47 0→False:=fun u v=>e14 (u.trans v.symm)
  have k92:T 3 1→T 47 1→False:=fun u v=>e14 (u.trans v.symm)
  have k93:T 3 2→T 47 2→False:=fun u v=>e14 (u.trans v.symm)
  have k94:T 4 0→T 42 0→False:=fun u v=>e16 (u.trans v.symm)
  have k95:T 5 0→T 7 0→False:=fun u v=>e17 (u.trans v.symm)
  have k96:T 5 2→T 7 2→False:=fun u v=>e17 (u.trans v.symm)
  have k97:T 5 1→T 15 1→False:=fun u v=>e18 (u.trans v.symm)
  have k98:T 5 0→T 31 0→False:=fun u v=>e19 (u.trans v.symm)
  have k99:T 5 2→T 31 2→False:=fun u v=>e19 (u.trans v.symm)
  have k100:T 6 0→T 13 0→False:=fun u v=>e20 (u.trans v.symm)
  have k101:T 6 1→T 13 1→False:=fun u v=>e20 (u.trans v.symm)
  have k102:T 6 2→T 13 2→False:=fun u v=>e20 (u.trans v.symm)
  have k103:T 6 0→T 23 0→False:=fun u v=>e21 (u.trans v.symm)
  have k104:T 6 1→T 23 1→False:=fun u v=>e21 (u.trans v.symm)
  have k105:T 6 2→T 23 2→False:=fun u v=>e21 (u.trans v.symm)
  have k106:T 6 0→T 38 0→False:=fun u v=>e22 (u.trans v.symm)
  have k107:T 6 1→T 38 1→False:=fun u v=>e22 (u.trans v.symm)
  have k108:T 6 2→T 38 2→False:=fun u v=>e22 (u.trans v.symm)
  have k109:T 6 0→T 48 0→False:=fun u v=>e23 (u.trans v.symm)
  have k110:T 6 1→T 48 1→False:=fun u v=>e23 (u.trans v.symm)
  have k111:T 6 2→T 48 2→False:=fun u v=>e23 (u.trans v.symm)
  have k112:T 7 0→T 13 0→False:=fun u v=>e24 (u.trans v.symm)
  have k113:T 7 1→T 13 1→False:=fun u v=>e24 (u.trans v.symm)
  have k114:T 7 2→T 13 2→False:=fun u v=>e24 (u.trans v.symm)
  have k115:T 7 0→T 23 0→False:=fun u v=>e25 (u.trans v.symm)
  have k116:T 7 1→T 23 1→False:=fun u v=>e25 (u.trans v.symm)
  have k117:T 7 2→T 23 2→False:=fun u v=>e25 (u.trans v.symm)
  have k118:T 7 0→T 34 0→False:=fun u v=>e26 (u.trans v.symm)
  have k119:T 7 2→T 34 2→False:=fun u v=>e26 (u.trans v.symm)
  have k120:T 8 0→T 20 0→False:=fun u v=>e27 (u.trans v.symm)
  have k121:T 8 1→T 20 1→False:=fun u v=>e27 (u.trans v.symm)
  have k122:T 8 2→T 20 2→False:=fun u v=>e27 (u.trans v.symm)
  have k123:T 8 0→T 26 0→False:=fun u v=>e28 (u.trans v.symm)
  have k124:T 8 1→T 26 1→False:=fun u v=>e28 (u.trans v.symm)
  have k125:T 8 2→T 26 2→False:=fun u v=>e28 (u.trans v.symm)
  have k126:T 8 0→T 44 0→False:=fun u v=>e29 (u.trans v.symm)
  have k127:T 8 1→T 44 1→False:=fun u v=>e29 (u.trans v.symm)
  have k128:T 8 2→T 44 2→False:=fun u v=>e29 (u.trans v.symm)
  have k129:T 8 0→T 49 0→False:=fun u v=>e30 (u.trans v.symm)
  have k130:T 8 1→T 49 1→False:=fun u v=>e30 (u.trans v.symm)
  have k131:T 8 2→T 49 2→False:=fun u v=>e30 (u.trans v.symm)
  have k132:T 9 1→T 15 1→False:=fun u v=>e31 (u.trans v.symm)
  have k133:T 9 0→T 39 0→False:=fun u v=>e32 (u.trans v.symm)
  have k134:T 9 2→T 39 2→False:=fun u v=>e32 (u.trans v.symm)
  have k135:T 9 0→T 44 0→False:=fun u v=>e33 (u.trans v.symm)
  have k136:T 9 2→T 44 2→False:=fun u v=>e33 (u.trans v.symm)
  have k137:T 10 1→T 15 1→False:=fun u v=>e34 (u.trans v.symm)
  have k138:T 10 0→T 38 0→False:=fun u v=>e35 (u.trans v.symm)
  have k139:T 10 2→T 38 2→False:=fun u v=>e35 (u.trans v.symm)
  have k140:T 11 0→T 13 0→False:=fun u v=>e36 (u.trans v.symm)
  have k141:T 11 1→T 13 1→False:=fun u v=>e36 (u.trans v.symm)
  have k142:T 11 2→T 13 2→False:=fun u v=>e36 (u.trans v.symm)
  have k143:T 11 0→T 21 0→False:=fun u v=>e37 (u.trans v.symm)
  have k144:T 11 1→T 21 1→False:=fun u v=>e37 (u.trans v.symm)
  have k145:T 11 2→T 21 2→False:=fun u v=>e37 (u.trans v.symm)
  have k146:T 11 0→T 35 0→False:=fun u v=>e38 (u.trans v.symm)
  have k147:T 11 1→T 35 1→False:=fun u v=>e38 (u.trans v.symm)
  have k148:T 11 2→T 35 2→False:=fun u v=>e38 (u.trans v.symm)
  have k149:T 11 0→T 48 0→False:=fun u v=>e39 (u.trans v.symm)
  have k150:T 11 1→T 48 1→False:=fun u v=>e39 (u.trans v.symm)
  have k151:T 11 2→T 48 2→False:=fun u v=>e39 (u.trans v.symm)
  have k152:T 12 0→T 25 0→False:=fun u v=>e40 (u.trans v.symm)
  have k153:T 12 1→T 25 1→False:=fun u v=>e40 (u.trans v.symm)
  have k154:T 12 2→T 25 2→False:=fun u v=>e40 (u.trans v.symm)
  have k155:T 12 0→T 47 0→False:=fun u v=>e41 (u.trans v.symm)
  have k156:T 12 2→T 47 2→False:=fun u v=>e41 (u.trans v.symm)
  have k157:T 13 0→T 31 0→False:=fun u v=>e42 (u.trans v.symm)
  have k158:T 13 1→T 31 1→False:=fun u v=>e42 (u.trans v.symm)
  have k159:T 13 2→T 31 2→False:=fun u v=>e42 (u.trans v.symm)
  have k160:T 14 1→T 15 1→False:=fun u v=>e43 (u.trans v.symm)
  have k161:T 14 0→T 21 0→False:=fun u v=>e44 (u.trans v.symm)
  have k162:T 14 2→T 21 2→False:=fun u v=>e44 (u.trans v.symm)
  have k163:T 14 0→T 39 0→False:=fun u v=>e45 (u.trans v.symm)
  have k164:T 14 2→T 39 2→False:=fun u v=>e45 (u.trans v.symm)
  have k165:T 15 1→T 16 1→False:=fun u v=>e46 (u.trans v.symm)
  have k166:T 15 1→T 17 1→False:=fun u v=>e47 (u.trans v.symm)
  have k167:T 15 1→T 27 1→False:=fun u v=>e48 (u.trans v.symm)
  have k168:T 15 1→T 28 1→False:=fun u v=>e49 (u.trans v.symm)
  have k169:T 15 1→T 33 1→False:=fun u v=>e50 (u.trans v.symm)
  have k170:T 15 1→T 34 1→False:=fun u v=>e51 (u.trans v.symm)
  have k171:T 15 1→T 37 1→False:=fun u v=>e52 (u.trans v.symm)
  have k172:T 15 1→T 41 1→False:=fun u v=>e53 (u.trans v.symm)
  have k173:T 16 0→T 32 0→False:=fun u v=>e54 (u.trans v.symm)
  have k174:T 16 2→T 45 2→False:=fun u v=>e55 (u.trans v.symm)
  have k175:T 17 0→T 26 0→False:=fun u v=>e56 (u.trans v.symm)
  have k176:T 17 2→T 26 2→False:=fun u v=>e56 (u.trans v.symm)
  have k177:T 17 0→T 44 0→False:=fun u v=>e57 (u.trans v.symm)
  have k178:T 17 2→T 44 2→False:=fun u v=>e57 (u.trans v.symm)
  have k179:T 18 0→T 22 0→False:=fun u v=>e58 (u.trans v.symm)
  have k180:T 18 1→T 22 1→False:=fun u v=>e58 (u.trans v.symm)
  have k181:T 18 2→T 22 2→False:=fun u v=>e58 (u.trans v.symm)
  have k182:T 18 0→T 39 0→False:=fun u v=>e59 (u.trans v.symm)
  have k183:T 18 1→T 39 1→False:=fun u v=>e59 (u.trans v.symm)
  have k184:T 18 2→T 39 2→False:=fun u v=>e59 (u.trans v.symm)
  have k185:T 18 0→T 44 0→False:=fun u v=>e60 (u.trans v.symm)
  have k186:T 18 1→T 44 1→False:=fun u v=>e60 (u.trans v.symm)
  have k187:T 18 2→T 44 2→False:=fun u v=>e60 (u.trans v.symm)
  have k188:T 18 0→T 49 0→False:=fun u v=>e61 (u.trans v.symm)
  have k189:T 18 1→T 49 1→False:=fun u v=>e61 (u.trans v.symm)
  have k190:T 18 2→T 49 2→False:=fun u v=>e61 (u.trans v.symm)
  have k191:T 19 1→T 25 1→False:=fun u v=>e62 (u.trans v.symm)
  have k192:T 19 2→T 25 2→False:=fun u v=>e62 (u.trans v.symm)
  have k193:T 19 0→T 40 0→False:=fun u v=>e63 (u.trans v.symm)
  have k194:T 19 1→T 40 1→False:=fun u v=>e63 (u.trans v.symm)
  have k195:T 19 2→T 40 2→False:=fun u v=>e63 (u.trans v.symm)
  have k196:T 19 0→T 47 0→False:=fun u v=>e64 (u.trans v.symm)
  have k197:T 19 1→T 47 1→False:=fun u v=>e64 (u.trans v.symm)
  have k198:T 19 2→T 47 2→False:=fun u v=>e64 (u.trans v.symm)
  have k199:T 20 1→T 32 1→False:=fun u v=>e65 (u.trans v.symm)
  have k200:T 20 2→T 32 2→False:=fun u v=>e65 (u.trans v.symm)
  have k201:T 20 0→T 43 0→False:=fun u v=>e66 (u.trans v.symm)
  have k202:T 20 1→T 43 1→False:=fun u v=>e66 (u.trans v.symm)
  have k203:T 20 2→T 43 2→False:=fun u v=>e66 (u.trans v.symm)
  have k204:T 21 0→T 30 0→False:=fun u v=>e67 (u.trans v.symm)
  have k205:T 21 1→T 30 1→False:=fun u v=>e67 (u.trans v.symm)
  have k206:T 21 2→T 30 2→False:=fun u v=>e67 (u.trans v.symm)
  have k207:T 21 0→T 33 0→False:=fun u v=>e68 (u.trans v.symm)
  have k208:T 21 2→T 33 2→False:=fun u v=>e68 (u.trans v.symm)
  have k209:T 22 0→T 30 0→False:=fun u v=>e69 (u.trans v.symm)
  have k210:T 22 1→T 30 1→False:=fun u v=>e69 (u.trans v.symm)
  have k211:T 22 2→T 30 2→False:=fun u v=>e69 (u.trans v.symm)
  have k212:T 22 1→T 45 1→False:=fun u v=>e70 (u.trans v.symm)
  have k213:T 22 2→T 45 2→False:=fun u v=>e70 (u.trans v.symm)
  have k214:T 22 1→T 46 1→False:=fun u v=>e71 (u.trans v.symm)
  have k215:T 22 2→T 46 2→False:=fun u v=>e71 (u.trans v.symm)
  have k216:T 23 0→T 24 0→False:=fun u v=>e72 (u.trans v.symm)
  have k217:T 23 1→T 24 1→False:=fun u v=>e72 (u.trans v.symm)
  have k218:T 23 2→T 24 2→False:=fun u v=>e72 (u.trans v.symm)
  have k219:T 24 0→T 38 0→False:=fun u v=>e73 (u.trans v.symm)
  have k220:T 24 1→T 38 1→False:=fun u v=>e73 (u.trans v.symm)
  have k221:T 24 2→T 38 2→False:=fun u v=>e73 (u.trans v.symm)
  have k222:T 24 0→T 43 0→False:=fun u v=>e74 (u.trans v.symm)
  have k223:T 24 1→T 43 1→False:=fun u v=>e74 (u.trans v.symm)
  have k224:T 24 2→T 43 2→False:=fun u v=>e74 (u.trans v.symm)
  have k225:T 25 1→T 29 1→False:=fun u v=>e75 (u.trans v.symm)
  have k226:T 25 2→T 29 2→False:=fun u v=>e75 (u.trans v.symm)
  have k227:T 25 1→T 36 1→False:=fun u v=>e76 (u.trans v.symm)
  have k228:T 25 2→T 36 2→False:=fun u v=>e76 (u.trans v.symm)
  have k229:T 25 0→T 45 0→False:=fun u v=>e77 (u.trans v.symm)
  have k230:T 25 0→T 46 0→False:=fun u v=>e78 (u.trans v.symm)
  have k231:T 26 0→T 27 0→False:=fun u v=>e79 (u.trans v.symm)
  have k232:T 26 2→T 27 2→False:=fun u v=>e79 (u.trans v.symm)
  have k233:T 26 0→T 43 0→False:=fun u v=>e80 (u.trans v.symm)
  have k234:T 26 1→T 43 1→False:=fun u v=>e80 (u.trans v.symm)
  have k235:T 26 2→T 43 2→False:=fun u v=>e80 (u.trans v.symm)
  have k236:T 28 0→T 32 0→False:=fun u v=>e81 (u.trans v.symm)
  have k237:T 28 2→T 32 2→False:=fun u v=>e81 (u.trans v.symm)
  have k238:T 29 1→T 42 1→False:=fun u v=>e82 (u.trans v.symm)
  have k239:T 29 2→T 42 2→False:=fun u v=>e82 (u.trans v.symm)
  have k240:T 30 0→T 35 0→False:=fun u v=>e83 (u.trans v.symm)
  have k241:T 30 1→T 35 1→False:=fun u v=>e83 (u.trans v.symm)
  have k242:T 30 2→T 35 2→False:=fun u v=>e83 (u.trans v.symm)
  have k243:T 30 0→T 39 0→False:=fun u v=>e84 (u.trans v.symm)
  have k244:T 30 1→T 39 1→False:=fun u v=>e84 (u.trans v.symm)
  have k245:T 30 2→T 39 2→False:=fun u v=>e84 (u.trans v.symm)
  have k246:T 31 0→T 35 0→False:=fun u v=>e85 (u.trans v.symm)
  have k247:T 31 1→T 35 1→False:=fun u v=>e85 (u.trans v.symm)
  have k248:T 31 2→T 35 2→False:=fun u v=>e85 (u.trans v.symm)
  have k249:T 31 0→T 37 0→False:=fun u v=>e86 (u.trans v.symm)
  have k250:T 32 0→T 49 0→False:=fun u v=>e87 (u.trans v.symm)
  have k251:T 32 1→T 49 1→False:=fun u v=>e87 (u.trans v.symm)
  have k252:T 32 2→T 49 2→False:=fun u v=>e87 (u.trans v.symm)
  have k253:T 33 0→T 48 0→False:=fun u v=>e88 (u.trans v.symm)
  have k254:T 33 2→T 48 2→False:=fun u v=>e88 (u.trans v.symm)
  have k255:T 35 1→T 46 1→False:=fun u v=>e89 (u.trans v.symm)
  have k256:T 35 2→T 46 2→False:=fun u v=>e89 (u.trans v.symm)
  have k257:T 36 0→T 40 0→False:=fun u v=>e90 (u.trans v.symm)
  have k258:T 36 1→T 40 1→False:=fun u v=>e90 (u.trans v.symm)
  have k259:T 36 2→T 40 2→False:=fun u v=>e90 (u.trans v.symm)
  have k260:T 37 2→T 46 2→False:=fun u v=>e91 (u.trans v.symm)
  have k261:T 38 0→T 41 0→False:=fun u v=>e92 (u.trans v.symm)
  have k262:T 38 2→T 41 2→False:=fun u v=>e92 (u.trans v.symm)
  have k263:T 40 1→T 42 1→False:=fun u v=>e93 (u.trans v.symm)
  have k264:T 40 2→T 42 2→False:=fun u v=>e93 (u.trans v.symm)
  have k265:T 41 0→T 48 0→False:=fun u v=>e94 (u.trans v.symm)
  have k266:T 41 2→T 48 2→False:=fun u v=>e94 (u.trans v.symm)
  have k267:T 42 1→T 47 1→False:=fun u v=>e95 (u.trans v.symm)
  have k268:T 42 2→T 47 2→False:=fun u v=>e95 (u.trans v.symm)
  have k269:T 45 1→T 49 1→False:=fun u v=>e96 (u.trans v.symm)
  have k270:T 45 2→T 49 2→False:=fun u v=>e96 (u.trans v.symm)
  have k271:F 4 0→False:=fun h=>h hu0
  have k272:F 15 1→False:=fun h=>h hv0
  have k273:T 1 0→False:=fun a0=>let u0:=fun f=>k72 a0 f;k271 u0
  have k274:T 42 0→False:=fun a0=>let u0:=fun f=>k94 f a0;k271 u0
  have k275:T 5 1→False:=fun a0=>let u0:=fun f=>k97 a0 f;k272 u0
  have k276:T 9 1→False:=fun a0=>let u0:=fun f=>k132 a0 f;k272 u0
  have k277:T 10 1→False:=fun a0=>let u0:=fun f=>k137 a0 f;k272 u0
  have k278:T 14 1→False:=fun a0=>let u0:=fun f=>k160 a0 f;k272 u0
  have k279:T 16 1→False:=fun a0=>let u0:=fun f=>k165 f a0;k272 u0
  have k280:T 17 1→False:=fun a0=>let u0:=fun f=>k166 f a0;k272 u0
  have k281:T 27 1→False:=fun a0=>let u0:=fun f=>k167 f a0;k272 u0
  have k282:T 28 1→False:=fun a0=>let u0:=fun f=>k168 f a0;k272 u0
  have k283:T 33 1→False:=fun a0=>let u0:=fun f=>k169 f a0;k272 u0
  have k284:T 34 1→False:=fun a0=>let u0:=fun f=>k170 f a0;k272 u0
  have k285:T 37 1→False:=fun a0=>let u0:=fun f=>k171 f a0;k272 u0
  have k286:T 41 1→False:=fun a0=>let u0:=fun f=>k172 f a0;k272 u0
  have k287:T 43 2→F 26 0→F 38 0→T 49 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k131 f a3;let u1:=fun f=>k203 f a0;let u2:=fun f=>k224 f a0;let u3:=fun f=>k235 f a0;let u4:=fun f=>k252 f a3;let u5:=fun f=>k277 f;let u6:=fun f=>k282 f;let u7:=dne (fun f=>k30 a1 f u3);let u8:=fun f=>k124 f u7;let u9:=dne (fun f=>k10 f u8 u0);let u10:=fun f=>k120 u9 f;let u11:=dne (fun f=>k23 u10 f u1);let u12:=fun f=>k63 f u11;let u13:=fun f=>k199 u11 f;let u14:=dne (fun f=>k38 f u13 u4);let u15:=fun f=>k236 f u14;let u16:=dne (fun f=>k33 u15 u6 f);let u17:=fun f=>k69 f u16;let u18:=dne (fun f=>k0 f u12 u17);let u19:=fun f=>k60 u18 f;let u20:=fun f=>k65 u18 f;let u21:=dne (fun f=>k13 u19 u5 f);let u22:=dne (fun f=>k28 u20 f u2);let u23:=fun f=>k139 u21 f;let u24:=fun f=>k220 u22 f;k46 a2 u24 u23
  have k288:T 43 0→F 7 2→F 23 0→F 24 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k84 f a0;let u1:=fun f=>k222 f a0;let u2:=fun f=>k284 f;let u3:=dne (fun f=>k28 u1 a3 f);let u4:=fun f=>k218 f u3;let u5:=dne (fun f=>k27 a2 f u4);let u6:=fun f=>k78 f u5;let u7:=fun f=>k116 f u5;let u8:=dne (fun f=>k3 u0 u6 f);let u9:=dne (fun f=>k8 f u7 a1);let u10:=fun f=>k83 u8 f;let u11:=fun f=>k118 u9 f;k40 u11 u2 u10
  have k289:T 38 1→F 43 2→F 13 1→F 26 0→F 6 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k107 f a0;let u1:=fun f=>k220 f a0;let u2:=fun f=>k281 f;let u3:=fun f=>k284 f;let u4:=dne (fun f=>k7 f u0 a4);let u5:=fun f=>k100 u4 f;let u6:=fun f=>k103 u4 f;let u7:=dne (fun f=>k16 u5 a2 f);let u8:=fun f=>k114 f u7;let u9:=fun f=>k288 f u8 u6 u1;let u10:=dne (fun f=>k53 u9 f a1);let u11:=fun f=>k85 f u10;let u12:=fun f=>k234 f u10;let u13:=dne (fun f=>k30 a3 u12 f);let u14:=fun f=>k232 u13 f;let u15:=dne (fun f=>k32 f u2 u14);let u16:=fun f=>k80 f u15;let u17:=dne (fun f=>k3 u16 u11 f);let u18:=fun f=>k79 u17 f;let u19:=fun f=>k83 u17 f;let u20:=dne (fun f=>k27 u6 f u18);let u21:=dne (fun f=>k40 f u3 u19);let u22:=fun f=>k116 f u20;let u23:=fun f=>k118 f u21;k8 u23 u22 u8
  have k290:T 24 0→F 43 2→F 13 1→F 26 0→F 6 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k216 f a0;let u1:=fun f=>k222 a0 f;let u2:=fun f=>k281 f;let u3:=fun f=>k284 f;let u4:=dne (fun f=>k53 u1 f a1);let u5:=fun f=>k85 f u4;let u6:=fun f=>k234 f u4;let u7:=dne (fun f=>k30 a3 u6 f);let u8:=fun f=>k232 u7 f;let u9:=dne (fun f=>k32 f u2 u8);let u10:=fun f=>k80 f u9;let u11:=dne (fun f=>k3 u10 u5 f);let u12:=fun f=>k79 u11 f;let u13:=fun f=>k83 u11 f;let u14:=dne (fun f=>k27 u0 f u12);let u15:=dne (fun f=>k40 f u3 u13);let u16:=fun f=>k104 f u14;let u17:=fun f=>k116 f u14;let u18:=fun f=>k118 f u15;let u19:=dne (fun f=>k7 f u16 a4);let u20:=dne (fun f=>k8 u18 u17 f);let u21:=fun f=>k100 u19 f;let u22:=fun f=>k114 u20 f;k16 u21 a2 u22
  have k291:T 44 2→T 22 0→F 35 2→T 48 2→T 49 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k111 f a3;let u1:=fun f=>k136 f a0;let u2:=fun f=>k151 f a3;let u3:=fun f=>k178 f a0;let u4:=fun f=>k179 f a1;let u5:=fun f=>k187 f a0;let u6:=fun f=>k209 a1 f;let u7:=fun f=>k252 f a4;let u8:=fun f=>k266 f a3;let u9:=fun f=>k276 f;let u10:=fun f=>k277 f;let u11:=fun f=>k280 f;let u12:=fun f=>k282 f;let u13:=fun f=>k286 f;let u14:=dne (fun f=>k12 f u9 u1);let u15:=dne (fun f=>k20 f u11 u3);let u16:=dne (fun f=>k21 u4 f u5);let u17:=dne (fun f=>k51 f u13 u8);let u18:=fun f=>k133 u14 f;let u19:=fun f=>k175 u15 f;let u20:=fun f=>k183 u16 f;let u21:=fun f=>k261 f u17;let u22:=fun f=>k287 f u19 u21 a4;let u23:=dne (fun f=>k47 u18 u20 f);let u24:=fun f=>k245 f u23;let u25:=dne (fun f=>k35 u6 f u24);let u26:=fun f=>k241 u25 f;let u27:=dne (fun f=>k41 f u26 a2);let u28:=fun f=>k146 f u27;let u29:=dne (fun f=>k14 u28 f u2);let u30:=fun f=>k141 u29 f;let u31:=fun f=>k289 f u22 u30 u19 u0;let u32:=fun f=>k290 f u22 u30 u19 u0;let u33:=dne (fun f=>k46 u21 u31 f);let u34:=fun f=>k139 f u33;let u35:=fun f=>k221 f u33;let u36:=dne (fun f=>k13 f u10 u34);let u37:=dne (fun f=>k28 u32 f u35);let u38:=fun f=>k60 f u36;let u39:=fun f=>k66 f u37;let u40:=fun f=>k223 u37 f;let u41:=dne (fun f=>k0 u38 u39 f);let u42:=dne (fun f=>k53 f u40 u22);let u43:=fun f=>k64 u41 f;let u44:=fun f=>k69 u41 f;let u45:=fun f=>k201 f u42;let u46:=dne (fun f=>k23 u45 f u43);let u47:=dne (fun f=>k33 f u12 u44);let u48:=fun f=>k199 u46 f;let u49:=fun f=>k236 u47 f;k38 u49 u48 u7
  have k292:T 22 0→T 46 2→T 48 2→T 49 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k111 f a2;let u1:=fun f=>k131 f a3;let u2:=fun f=>k151 f a2;let u3:=fun f=>k179 f a0;let u4:=fun f=>k190 f a3;let u5:=fun f=>k254 f a2;let u6:=fun f=>k256 f a1;let u7:=fun f=>k260 f a1;let u8:=fun f=>k275 f;let u9:=fun f=>k276 f;let u10:=fun f=>k278 f;let u11:=fun f=>k280 f;let u12:=fun f=>k281 f;let u13:=fun f=>k283 f;let u14:=fun f=>k284 f;let u15:=fun f=>k285 f;let u16:=fun f=>k291 f a0 u6 a2 a3;let u17:=dne (fun f=>k21 u3 f u4);let u18:=dne (fun f=>k39 f u13 u5);let u19:=dne (fun f=>k45 f u15 u7);let u20:=fun f=>k183 u17 f;let u21:=fun f=>k186 u17 f;let u22:=fun f=>k207 f u18;let u23:=fun f=>k249 f u19;let u24:=dne (fun f=>k54 f u21 u16);let u25:=fun f=>k126 f u24;let u26:=fun f=>k135 f u24;let u27:=fun f=>k177 f u24;let u28:=dne (fun f=>k10 u25 f u1);let u29:=dne (fun f=>k12 u26 u9 f);let u30:=dne (fun f=>k20 u27 u11 f);let u31:=fun f=>k124 u28 f;let u32:=fun f=>k134 u29 f;let u33:=fun f=>k176 u30 f;let u34:=dne (fun f=>k30 f u31 u33);let u35:=dne (fun f=>k47 f u20 u32);let u36:=fun f=>k163 f u35;let u37:=fun f=>k231 u34 f;let u38:=dne (fun f=>k18 u36 u10 f);let u39:=dne (fun f=>k32 u37 u12 f);let u40:=fun f=>k81 f u39;let u41:=fun f=>k162 u38 f;let u42:=dne (fun f=>k25 u22 f u41);let u43:=fun f=>k144 f u42;let u44:=dne (fun f=>k14 f u43 u2);let u45:=fun f=>k140 u44 f;let u46:=fun f=>k146 u44 f;let u47:=dne (fun f=>k41 u46 f u6);let u48:=fun f=>k247 f u47;let u49:=dne (fun f=>k36 u23 u48 f);let u50:=fun f=>k99 f u49;let u51:=fun f=>k159 f u49;let u52:=dne (fun f=>k6 f u8 u50);let u53:=dne (fun f=>k16 u45 f u51);let u54:=fun f=>k95 u52 f;let u55:=fun f=>k101 f u53;let u56:=fun f=>k113 f u53;let u57:=dne (fun f=>k7 f u55 u0);let u58:=dne (fun f=>k8 u54 u56 f);let u59:=fun f=>k103 u57 f;let u60:=fun f=>k117 u58 f;let u61:=fun f=>k119 u58 f;let u62:=dne (fun f=>k27 u59 f u60);let u63:=dne (fun f=>k40 f u14 u61);let u64:=fun f=>k78 f u62;let u65:=fun f=>k82 f u63;k3 u65 u64 u40
  have k293:T 25 1→T 47 2→False:=fun a0 a1=>let u0:=fun f=>k93 f a1;let u1:=fun f=>k191 f a0;let u2:=fun f=>k198 f a1;let u3:=fun f=>k227 a0 f;let u4:=fun f=>k268 f a1;let u5:=fun f=>k273 f;let u6:=fun f=>k274 f;let u7:=dne (fun f=>k22 f u1 u2);let u8:=dne (fun f=>k52 u6 f u4);let u9:=fun f=>k193 u7 f;let u10:=fun f=>k263 f u8;let u11:=dne (fun f=>k50 u9 u10 f);let u12:=fun f=>k76 f u11;let u13:=fun f=>k259 f u11;let u14:=dne (fun f=>k2 u5 f u12);let u15:=dne (fun f=>k44 f u3 u13);let u16:=fun f=>k70 u14 f;let u17:=fun f=>k88 f u15;k5 u17 u16 u0
  have k294:T 1 1→T 47 2→False:=fun a0 a1=>let u0:=fun f=>k70 a0 f;let u1:=fun f=>k73 a0 f;let u2:=fun f=>k93 f a1;let u3:=fun f=>k156 f a1;let u4:=fun f=>k268 f a1;let u5:=fun f=>k274 f;let u6:=fun f=>k293 f a1;let u7:=dne (fun f=>k5 f u0 u2);let u8:=dne (fun f=>k15 f u1 u3);let u9:=dne (fun f=>k52 u5 f u4);let u10:=fun f=>k87 u7 f;let u11:=fun f=>k152 u8 f;let u12:=fun f=>k238 f u9;let u13:=dne (fun f=>k29 u11 u6 f);let u14:=dne (fun f=>k34 u10 u12 f);k226 u13 u14
  have k295:T 25 2→T 47 2→False:=fun a0 a1=>let u0:=fun f=>k93 f a1;let u1:=fun f=>k226 a0 f;let u2:=fun f=>k228 a0 f;let u3:=fun f=>k268 f a1;let u4:=fun f=>k273 f;let u5:=fun f=>k274 f;let u6:=fun f=>k294 f a1;let u7:=dne (fun f=>k2 u4 u6 f);let u8:=dne (fun f=>k52 u5 f u3);let u9:=fun f=>k76 u7 f;let u10:=fun f=>k238 f u8;let u11:=fun f=>k263 f u8;let u12:=dne (fun f=>k34 f u10 u1);let u13:=dne (fun f=>k50 f u11 u9);let u14:=fun f=>k87 f u12;let u15:=fun f=>k257 f u13;let u16:=dne (fun f=>k5 u14 f u0);let u17:=dne (fun f=>k44 u15 f u2);k89 u16 u17
  have k296:T 39 0→T 25 0→T 48 2→T 49 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k151 f a2;let u1:=fun f=>k163 f a0;let u2:=fun f=>k182 f a0;let u3:=fun f=>k190 f a3;let u4:=fun f=>k230 a1 f;let u5:=fun f=>k243 f a0;let u6:=fun f=>k254 f a2;let u7:=fun f=>k278 f;let u8:=fun f=>k283 f;let u9:=dne (fun f=>k18 u1 u7 f);let u10:=dne (fun f=>k21 u2 f u3);let u11:=dne (fun f=>k39 f u8 u6);let u12:=fun f=>k162 u9 f;let u13:=fun f=>k180 u10 f;let u14:=fun f=>k207 f u11;let u15:=dne (fun f=>k25 u14 f u12);let u16:=fun f=>k144 f u15;let u17:=fun f=>k205 u15 f;let u18:=dne (fun f=>k14 f u16 u0);let u19:=dne (fun f=>k35 u5 u17 f);let u20:=fun f=>k146 u18 f;let u21:=fun f=>k211 f u19;let u22:=fun f=>k242 u19 f;let u23:=dne (fun f=>k26 f u13 u21);let u24:=dne (fun f=>k41 u20 f u22);let u25:=fun f=>k255 u24 f;let u26:=fun f=>k292 u23 f a2 a3;k56 u4 u25 u26
  have k297:T 26 0→F 44 0→F 8 2→False:=fun a0 a1 a2=>let u0:=fun f=>k123 f a0;let u1:=fun f=>k175 f a0;let u2:=fun f=>k280 f;let u3:=dne (fun f=>k10 u0 f a2);let u4:=dne (fun f=>k20 u1 u2 f);let u5:=fun f=>k127 u3 f;let u6:=fun f=>k178 u4 f;k54 a1 u5 u6
  have k298:T 0 2→F 20 0→F 32 2→False:=fun a0 a1 a2=>let u0:=fun f=>k64 a0 f;let u1:=fun f=>k69 a0 f;let u2:=fun f=>k282 f;let u3:=dne (fun f=>k23 a1 f u0);let u4:=dne (fun f=>k33 f u2 u1);let u5:=fun f=>k199 u3 f;let u6:=fun f=>k236 u4 f;k38 u6 u5 a2
  have k299:T 38 1→T 43 0→F 43 2→F 26 0→F 31 2→F 6 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k107 f a0;let u1:=fun f=>k220 f a0;let u2:=fun f=>k275 f;let u3:=dne (fun f=>k289 a0 a2 f a3 a5);let u4:=dne (fun f=>k7 f u0 a5);let u5:=fun f=>k103 u4 f;let u6:=fun f=>k158 u3 f;let u7:=dne (fun f=>k288 a1 f u5 u1);let u8:=dne (fun f=>k36 f u6 a4);let u9:=fun f=>k96 f u7;let u10:=fun f=>k98 f u8;k6 u10 u2 u9
  have k300:T 26 1→F 26 0→F 31 2→T 48 2→T 49 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k111 f a3;let u1:=fun f=>k124 f a0;let u2:=fun f=>k131 f a4;let u3:=fun f=>k234 a0 f;let u4:=fun f=>k252 f a4;let u5:=fun f=>k266 f a3;let u6:=fun f=>k277 f;let u7:=fun f=>k286 f;let u8:=dne (fun f=>k10 f u1 u2);let u9:=dne (fun f=>k51 f u7 u5);let u10:=fun f=>k120 u8 f;let u11:=fun f=>k261 f u9;let u12:=fun f=>k287 f a1 u11 a4;let u13:=fun f=>k298 f u10 u4;let u14:=dne (fun f=>k53 f u3 u12);let u15:=fun f=>k222 f u14;let u16:=fun f=>k299 f u14 u12 a1 a2 u0;let u17:=dne (fun f=>k46 u11 u16 f);let u18:=fun f=>k139 f u17;let u19:=fun f=>k221 f u17;let u20:=dne (fun f=>k13 f u6 u18);let u21:=dne (fun f=>k28 u15 f u19);let u22:=fun f=>k60 f u20;let u23:=fun f=>k66 f u21;k0 u22 u23 u13
  have k301:T 24 1→F 43 2→F 38 0→F 32 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k66 f a0;let u1:=fun f=>k220 a0 f;let u2:=fun f=>k223 a0 f;let u3:=fun f=>k277 f;let u4:=dne (fun f=>k46 a2 u1 f);let u5:=dne (fun f=>k53 f u2 a1);let u6:=fun f=>k139 f u4;let u7:=fun f=>k201 f u5;let u8:=fun f=>k298 f u7 a3;let u9:=dne (fun f=>k0 f u0 u8);let u10:=dne (fun f=>k13 f u3 u6);k60 u9 u10
  have k302:T 43 0→F 24 1→F 43 2→F 26 0→F 31 2→T 48 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k111 f a5;let u1:=fun f=>k222 f a0;let u2:=fun f=>k266 f a5;let u3:=fun f=>k286 f;let u4:=fun f=>k299 f a0 a2 a3 a4 u0;let u5:=dne (fun f=>k28 u1 a1 f);let u6:=dne (fun f=>k51 f u3 u2);let u7:=fun f=>k221 u5 f;let u8:=fun f=>k261 f u6;k46 u8 u4 u7
  have k303:T 13 1→F 7 0→F 31 2→False:=fun a0 a1 a2=>let u0:=fun f=>k113 f a0;let u1:=fun f=>k158 a0 f;let u2:=fun f=>k275 f;let u3:=dne (fun f=>k8 a1 u0 f);let u4:=dne (fun f=>k36 f u1 a2);let u5:=fun f=>k96 f u3;let u6:=fun f=>k98 f u4;k6 u6 u2 u5
  have k304:F 26 0→F 31 2→T 48 2→T 49 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k111 f a2;let u1:=fun f=>k252 f a3;let u2:=fun f=>k266 f a2;let u3:=fun f=>k281 f;let u4:=fun f=>k284 f;let u5:=fun f=>k286 f;let u6:=fun f=>k300 f a0 a1 a2 a3;let u7:=dne (fun f=>k30 a0 u6 f);let u8:=dne (fun f=>k51 f u5 u2);let u9:=fun f=>k232 u7 f;let u10:=fun f=>k235 u7 f;let u11:=fun f=>k261 f u8;let u12:=fun f=>k301 f u10 u11 u1;let u13:=fun f=>k302 f u12 u10 a0 a1 a2;let u14:=dne (fun f=>k32 f u3 u9);let u15:=dne (fun f=>k53 u13 f u10);let u16:=fun f=>k80 f u14;let u17:=fun f=>k85 f u15;let u18:=dne (fun f=>k3 u16 u17 f);let u19:=fun f=>k83 u18 f;let u20:=dne (fun f=>k40 f u4 u19);let u21:=fun f=>k118 f u20;let u22:=fun f=>k303 f u21 a1;let u23:=fun f=>k289 f u10 u22 a0 u0;let u24:=fun f=>k290 f u10 u22 a0 u0;let u25:=dne (fun f=>k28 u24 u12 f);let u26:=dne (fun f=>k46 u11 u23 f);k221 u25 u26
  have k305:T 44 0→F 39 0→F 18 2→False:=fun a0 a1 a2=>let u0:=fun f=>k135 f a0;let u1:=fun f=>k185 f a0;let u2:=fun f=>k276 f;let u3:=dne (fun f=>k12 u0 u2 f);let u4:=dne (fun f=>k21 u1 f a2);let u5:=fun f=>k134 u3 f;let u6:=fun f=>k183 u4 f;k47 a1 u6 u5
  have k306:T 46 2→F 22 1→T 48 2→T 49 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k215 f a0;let u1:=fun f=>k292 f a0 a2 a3;k26 u1 a1 u0
  have k307:T 25 0→T 48 2→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k111 f a1;let u1:=fun f=>k131 f a2;let u2:=fun f=>k151 f a1;let u3:=fun f=>k190 f a2;let u4:=fun f=>k229 a0 f;let u5:=fun f=>k230 a0 f;let u6:=fun f=>k252 f a2;let u7:=fun f=>k266 f a1;let u8:=fun f=>k270 f a2;let u9:=fun f=>k286 f;let u10:=fun f=>k296 f a0 a1 a2;let u11:=fun f=>k305 f u10 u3;let u12:=dne (fun f=>k51 f u9 u7);let u13:=dne (fun f=>k55 u4 f u8);let u14:=fun f=>k212 f u13;let u15:=fun f=>k261 f u12;let u16:=fun f=>k297 f u11 u1;let u17:=dne (fun f=>k304 u16 f a1 a2);let u18:=fun f=>k306 f u14 a1 a2;let u19:=dne (fun f=>k56 u5 f u18);let u20:=fun f=>k248 u17 f;let u21:=fun f=>k255 f u19;let u22:=fun f=>k287 f u16 u15 a2;let u23:=fun f=>k301 f u22 u15 u6;let u24:=dne (fun f=>k41 f u21 u20);let u25:=fun f=>k146 f u24;let u26:=dne (fun f=>k14 u25 f u2);let u27:=fun f=>k141 u26 f;let u28:=fun f=>k289 f u22 u27 u16 u0;let u29:=fun f=>k290 f u22 u27 u16 u0;let u30:=dne (fun f=>k28 u29 u23 f);let u31:=dne (fun f=>k46 u15 u28 f);k221 u30 u31
  have k308:F 26 0→F 35 1→T 48 2→T 49 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k111 f a2;let u1:=fun f=>k151 f a2;let u2:=fun f=>k252 f a3;let u3:=fun f=>k266 f a2;let u4:=fun f=>k286 f;let u5:=dne (fun f=>k304 a0 f a2 a3);let u6:=dne (fun f=>k51 f u4 u3);let u7:=fun f=>k248 u5 f;let u8:=fun f=>k261 f u6;let u9:=fun f=>k287 f a0 u8 a3;let u10:=fun f=>k301 f u9 u8 u2;let u11:=dne (fun f=>k41 f a1 u7);let u12:=fun f=>k146 f u11;let u13:=dne (fun f=>k14 u12 f u1);let u14:=fun f=>k141 u13 f;let u15:=fun f=>k289 f u9 u14 a0 u0;let u16:=fun f=>k290 f u9 u14 a0 u0;let u17:=dne (fun f=>k28 u16 u10 f);let u18:=dne (fun f=>k46 u8 u15 f);k221 u17 u18
  have k309:F 35 1→T 48 2→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k131 f a2;let u1:=fun f=>k151 f a1;let u2:=fun f=>k190 f a2;let u3:=fun f=>k254 f a1;let u4:=fun f=>k278 f;let u5:=fun f=>k283 f;let u6:=dne (fun f=>k308 f a0 a1 a2);let u7:=dne (fun f=>k39 f u5 u3);let u8:=fun f=>k207 f u7;let u9:=dne (fun f=>k297 u6 f u0);let u10:=dne (fun f=>k305 u9 f u2);let u11:=fun f=>k163 f u10;let u12:=fun f=>k243 f u10;let u13:=dne (fun f=>k18 u11 u4 f);let u14:=fun f=>k162 u13 f;let u15:=dne (fun f=>k25 u8 f u14);let u16:=fun f=>k144 f u15;let u17:=fun f=>k205 u15 f;let u18:=dne (fun f=>k14 f u16 u1);let u19:=dne (fun f=>k35 u12 u17 f);let u20:=fun f=>k146 u18 f;let u21:=fun f=>k242 u19 f;k41 u20 a0 u21
  have k310:T 3 0→T 25 1→False:=fun a0 a1=>let u0:=fun f=>k87 a0 f;let u1:=fun f=>k91 a0 f;let u2:=fun f=>k225 a1 f;let u3:=fun f=>k274 f;let u4:=fun f=>k293 a1 f;let u5:=dne (fun f=>k34 u0 u2 f);let u6:=dne (fun f=>k57 u1 f u4);let u7:=fun f=>k239 u5 f;let u8:=fun f=>k267 f u6;k52 u3 u8 u7
  have k311:T 3 1→T 25 1→False:=fun a0 a1=>let u0:=fun f=>k70 f a0;let u1:=fun f=>k92 a0 f;let u2:=fun f=>k153 f a1;let u3:=fun f=>k273 f;let u4:=fun f=>k293 a1 f;let u5:=dne (fun f=>k2 u3 u0 f);let u6:=dne (fun f=>k57 f u1 u4);let u7:=fun f=>k74 u5 f;let u8:=fun f=>k155 f u6;k15 u8 u2 u7
  have k312:T 25 1→False:=fun a0=>let u0:=fun f=>k191 f a0;let u1:=fun f=>k227 a0 f;let u2:=fun f=>k273 f;let u3:=fun f=>k274 f;let u4:=fun f=>k293 a0 f;let u5:=fun f=>k310 f a0;let u6:=fun f=>k311 f a0;let u7:=dne (fun f=>k5 u5 u6 f);let u8:=fun f=>k71 f u7;let u9:=fun f=>k90 u7 f;let u10:=dne (fun f=>k2 u2 f u8);let u11:=dne (fun f=>k44 f u1 u9);let u12:=fun f=>k75 u10 f;let u13:=fun f=>k257 u11 f;let u14:=dne (fun f=>k50 u13 u12 f);let u15:=fun f=>k195 f u14;let u16:=fun f=>k264 u14 f;let u17:=dne (fun f=>k22 f u0 u15);let u18:=dne (fun f=>k52 u3 f u16);let u19:=fun f=>k196 u17 f;let u20:=fun f=>k267 u18 f;k57 u19 u20 u4
  have k313:T 1 1→T 25 2→False:=fun a0 a1=>let u0:=fun f=>k73 a0 f;let u1:=fun f=>k75 a0 f;let u2:=fun f=>k154 f a1;let u3:=fun f=>k192 f a1;let u4:=fun f=>k274 f;let u5:=fun f=>k294 a0 f;let u6:=dne (fun f=>k15 f u0 u2);let u7:=fun f=>k155 u6 f;let u8:=dne (fun f=>k57 u7 f u5);let u9:=fun f=>k197 f u8;let u10:=fun f=>k267 f u8;let u11:=dne (fun f=>k22 f u9 u3);let u12:=dne (fun f=>k52 u4 u10 f);let u13:=fun f=>k193 u11 f;let u14:=fun f=>k264 f u12;k50 u13 u1 u14
  have k314:T 47 1→T 25 2→False:=fun a0 a1=>let u0:=fun f=>k92 f a0;let u1:=fun f=>k192 f a1;let u2:=fun f=>k197 f a0;let u3:=fun f=>k228 a1 f;let u4:=fun f=>k273 f;let u5:=fun f=>k313 f a1;let u6:=dne (fun f=>k2 u4 u5 f);let u7:=dne (fun f=>k22 f u2 u1);let u8:=fun f=>k71 u6 f;let u9:=fun f=>k76 u6 f;let u10:=fun f=>k193 u7 f;let u11:=dne (fun f=>k5 f u0 u8);let u12:=dne (fun f=>k50 u10 f u9);let u13:=fun f=>k88 u11 f;let u14:=fun f=>k258 f u12;k44 u13 u14 u3
  have k315:T 25 2→False:=fun a0=>let u0:=fun f=>k192 f a0;let u1:=fun f=>k228 a0 f;let u2:=fun f=>k273 f;let u3:=fun f=>k295 a0 f;let u4:=fun f=>k313 f a0;let u5:=fun f=>k314 f a0;let u6:=dne (fun f=>k2 u2 u4 f);let u7:=dne (fun f=>k57 f u5 u3);let u8:=fun f=>k71 u6 f;let u9:=fun f=>k76 u6 f;let u10:=fun f=>k91 f u7;let u11:=fun f=>k196 f u7;let u12:=dne (fun f=>k5 u10 f u8);let u13:=dne (fun f=>k22 u11 f u0);let u14:=fun f=>k89 u12 f;let u15:=fun f=>k194 u13 f;let u16:=dne (fun f=>k44 f u14 u1);let u17:=dne (fun f=>k50 f u15 u9);k257 u16 u17
  have k316:F 25 0→False:=fun a0=>let u0:=fun f=>k312 f;let u1:=fun f=>k315 f;k29 a0 u0 u1
  have k317:T 45 0→False:=fun a0=>let u0:=fun f=>k229 f a0;k316 u0
  have k318:T 46 0→False:=fun a0=>let u0:=fun f=>k230 f a0;k316 u0
  have k319:T 39 2→F 30 0→F 35 2→F 48 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k164 f a0;let u1:=fun f=>k245 f a0;let u2:=fun f=>k278 f;let u3:=fun f=>k283 f;let u4:=dne (fun f=>k18 f u2 u0);let u5:=dne (fun f=>k35 a1 f u1);let u6:=fun f=>k161 u4 f;let u7:=fun f=>k205 f u5;let u8:=fun f=>k241 u5 f;let u9:=dne (fun f=>k25 u6 u7 f);let u10:=dne (fun f=>k41 f u8 a2);let u11:=fun f=>k145 f u9;let u12:=fun f=>k146 f u10;let u13:=fun f=>k208 u9 f;let u14:=dne (fun f=>k14 u12 f u11);let u15:=dne (fun f=>k39 f u3 u13);let u16:=fun f=>k150 u14 f;let u17:=fun f=>k253 u15 f;k58 u17 u16 a3
  have k320:T 43 1→F 7 0→T 48 0→F 2 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k85 f a0;let u1:=fun f=>k109 f a2;let u2:=fun f=>k223 f a0;let u3:=fun f=>k265 f a2;let u4:=fun f=>k284 f;let u5:=fun f=>k286 f;let u6:=dne (fun f=>k3 f u0 a3);let u7:=dne (fun f=>k51 u3 u5 f);let u8:=fun f=>k77 u6 f;let u9:=fun f=>k82 u6 f;let u10:=fun f=>k262 f u7;let u11:=dne (fun f=>k40 u9 u4 f);let u12:=fun f=>k119 f u11;let u13:=dne (fun f=>k8 a1 f u12);let u14:=fun f=>k116 u13 f;let u15:=dne (fun f=>k27 u8 u14 f);let u16:=fun f=>k105 f u15;let u17:=fun f=>k218 u15 f;let u18:=dne (fun f=>k7 u1 f u16);let u19:=dne (fun f=>k28 f u2 u17);let u20:=fun f=>k107 u18 f;let u21:=fun f=>k219 u19 f;k46 u21 u20 u10
  have k321:T 38 0→F 0 0→F 24 2→False:=fun a0 a1 a2=>let u0:=fun f=>k138 f a0;let u1:=fun f=>k219 f a0;let u2:=fun f=>k277 f;let u3:=dne (fun f=>k13 u0 u2 f);let u4:=dne (fun f=>k28 u1 f a2);let u5:=fun f=>k61 f u3;let u6:=fun f=>k66 f u4;k0 a1 u6 u5
  have k322:F 7 0→T 48 0→F 2 2→F 43 0→F 20 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k109 f a1;let u1:=fun f=>k265 f a1;let u2:=fun f=>k284 f;let u3:=fun f=>k286 f;let u4:=fun f=>k320 f a0 a1 a2;let u5:=dne (fun f=>k51 u1 u3 f);let u6:=dne (fun f=>k53 a3 u4 f);let u7:=fun f=>k203 f u6;let u8:=fun f=>k224 f u6;let u9:=fun f=>k262 f u5;let u10:=dne (fun f=>k23 f a4 u7);let u11:=fun f=>k62 f u10;let u12:=fun f=>k321 f u11 u8;let u13:=dne (fun f=>k46 u12 f u9);let u14:=fun f=>k107 f u13;let u15:=fun f=>k220 f u13;let u16:=dne (fun f=>k7 u0 u14 f);let u17:=dne (fun f=>k28 f u15 u8);let u18:=fun f=>k105 u16 f;let u19:=fun f=>k216 f u17;let u20:=dne (fun f=>k27 u19 f u18);let u21:=fun f=>k78 f u20;let u22:=fun f=>k116 f u20;let u23:=dne (fun f=>k3 f u21 a2);let u24:=dne (fun f=>k8 a0 u22 f);let u25:=fun f=>k82 u23 f;let u26:=fun f=>k119 u24 f;k40 u25 u2 u26
  have k323:T 11 1→F 2 2→F 43 0→F 20 1→F 48 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k141 a0 f;let u1:=fun f=>k150 a0 f;let u2:=fun f=>k286 f;let u3:=dne (fun f=>k58 f u1 a4);let u4:=fun f=>k109 f u3;let u5:=fun f=>k265 f u3;let u6:=dne (fun f=>k322 f u3 a1 a2 a3);let u7:=dne (fun f=>k51 u5 u2 f);let u8:=fun f=>k112 u6 f;let u9:=fun f=>k115 u6 f;let u10:=fun f=>k262 f u7;let u11:=dne (fun f=>k16 u8 u0 f);let u12:=fun f=>k102 f u11;let u13:=dne (fun f=>k7 u4 f u12);let u14:=fun f=>k104 u13 f;let u15:=fun f=>k107 u13 f;let u16:=dne (fun f=>k27 u9 u14 f);let u17:=dne (fun f=>k46 f u15 u10);let u18:=fun f=>k218 u16 f;let u19:=fun f=>k219 f u17;let u20:=dne (fun f=>k321 u17 f u18);let u21:=dne (fun f=>k28 u19 f u18);let u22:=fun f=>k62 u20 f;let u23:=fun f=>k223 u21 f;let u24:=dne (fun f=>k23 u22 a3 f);let u25:=dne (fun f=>k53 a2 u23 f);k203 u24 u25
  have k324:T 24 1→F 38 0→F 13 2→F 31 0→F 48 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k217 f a0;let u1:=fun f=>k220 a0 f;let u2:=fun f=>k275 f;let u3:=fun f=>k286 f;let u4:=dne (fun f=>k46 a1 u1 f);let u5:=fun f=>k108 f u4;let u6:=fun f=>k262 u4 f;let u7:=dne (fun f=>k51 f u3 u6);let u8:=fun f=>k265 u7 f;let u9:=dne (fun f=>k58 u8 f a4);let u10:=fun f=>k110 f u9;let u11:=dne (fun f=>k7 f u10 u5);let u12:=fun f=>k100 u11 f;let u13:=fun f=>k103 u11 f;let u14:=dne (fun f=>k16 u12 f a2);let u15:=dne (fun f=>k27 u13 u0 f);let u16:=fun f=>k113 f u14;let u17:=fun f=>k117 f u15;let u18:=fun f=>k158 u14 f;let u19:=dne (fun f=>k8 f u16 u17);let u20:=dne (fun f=>k36 a3 u18 f);let u21:=fun f=>k95 f u19;let u22:=fun f=>k99 f u20;k6 u21 u2 u22
  have k325:T 7 2→F 23 0→F 2 2→False:=fun a0 a1 a2=>let u0:=fun f=>k117 a0 f;let u1:=fun f=>k119 a0 f;let u2:=fun f=>k284 f;let u3:=dne (fun f=>k27 a1 f u0);let u4:=dne (fun f=>k40 f u2 u1);let u5:=fun f=>k78 f u3;let u6:=fun f=>k82 f u4;k3 u6 u5 a2
  have k326:F 7 0→F 23 0→F 13 2→F 2 2→F 43 0→F 20 1→F 48 2→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k322 a0 f a3 a4 a5;let u1:=fun f=>k325 f a1 a3;let u2:=dne (fun f=>k8 a0 f u1);let u3:=dne (fun f=>k58 u0 f a6);let u4:=fun f=>k110 f u3;let u5:=fun f=>k113 u2 f;let u6:=fun f=>k116 u2 f;let u7:=dne (fun f=>k16 f u5 a2);let u8:=dne (fun f=>k27 a1 u6 f);let u9:=fun f=>k100 f u7;let u10:=fun f=>k105 f u8;k7 u9 u4 u10
  have k327:T 7 0→F 13 2→F 31 0→False:=fun a0 a1 a2=>let u0:=fun f=>k95 f a0;let u1:=fun f=>k112 a0 f;let u2:=fun f=>k275 f;let u3:=dne (fun f=>k6 u0 u2 f);let u4:=dne (fun f=>k16 u1 f a1);let u5:=fun f=>k99 u3 f;let u6:=fun f=>k158 u4 f;k36 a2 u6 u5
  have k328:F 13 2→F 2 2→F 43 0→F 20 1→F 31 0→F 48 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k327 f a0 a4;let u1:=dne (fun f=>k326 u0 f a0 a1 a2 a3 a5);let u2:=fun f=>k77 f u1;let u3:=fun f=>k216 u1 f;let u4:=dne (fun f=>k3 u2 f a1);let u5:=fun f=>k85 u4 f;let u6:=dne (fun f=>k53 a2 u5 f);let u7:=fun f=>k203 f u6;let u8:=fun f=>k224 f u6;let u9:=dne (fun f=>k23 f a3 u7);let u10:=dne (fun f=>k28 u3 f u8);let u11:=fun f=>k62 f u9;let u12:=fun f=>k321 f u11 u8;k324 u10 u12 a0 a4 a5
  have k329:T 46 2→T 49 2→False:=fun a0 a1=>let u0:=fun f=>k131 f a1;let u1:=fun f=>k190 f a1;let u2:=fun f=>k215 f a0;let u3:=fun f=>k256 f a0;let u4:=fun f=>k260 f a0;let u5:=fun f=>k270 f a1;let u6:=fun f=>k276 f;let u7:=fun f=>k280 f;let u8:=fun f=>k281 f;let u9:=fun f=>k285 f;let u10:=fun f=>k317 f;let u11:=dne (fun f=>k45 f u9 u4);let u12:=dne (fun f=>k55 u10 f u5);let u13:=fun f=>k212 f u12;let u14:=fun f=>k249 f u11;let u15:=fun f=>k306 a0 u13 f a1;let u16:=dne (fun f=>k26 f u13 u2);let u17:=fun f=>k179 f u16;let u18:=fun f=>k209 u16 f;let u19:=fun f=>k319 f u18 u3 u15;let u20:=dne (fun f=>k21 u17 f u1);let u21:=fun f=>k183 u20 f;let u22:=fun f=>k186 u20 f;let u23:=dne (fun f=>k47 f u21 u19);let u24:=fun f=>k133 f u23;let u25:=dne (fun f=>k12 u24 u6 f);let u26:=fun f=>k136 u25 f;let u27:=dne (fun f=>k54 f u22 u26);let u28:=fun f=>k126 f u27;let u29:=fun f=>k177 f u27;let u30:=dne (fun f=>k10 u28 f u0);let u31:=dne (fun f=>k20 u29 u7 f);let u32:=fun f=>k121 u30 f;let u33:=fun f=>k124 u30 f;let u34:=fun f=>k176 u31 f;let u35:=dne (fun f=>k30 f u33 u34);let u36:=fun f=>k231 u35 f;let u37:=fun f=>k233 u35 f;let u38:=dne (fun f=>k32 u36 u8 f);let u39:=fun f=>k81 f u38;let u40:=fun f=>k323 f u39 u37 u32 u15;let u41:=dne (fun f=>k328 f u39 u37 u32 u14 u15);let u42:=fun f=>k142 f u41;let u43:=fun f=>k159 u41 f;let u44:=dne (fun f=>k14 f u40 u42);let u45:=dne (fun f=>k36 u14 f u43);let u46:=fun f=>k146 u44 f;let u47:=fun f=>k247 u45 f;k41 u46 u47 u3
  have k330:T 39 0→F 30 2→F 21 0→False:=fun a0 a1 a2=>let u0:=fun f=>k163 f a0;let u1:=fun f=>k243 f a0;let u2:=fun f=>k278 f;let u3:=dne (fun f=>k18 u0 u2 f);let u4:=dne (fun f=>k35 u1 f a1);let u5:=fun f=>k162 u3 f;let u6:=fun f=>k205 f u4;k25 a2 u6 u5
  have k331:T 11 0→T 13 2→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k17 f a1;let u1:=fun f=>k102 f a1;let u2:=fun f=>k131 f a2;let u3:=fun f=>k143 a0 f;let u4:=fun f=>k146 a0 f;let u5:=fun f=>k149 a0 f;let u6:=fun f=>k190 f a2;let u7:=fun f=>k252 f a2;let u8:=dne (fun f=>k316 f);let u9:=fun f=>k318 f;let u10:=fun f=>k329 f a2;let u11:=dne (fun f=>k56 u9 f u10);let u12:=fun f=>k255 f u11;let u13:=fun f=>k307 u8 f a2;let u14:=dne (fun f=>k41 u4 u12 f);let u15:=dne (fun f=>k58 u5 f u13);let u16:=fun f=>k110 f u15;let u17:=fun f=>k242 f u14;let u18:=fun f=>k330 f u17 u3;let u19:=dne (fun f=>k7 f u16 u1);let u20:=fun f=>k106 u19 f;let u21:=fun f=>k305 f u18 u6;let u22:=fun f=>k297 f u21 u2;let u23:=fun f=>k287 f u22 u20 a2;let u24:=fun f=>k289 f u23 u0 u22 u1;let u25:=fun f=>k290 f u23 u0 u22 u1;let u26:=fun f=>k301 f u23 u20 u7;let u27:=dne (fun f=>k28 u25 u26 f);let u28:=dne (fun f=>k46 u20 u24 f);k221 u27 u28
  have k332:T 39 1→F 30 0→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k183 f a0;let u1:=fun f=>k190 f a2;let u2:=fun f=>k244 f a0;let u3:=fun f=>k270 f a2;let u4:=fun f=>k317 f;let u5:=dne (fun f=>k21 f u0 u1);let u6:=dne (fun f=>k35 a1 u2 f);let u7:=dne (fun f=>k55 u4 f u3);let u8:=fun f=>k179 u5 f;let u9:=fun f=>k211 f u6;let u10:=fun f=>k212 f u7;k26 u8 u10 u9
  have k333:T 11 1→F 2 2→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k131 f a2;let u1:=fun f=>k144 a0 f;let u2:=fun f=>k147 a0 f;let u3:=fun f=>k150 a0 f;let u4:=fun f=>k190 f a2;let u5:=fun f=>k276 f;let u6:=fun f=>k278 f;let u7:=fun f=>k280 f;let u8:=fun f=>k283 f;let u9:=fun f=>k309 u2 f a2;let u10:=dne (fun f=>k58 f u3 u9);let u11:=fun f=>k253 f u10;let u12:=dne (fun f=>k39 u11 u8 f);let u13:=fun f=>k208 f u12;let u14:=dne (fun f=>k25 f u1 u13);let u15:=fun f=>k161 f u14;let u16:=fun f=>k204 u14 f;let u17:=fun f=>k332 f u16 a2;let u18:=dne (fun f=>k18 u15 u6 f);let u19:=fun f=>k164 u18 f;let u20:=dne (fun f=>k47 f u17 u19);let u21:=fun f=>k133 f u20;let u22:=fun f=>k182 f u20;let u23:=dne (fun f=>k12 u21 u5 f);let u24:=dne (fun f=>k21 u22 f u4);let u25:=fun f=>k136 u23 f;let u26:=fun f=>k186 u24 f;let u27:=dne (fun f=>k54 f u26 u25);let u28:=fun f=>k126 f u27;let u29:=fun f=>k177 f u27;let u30:=dne (fun f=>k10 u28 f u0);let u31:=dne (fun f=>k20 u29 u7 f);let u32:=fun f=>k121 u30 f;let u33:=fun f=>k124 u30 f;let u34:=fun f=>k176 u31 f;let u35:=dne (fun f=>k323 a0 a1 f u32 u9);let u36:=dne (fun f=>k30 f u33 u34);k233 u36 u35
  have k334:T 11 2→T 44 0→F 2 2→T 49 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k126 f a1;let u1:=fun f=>k131 f a3;let u2:=fun f=>k142 a0 f;let u3:=fun f=>k148 a0 f;let u4:=fun f=>k151 a0 f;let u5:=fun f=>k177 f a1;let u6:=fun f=>k280 f;let u7:=fun f=>k318 f;let u8:=fun f=>k329 f a3;let u9:=dne (fun f=>k10 u0 f u1);let u10:=dne (fun f=>k20 u5 u6 f);let u11:=dne (fun f=>k56 u7 f u8);let u12:=fun f=>k121 u9 f;let u13:=fun f=>k124 u9 f;let u14:=fun f=>k176 u10 f;let u15:=fun f=>k255 f u11;let u16:=dne (fun f=>k30 f u13 u14);let u17:=dne (fun f=>k41 f u15 u3);let u18:=fun f=>k233 u16 f;let u19:=fun f=>k246 f u17;k328 u2 a2 u18 u12 u19 u4
  have k335:T 39 0→F 2 2→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k133 f a0;let u1:=fun f=>k182 f a0;let u2:=fun f=>k190 f a2;let u3:=fun f=>k276 f;let u4:=fun f=>k318 f;let u5:=fun f=>k329 f a2;let u6:=fun f=>k333 f a1 a2;let u7:=dne (fun f=>k12 u0 u3 f);let u8:=dne (fun f=>k21 u1 f u2);let u9:=dne (fun f=>k56 u4 f u5);let u10:=fun f=>k136 u7 f;let u11:=fun f=>k186 u8 f;let u12:=fun f=>k255 f u9;let u13:=dne (fun f=>k54 f u11 u10);let u14:=fun f=>k334 f u13 a1 a2;let u15:=dne (fun f=>k14 f u6 u14);let u16:=fun f=>k143 u15 f;let u17:=fun f=>k146 u15 f;let u18:=dne (fun f=>k330 a0 f u16);let u19:=dne (fun f=>k41 u17 u12 f);k242 u18 u19
  have k336:T 43 1→F 26 0→F 2 2→False:=fun a0 a1 a2=>let u0:=fun f=>k85 f a0;let u1:=fun f=>k234 f a0;let u2:=fun f=>k281 f;let u3:=dne (fun f=>k3 f u0 a2);let u4:=dne (fun f=>k30 a1 u1 f);let u5:=fun f=>k80 u3 f;let u6:=fun f=>k232 u4 f;k32 u5 u2 u6
  have k337:T 43 2→T 11 0→F 26 0→T 49 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k140 a1 f;let u1:=fun f=>k146 a1 f;let u2:=fun f=>k224 f a0;let u3:=dne (fun f=>k287 a0 a2 f a3);let u4:=fun f=>k318 f;let u5:=dne (fun f=>k321 u3 f u2);let u6:=fun f=>k329 f a3;let u7:=fun f=>k331 a1 f a3;let u8:=dne (fun f=>k16 u0 f u7);let u9:=dne (fun f=>k56 u4 f u6);let u10:=fun f=>k65 u5 f;let u11:=fun f=>k101 f u8;let u12:=fun f=>k106 f u3;let u13:=fun f=>k255 f u9;let u14:=dne (fun f=>k7 u12 u11 f);let u15:=dne (fun f=>k28 u10 f u2);let u16:=dne (fun f=>k41 u1 u13 f);let u17:=fun f=>k105 u14 f;let u18:=fun f=>k217 f u15;let u19:=fun f=>k248 f u16;let u20:=dne (fun f=>k303 u8 f u19);let u21:=dne (fun f=>k27 f u18 u17);k115 u20 u21
  have k338:T 11 0→F 2 2→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k131 f a2;let u1:=fun f=>k140 a0 f;let u2:=fun f=>k146 a0 f;let u3:=fun f=>k190 f a2;let u4:=fun f=>k252 f a2;let u5:=fun f=>k318 f;let u6:=fun f=>k329 f a2;let u7:=fun f=>k331 a0 f a2;let u8:=fun f=>k335 f a1 a2;let u9:=dne (fun f=>k16 u1 f u7);let u10:=dne (fun f=>k56 u5 f u6);let u11:=fun f=>k101 f u9;let u12:=fun f=>k255 f u10;let u13:=fun f=>k305 f u8 u3;let u14:=dne (fun f=>k41 u2 u12 f);let u15:=fun f=>k248 f u14;let u16:=fun f=>k297 f u13 u0;let u17:=dne (fun f=>k303 u9 f u15);let u18:=fun f=>k336 f u16 a1;let u19:=fun f=>k337 f a0 u16 a2;let u20:=fun f=>k9 u17 f;let u21:=dne (fun f=>k53 f u18 u19);let u22:=fun f=>k84 f u21;let u23:=fun f=>k115 u17 f;let u24:=dne (fun f=>k288 u21 u20 u23 f);let u25:=dne (fun f=>k301 u24 u19 f u4);let u26:=dne (fun f=>k3 u22 f a1);let u27:=fun f=>k78 u26 f;let u28:=fun f=>k106 f u25;let u29:=dne (fun f=>k7 u28 u11 f);let u30:=dne (fun f=>k27 u23 u27 f);k105 u29 u30
  have k339:F 2 2→T 49 2→False:=fun a0 a1=>let u0:=fun f=>k318 f;let u1:=fun f=>k329 f a1;let u2:=fun f=>k333 f a0 a1;let u3:=fun f=>k335 f a0 a1;let u4:=fun f=>k338 f a0 a1;let u5:=dne (fun f=>k14 u4 u2 f);let u6:=dne (fun f=>k56 u0 f u1);let u7:=fun f=>k148 u5 f;let u8:=fun f=>k151 u5 f;let u9:=fun f=>k255 f u6;let u10:=dne (fun f=>k41 f u9 u7);let u11:=fun f=>k240 f u10;let u12:=fun f=>k319 f u11 u7 u8;let u13:=fun f=>k332 f u11 a1;k47 u3 u13 u12
  have k340:T 44 0→T 49 2→False:=fun a0 a1=>let u0:=fun f=>k126 f a0;let u1:=fun f=>k131 f a1;let u2:=fun f=>k177 f a0;let u3:=fun f=>k280 f;let u4:=fun f=>k281 f;let u5:=dne (fun f=>k339 f a1);let u6:=dne (fun f=>k10 u0 f u1);let u7:=dne (fun f=>k20 u2 u3 f);let u8:=fun f=>k81 u5 f;let u9:=fun f=>k124 u6 f;let u10:=fun f=>k176 u7 f;let u11:=dne (fun f=>k30 f u9 u10);let u12:=dne (fun f=>k32 f u4 u8);k231 u11 u12
  have k341:F 35 2→F 39 0→T 49 2→False:=fun a0 a1 a2=>let u0:=dne (fun f=>k316 f);let u1:=fun f=>k318 f;let u2:=fun f=>k329 f a2;let u3:=dne (fun f=>k56 u1 f u2);let u4:=fun f=>k255 f u3;let u5:=fun f=>k307 u0 f a2;let u6:=dne (fun f=>k41 f u4 a0);let u7:=fun f=>k240 f u6;let u8:=fun f=>k319 f u7 a0 u5;let u9:=fun f=>k332 f u7 a2;k47 a1 u9 u8
  have k342:T 21 0→F 39 0→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k161 f a0;let u1:=fun f=>k204 a0 f;let u2:=fun f=>k278 f;let u3:=fun f=>k332 f u1 a2;let u4:=dne (fun f=>k18 u0 u2 f);let u5:=dne (fun f=>k47 a1 u3 f);k164 u4 u5
  have k343:T 11 0→F 13 1→T 49 2→False:=fun a0 a1 a2=>let u0:=fun f=>k140 a0 f;let u1:=fun f=>k331 a0 f a2;k16 u0 a1 u1
  have k344:F 39 0→T 49 2→False:=fun a0 a1=>let u0:=fun f=>k131 f a1;let u1:=fun f=>k190 f a1;let u2:=fun f=>k283 f;let u3:=fun f=>k284 f;let u4:=fun f=>k305 f a0 u1;let u5:=dne (fun f=>k339 f a1);let u6:=dne (fun f=>k341 f a0 a1);let u7:=fun f=>k342 f a0 a1;let u8:=fun f=>k83 u5 f;let u9:=fun f=>k148 f u6;let u10:=fun f=>k248 f u6;let u11:=fun f=>k297 f u4 u0;let u12:=fun f=>k304 u11 u10 f a1;let u13:=dne (fun f=>k40 f u3 u8);let u14:=fun f=>k118 f u13;let u15:=fun f=>k303 f u14 u10;let u16:=fun f=>k343 f u15 a1;let u17:=dne (fun f=>k14 u16 f u9);let u18:=fun f=>k144 u17 f;let u19:=fun f=>k150 u17 f;let u20:=dne (fun f=>k25 u7 u18 f);let u21:=dne (fun f=>k58 f u19 u12);let u22:=fun f=>k208 u20 f;let u23:=fun f=>k253 f u21;k39 u23 u2 u22
  have k345:T 49 2→False:=fun a0=>let u0:=fun f=>k190 f a0;let u1:=fun f=>k276 f;let u2:=fun f=>k340 f a0;let u3:=dne (fun f=>k344 f a0);let u4:=fun f=>k133 f u3;let u5:=fun f=>k182 f u3;let u6:=dne (fun f=>k12 u4 u1 f);let u7:=dne (fun f=>k21 u5 f u0);let u8:=fun f=>k136 u6 f;let u9:=fun f=>k186 u7 f;k54 u2 u9 u8
  have k346:T 8 0→F 31 0→F 13 2→F 38 2→F 6 0→F 48 2→F 7 0→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k120 a0 f;let u1:=fun f=>k129 a0 f;let u2:=fun f=>k279 f;let u3:=fun f=>k282 f;let u4:=fun f=>k317 f;let u5:=fun f=>k345 f;let u6:=dne (fun f=>k59 u1 f u5);let u7:=fun f=>k251 f u6;let u8:=fun f=>k269 f u6;let u9:=dne (fun f=>k55 u4 u8 f);let u10:=fun f=>k174 f u9;let u11:=dne (fun f=>k19 f u2 u10);let u12:=fun f=>k173 u11 f;let u13:=dne (fun f=>k38 u12 u7 f);let u14:=fun f=>k200 f u13;let u15:=fun f=>k237 f u13;let u16:=dne (fun f=>k23 u0 f u14);let u17:=dne (fun f=>k33 f u3 u15);let u18:=fun f=>k63 f u16;let u19:=fun f=>k68 f u17;let u20:=fun f=>k202 u16 f;let u21:=dne (fun f=>k0 u19 u18 f);let u22:=fun f=>k67 u21 f;let u23:=fun f=>k321 f u19 u22;let u24:=fun f=>k324 f u23 a2 a1 a5;let u25:=dne (fun f=>k28 f u24 u22);let u26:=dne (fun f=>k46 u23 f a3);let u27:=fun f=>k107 f u26;let u28:=fun f=>k216 f u25;let u29:=fun f=>k222 u25 f;let u30:=dne (fun f=>k7 a4 u27 f);let u31:=dne (fun f=>k53 u29 u20 f);let u32:=fun f=>k86 f u31;let u33:=fun f=>k105 u30 f;let u34:=fun f=>k325 f u28 u32;let u35:=dne (fun f=>k8 a6 f u34);let u36:=dne (fun f=>k27 u28 f u33);k116 u35 u36
  have k347:T 24 0→F 2 2→T 48 0→F 7 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k109 f a2;let u1:=fun f=>k216 f a0;let u2:=fun f=>k219 a0 f;let u3:=fun f=>k265 f a2;let u4:=fun f=>k286 f;let u5:=fun f=>k325 f u1 a1;let u6:=dne (fun f=>k8 a3 f u5);let u7:=dne (fun f=>k51 u3 u4 f);let u8:=fun f=>k116 u6 f;let u9:=fun f=>k262 f u7;let u10:=dne (fun f=>k27 u1 u8 f);let u11:=dne (fun f=>k46 u2 f u9);let u12:=fun f=>k105 f u10;let u13:=fun f=>k107 f u11;k7 u0 u13 u12
  have k348:T 32 0→False:=fun a0=>let u0:=fun f=>k173 f a0;let u1:=fun f=>k250 a0 f;let u2:=fun f=>k279 f;let u3:=fun f=>k317 f;let u4:=fun f=>k345 f;let u5:=dne (fun f=>k19 u0 u2 f);let u6:=dne (fun f=>k59 u1 f u4);let u7:=fun f=>k174 u5 f;let u8:=fun f=>k269 f u6;k55 u3 u8 u7
  have k349:T 0 0→F 2 2→F 48 2→T 11 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k62 a0 f;let u1:=fun f=>k68 a0 f;let u2:=fun f=>k144 a3 f;let u3:=fun f=>k150 a3 f;let u4:=fun f=>k276 f;let u5:=fun f=>k278 f;let u6:=fun f=>k280 f;let u7:=fun f=>k282 f;let u8:=fun f=>k283 f;let u9:=fun f=>k339 a1 f;let u10:=fun f=>k348 f;let u11:=dne (fun f=>k33 u1 u7 f);let u12:=dne (fun f=>k58 f u3 a2);let u13:=fun f=>k237 u11 f;let u14:=fun f=>k253 f u12;let u15:=dne (fun f=>k38 u10 f u13);let u16:=dne (fun f=>k39 u14 u8 f);let u17:=fun f=>k199 f u15;let u18:=fun f=>k208 f u16;let u19:=fun f=>k251 u15 f;let u20:=dne (fun f=>k323 a3 a1 f u17 a2);let u21:=dne (fun f=>k23 u0 u17 f);let u22:=dne (fun f=>k25 f u2 u18);let u23:=dne (fun f=>k59 f u19 u9);let u24:=fun f=>k122 f u21;let u25:=fun f=>k129 f u23;let u26:=fun f=>k161 f u22;let u27:=fun f=>k188 f u23;let u28:=fun f=>k233 f u20;let u29:=dne (fun f=>k10 u25 f u24);let u30:=dne (fun f=>k18 u26 u5 f);let u31:=fun f=>k124 u29 f;let u32:=fun f=>k127 u29 f;let u33:=fun f=>k164 u30 f;let u34:=dne (fun f=>k30 u28 u31 f);let u35:=fun f=>k176 f u34;let u36:=dne (fun f=>k20 f u6 u35);let u37:=fun f=>k177 u36 f;let u38:=dne (fun f=>k54 u37 u32 f);let u39:=fun f=>k136 f u38;let u40:=fun f=>k187 f u38;let u41:=dne (fun f=>k12 f u4 u39);let u42:=dne (fun f=>k21 u27 f u40);let u43:=fun f=>k133 u41 f;let u44:=fun f=>k183 u42 f;k47 u43 u44 u33
  have k350:T 24 2→F 0 0→F 43 1→F 39 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k67 f a0;let u1:=fun f=>k224 a0 f;let u2:=fun f=>k276 f;let u3:=fun f=>k280 f;let u4:=fun f=>k345 f;let u5:=fun f=>k348 f;let u6:=dne (fun f=>k0 a1 f u0);let u7:=dne (fun f=>k53 f a2 u1);let u8:=fun f=>k63 u6 f;let u9:=fun f=>k201 f u7;let u10:=fun f=>k233 f u7;let u11:=dne (fun f=>k23 u9 u8 f);let u12:=fun f=>k122 f u11;let u13:=fun f=>k200 u11 f;let u14:=dne (fun f=>k38 u5 f u13);let u15:=fun f=>k251 u14 f;let u16:=dne (fun f=>k59 f u15 u4);let u17:=fun f=>k129 f u16;let u18:=fun f=>k188 f u16;let u19:=dne (fun f=>k10 u17 f u12);let u20:=fun f=>k124 u19 f;let u21:=fun f=>k127 u19 f;let u22:=dne (fun f=>k30 u10 u20 f);let u23:=fun f=>k176 f u22;let u24:=dne (fun f=>k20 f u3 u23);let u25:=fun f=>k177 u24 f;let u26:=dne (fun f=>k54 u25 u21 f);let u27:=fun f=>k136 f u26;let u28:=fun f=>k187 f u26;let u29:=dne (fun f=>k12 f u2 u27);let u30:=dne (fun f=>k21 u18 f u28);let u31:=fun f=>k133 u29 f;let u32:=fun f=>k183 u30 f;k47 u31 u32 a3
  have k351:F 2 2→F 48 2→F 7 0→T 11 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k144 a3 f;let u1:=fun f=>k150 a3 f;let u2:=fun f=>k278 f;let u3:=fun f=>k283 f;let u4:=fun f=>k286 f;let u5:=fun f=>k349 f a0 a1 a3;let u6:=dne (fun f=>k58 f u1 a1);let u7:=fun f=>k253 f u6;let u8:=fun f=>k265 f u6;let u9:=fun f=>k320 f a2 u6 a0;let u10:=fun f=>k347 f a0 u6 a2;let u11:=dne (fun f=>k39 u7 u3 f);let u12:=dne (fun f=>k51 u8 u4 f);let u13:=fun f=>k208 f u11;let u14:=fun f=>k262 f u12;let u15:=dne (fun f=>k25 f u0 u13);let u16:=fun f=>k161 f u15;let u17:=dne (fun f=>k18 u16 u2 f);let u18:=fun f=>k164 u17 f;let u19:=fun f=>k350 f u5 u9 u18;let u20:=dne (fun f=>k28 u10 f u19);let u21:=fun f=>k220 u20 f;let u22:=fun f=>k321 f u5 u19;k46 u22 u21 u14
  have k352:T 26 2→F 8 0→F 39 2→False:=fun a0 a1 a2=>let u0:=fun f=>k125 f a0;let u1:=fun f=>k176 f a0;let u2:=fun f=>k276 f;let u3:=fun f=>k280 f;let u4:=fun f=>k345 f;let u5:=dne (fun f=>k10 a1 f u0);let u6:=dne (fun f=>k20 f u3 u1);let u7:=fun f=>k127 u5 f;let u8:=fun f=>k130 u5 f;let u9:=fun f=>k177 u6 f;let u10:=dne (fun f=>k54 u9 u7 f);let u11:=dne (fun f=>k59 f u8 u4);let u12:=fun f=>k136 f u10;let u13:=fun f=>k187 f u10;let u14:=fun f=>k188 f u11;let u15:=dne (fun f=>k12 f u2 u12);let u16:=dne (fun f=>k21 u14 f u13);let u17:=fun f=>k133 u15 f;let u18:=fun f=>k183 u16 f;k47 u17 u18 a2
  have k353:T 38 1→F 26 0→F 43 2→F 39 2→F 38 2→F 6 0→F 48 2→F 7 0→F 13 1→False:=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>let u0:=fun f=>k220 f a0;let u1:=fun f=>k282 f;let u2:=dne (fun f=>k289 a0 a2 a8 a1 f);let u3:=fun f=>k348 f;let u4:=fun f=>k102 u2 f;let u5:=dne (fun f=>k16 f a8 u4);let u6:=fun f=>k157 u5 f;let u7:=fun f=>k346 f u6 u4 a4 a5 a6 a7;let u8:=fun f=>k352 f u7 a3;let u9:=dne (fun f=>k30 a1 f u8);let u10:=fun f=>k124 f u9;let u11:=fun f=>k234 u9 f;let u12:=dne (fun f=>k10 u7 u10 f);let u13:=dne (fun f=>k53 f u11 a2);let u14:=fun f=>k122 u12 f;let u15:=fun f=>k201 f u13;let u16:=fun f=>k222 f u13;let u17:=dne (fun f=>k23 u15 f u14);let u18:=dne (fun f=>k28 u16 u0 f);let u19:=fun f=>k199 u17 f;let u20:=dne (fun f=>k350 u18 f u11 a3);let u21:=dne (fun f=>k38 u3 u19 f);let u22:=fun f=>k68 u20 f;let u23:=fun f=>k237 f u21;k33 u22 u1 u23
  have k354:T 20 1→F 0 2→False:=fun a0 a1=>let u0:=fun f=>k63 f a0;let u1:=fun f=>k199 a0 f;let u2:=fun f=>k282 f;let u3:=fun f=>k348 f;let u4:=dne (fun f=>k0 f u0 a1);let u5:=dne (fun f=>k38 u3 u1 f);let u6:=fun f=>k68 u4 f;let u7:=fun f=>k237 f u5;k33 u6 u2 u7
  have k355:T 20 2→F 26 0→F 39 2→False:=fun a0 a1 a2=>let u0:=fun f=>k122 f a0;let u1:=fun f=>k200 a0 f;let u2:=fun f=>k345 f;let u3:=fun f=>k348 f;let u4:=dne (fun f=>k38 u3 f u1);let u5:=fun f=>k251 u4 f;let u6:=dne (fun f=>k59 f u5 u2);let u7:=fun f=>k129 f u6;let u8:=fun f=>k352 f u7 a2;let u9:=dne (fun f=>k10 u7 f u0);let u10:=dne (fun f=>k30 a1 f u8);k124 u9 u10
  have k356:F 48 2→F 7 0→T 11 1→False:=fun a0 a1 a2=>let u0:=fun f=>k141 a2 f;let u1:=fun f=>k144 a2 f;let u2:=fun f=>k150 a2 f;let u3:=fun f=>k277 f;let u4:=fun f=>k278 f;let u5:=fun f=>k281 f;let u6:=fun f=>k283 f;let u7:=fun f=>k286 f;let u8:=dne (fun f=>k351 f a0 a1 a2);let u9:=dne (fun f=>k58 f u2 a0);let u10:=fun f=>k81 u8 f;let u11:=fun f=>k86 u8 f;let u12:=fun f=>k109 f u9;let u13:=fun f=>k253 f u9;let u14:=fun f=>k265 f u9;let u15:=dne (fun f=>k32 f u5 u10);let u16:=dne (fun f=>k39 u13 u6 f);let u17:=dne (fun f=>k51 u14 u7 f);let u18:=fun f=>k208 f u16;let u19:=fun f=>k231 f u15;let u20:=fun f=>k262 f u17;let u21:=dne (fun f=>k25 f u1 u18);let u22:=fun f=>k161 f u21;let u23:=dne (fun f=>k18 u22 u4 f);let u24:=fun f=>k164 u23 f;let u25:=fun f=>k353 f u19 u11 u24 u20 u12 a0 a1 u0;let u26:=fun f=>k355 f u19 u24;let u27:=dne (fun f=>k46 f u25 u20);let u28:=fun f=>k138 f u27;let u29:=dne (fun f=>k13 u28 u3 f);let u30:=fun f=>k61 f u29;let u31:=fun f=>k354 f u30;let u32:=dne (fun f=>k23 f u31 u26);let u33:=fun f=>k62 f u32;let u34:=fun f=>k120 f u32;let u35:=dne (fun f=>k321 u27 u33 f);let u36:=dne (fun f=>k350 u35 u33 f u24);let u37:=fun f=>k352 f u34 u24;let u38:=dne (fun f=>k30 u19 f u37);k234 u38 u36
  have k357:T 39 1→F 30 2→F 35 1→False:=fun a0 a1 a2=>let u0:=fun f=>k48 f a0;let u1:=fun f=>k183 f a0;let u2:=fun f=>k244 f a0;let u3:=fun f=>k317 f;let u4:=fun f=>k318 f;let u5:=fun f=>k344 u0 f;let u6:=dne (fun f=>k35 f u2 a1);let u7:=fun f=>k209 f u6;let u8:=fun f=>k240 u6 f;let u9:=dne (fun f=>k41 u8 a2 f);let u10:=fun f=>k256 u9 f;let u11:=dne (fun f=>k56 u4 f u10);let u12:=fun f=>k214 f u11;let u13:=dne (fun f=>k26 u7 u12 f);let u14:=fun f=>k181 f u13;let u15:=fun f=>k213 u13 f;let u16:=dne (fun f=>k21 f u1 u14);let u17:=dne (fun f=>k55 u3 f u15);let u18:=fun f=>k188 u16 f;let u19:=fun f=>k269 u17 f;k59 u18 u19 u5
  have k358:F 8 2→T 20 0→F 44 0→F 38 0→F 6 2→F 13 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k120 f a1;let u1:=fun f=>k201 a1 f;let u2:=fun f=>k297 f a2 a0;let u3:=dne (fun f=>k10 u0 f a0);let u4:=fun f=>k124 u3 f;let u5:=dne (fun f=>k30 u2 u4 f);let u6:=fun f=>k235 u5 f;let u7:=fun f=>k289 f u6 a5 u2 a4;let u8:=fun f=>k290 f u6 a5 u2 a4;let u9:=dne (fun f=>k46 a3 u7 f);let u10:=dne (fun f=>k53 u1 f u6);let u11:=fun f=>k221 f u9;let u12:=fun f=>k223 f u10;k28 u8 u12 u11
  have k359:T 22 1→F 30 2→F 35 1→False:=fun a0 a1 a2=>let u0:=fun f=>k210 a0 f;let u1:=fun f=>k214 a0 f;let u2:=fun f=>k318 f;let u3:=dne (fun f=>k35 f u0 a1);let u4:=dne (fun f=>k56 u2 u1 f);let u5:=fun f=>k240 u3 f;let u6:=fun f=>k256 f u4;k41 u5 a2 u6
  have k360:F 8 2→F 20 1→F 44 0→F 38 0→F 6 2→F 13 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k297 f a2 a0;let u1:=fun f=>k358 a0 f a2 a3 a4 a5;let u2:=dne (fun f=>k23 u1 a1 f);let u3:=fun f=>k200 u2 f;let u4:=fun f=>k203 u2 f;let u5:=fun f=>k289 f u4 a5 u0 a4;let u6:=fun f=>k290 f u4 a5 u0 a4;let u7:=fun f=>k301 f u4 a3 u3;let u8:=dne (fun f=>k28 u6 u7 f);let u9:=dne (fun f=>k46 a3 u5 f);k221 u8 u9
  have k361:T 18 0→F 22 1→False:=fun a0 a1=>let u0:=fun f=>k179 a0 f;let u1:=fun f=>k182 a0 f;let u2:=fun f=>k188 a0 f;let u3:=fun f=>k317 f;let u4:=fun f=>k344 u1 f;let u5:=dne (fun f=>k26 u0 a1 f);let u6:=dne (fun f=>k59 u2 f u4);let u7:=fun f=>k213 u5 f;let u8:=fun f=>k269 f u6;k55 u3 u8 u7
  have k362:T 48 2→T 11 1→False:=fun a0 a1=>let u0:=fun f=>k111 f a0;let u1:=fun f=>k141 a1 f;let u2:=fun f=>k144 a1 f;let u3:=fun f=>k147 a1 f;let u4:=fun f=>k254 f a0;let u5:=fun f=>k266 f a0;let u6:=fun f=>k283 f;let u7:=fun f=>k286 f;let u8:=fun f=>k309 u3 a0 f;let u9:=dne (fun f=>k39 f u6 u4);let u10:=dne (fun f=>k51 f u7 u5);let u11:=fun f=>k207 f u9;let u12:=fun f=>k261 f u10;let u13:=dne (fun f=>k25 u11 u2 f);let u14:=fun f=>k206 u13 f;let u15:=fun f=>k330 f u14 u11;let u16:=fun f=>k357 f u14 u3;let u17:=fun f=>k359 f u14 u3;let u18:=fun f=>k361 f u17;let u19:=dne (fun f=>k47 u15 u16 f);let u20:=fun f=>k184 f u19;let u21:=fun f=>k305 f u15 u20;let u22:=dne (fun f=>k21 u18 f u20);let u23:=fun f=>k186 u22 f;let u24:=fun f=>k189 u22 f;let u25:=dne (fun f=>k54 u21 u23 f);let u26:=dne (fun f=>k59 f u24 u8);let u27:=fun f=>k128 f u25;let u28:=fun f=>k129 f u26;let u29:=dne (fun f=>k360 u27 f u21 u12 u0 u1);let u30:=dne (fun f=>k10 u28 f u27);k121 u30 u29
  have k363:T 11 1→False:=fun a0=>let u0:=fun f=>k141 a0 f;let u1:=fun f=>k150 a0 f;let u2:=fun f=>k284 f;let u3:=fun f=>k286 f;let u4:=fun f=>k362 f a0;let u5:=dne (fun f=>k58 f u1 u4);let u6:=fun f=>k109 f u5;let u7:=fun f=>k265 f u5;let u8:=dne (fun f=>k356 u4 f a0);let u9:=dne (fun f=>k51 u7 u3 f);let u10:=fun f=>k112 u8 f;let u11:=fun f=>k115 u8 f;let u12:=fun f=>k118 u8 f;let u13:=fun f=>k262 f u9;let u14:=dne (fun f=>k16 u10 u0 f);let u15:=dne (fun f=>k40 u12 u2 f);let u16:=fun f=>k83 f u15;let u17:=fun f=>k102 f u14;let u18:=fun f=>k349 f u16 u4 a0;let u19:=dne (fun f=>k7 u6 f u17);let u20:=fun f=>k104 u19 f;let u21:=fun f=>k107 u19 f;let u22:=dne (fun f=>k27 u11 u20 f);let u23:=dne (fun f=>k46 f u21 u13);let u24:=fun f=>k218 u22 f;k321 u23 u18 u24
  have k364:T 26 0→F 20 1→F 31 0→T 11 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k142 a3 f;let u1:=fun f=>k151 a3 f;let u2:=fun f=>k231 a0 f;let u3:=fun f=>k233 a0 f;let u4:=fun f=>k281 f;let u5:=dne (fun f=>k328 u0 f u3 a1 a2 u1);let u6:=dne (fun f=>k32 u2 u4 f);k81 u5 u6
  have k365:T 38 0→F 26 2→T 35 0→T 11 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k42 a2 f;let u1:=fun f=>k138 f a0;let u2:=fun f=>k151 a3 f;let u3:=fun f=>k240 f a2;let u4:=fun f=>k246 f a2;let u5:=fun f=>k277 f;let u6:=fun f=>k319 f u3 u0 u2;let u7:=dne (fun f=>k13 u1 u5 f);let u8:=fun f=>k61 f u7;let u9:=fun f=>k354 f u8;let u10:=fun f=>k364 f u9 u4 a3;let u11:=dne (fun f=>k30 u10 f a1);let u12:=fun f=>k234 u11 f;let u13:=fun f=>k355 f u10 u6;let u14:=dne (fun f=>k23 f u9 u13);let u15:=fun f=>k62 f u14;let u16:=dne (fun f=>k321 a0 u15 f);k350 u16 u15 u12 u6
  have k366:F 20 1→F 26 2→T 35 0→T 11 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k42 a2 f;let u1:=fun f=>k142 a3 f;let u2:=fun f=>k151 a3 f;let u3:=fun f=>k240 f a2;let u4:=fun f=>k246 f a2;let u5:=fun f=>k319 f u3 u0 u2;let u6:=fun f=>k364 f a0 u4 a3;let u7:=dne (fun f=>k30 u6 f a1);let u8:=fun f=>k234 u7 f;let u9:=fun f=>k355 f u6 u5;let u10:=dne (fun f=>k23 f a0 u9);let u11:=fun f=>k201 u10 f;let u12:=dne (fun f=>k328 u1 f u11 a0 u4 u2);let u13:=dne (fun f=>k53 u11 u8 f);k86 u12 u13
  have k367:F 26 2→T 35 0→T 11 2→False:=fun a0 a1 a2=>let u0:=fun f=>k142 a2 f;let u1:=fun f=>k151 a2 f;let u2:=fun f=>k246 f a1;let u3:=fun f=>k327 f u0 u2;let u4:=fun f=>k365 f a0 a1 a2;let u5:=dne (fun f=>k366 f a0 a1 a2);let u6:=fun f=>k202 u5 f;let u7:=fun f=>k324 f u4 u0 u2 u1;let u8:=dne (fun f=>k354 u5 f);let u9:=fun f=>k67 u8 f;let u10:=dne (fun f=>k28 f u7 u9);let u11:=fun f=>k216 f u10;let u12:=fun f=>k222 u10 f;let u13:=dne (fun f=>k53 u12 u6 f);let u14:=fun f=>k86 f u13;let u15:=fun f=>k325 f u11 u14;let u16:=fun f=>k347 u10 u14 f u3;let u17:=dne (fun f=>k8 u3 f u15);let u18:=dne (fun f=>k58 u16 f u1);let u19:=fun f=>k110 f u18;let u20:=fun f=>k113 u17 f;let u21:=fun f=>k116 u17 f;let u22:=dne (fun f=>k16 f u20 u0);let u23:=dne (fun f=>k27 u11 u21 f);let u24:=fun f=>k100 f u22;let u25:=fun f=>k105 f u23;k7 u24 u19 u25
  have k368:T 35 0→T 11 2→False:=fun a0 a1=>let u0:=fun f=>k42 a0 f;let u1:=fun f=>k142 a1 f;let u2:=fun f=>k151 a1 f;let u3:=fun f=>k240 f a0;let u4:=fun f=>k246 f a0;let u5:=fun f=>k319 f u3 u0 u2;let u6:=dne (fun f=>k367 f a0 a1);let u7:=fun f=>k31 f u6;let u8:=fun f=>k235 u6 f;let u9:=dne (fun f=>k352 u6 f u5);let u10:=fun f=>k355 f u7 u5;let u11:=fun f=>k120 u9 f;let u12:=dne (fun f=>k23 u11 f u10);let u13:=fun f=>k202 u12 f;let u14:=dne (fun f=>k354 u12 f);let u15:=fun f=>k1 f u14;let u16:=dne (fun f=>k53 f u13 u8);let u17:=fun f=>k67 u14 f;let u18:=fun f=>k222 f u16;let u19:=fun f=>k321 f u15 u17;let u20:=fun f=>k324 f u19 u1 u4 u2;k28 u18 u20 u17
  have k369:T 20 1→T 11 2→False:=fun a0 a1=>let u0:=fun f=>k142 a1 f;let u1:=fun f=>k148 a1 f;let u2:=fun f=>k151 a1 f;let u3:=fun f=>k202 a0 f;let u4:=fun f=>k285 f;let u5:=fun f=>k318 f;let u6:=dne (fun f=>k354 a0 f);let u7:=fun f=>k368 f a1;let u8:=fun f=>k1 f u6;let u9:=dne (fun f=>k41 u7 f u1);let u10:=fun f=>k67 u6 f;let u11:=fun f=>k255 u9 f;let u12:=fun f=>k321 f u8 u10;let u13:=dne (fun f=>k56 u5 u11 f);let u14:=fun f=>k260 f u13;let u15:=dne (fun f=>k45 f u4 u14);let u16:=fun f=>k249 f u15;let u17:=fun f=>k324 f u12 u0 u16 u2;let u18:=fun f=>k327 f u0 u16;let u19:=dne (fun f=>k28 f u17 u10);let u20:=fun f=>k216 f u19;let u21:=fun f=>k222 u19 f;let u22:=dne (fun f=>k53 u21 u3 f);let u23:=fun f=>k86 f u22;let u24:=fun f=>k325 f u20 u23;let u25:=fun f=>k347 u19 u23 f u18;let u26:=dne (fun f=>k8 u18 f u24);let u27:=dne (fun f=>k58 u25 f u2);let u28:=fun f=>k110 f u27;let u29:=fun f=>k113 u26 f;let u30:=fun f=>k116 u26 f;let u31:=dne (fun f=>k16 f u29 u0);let u32:=dne (fun f=>k27 u20 u30 f);let u33:=fun f=>k100 f u31;let u34:=fun f=>k105 f u32;k7 u33 u28 u34
  have k370:F 43 0→F 43 1→T 11 2→False:=fun a0 a1 a2=>let u0:=dne (fun f=>k53 a0 a1 f);let u1:=fun f=>k86 f u0;let u2:=fun f=>k142 a2 f;let u3:=fun f=>k148 a2 f;let u4:=fun f=>k151 a2 f;let u5:=fun f=>k285 f;let u6:=fun f=>k318 f;let u7:=fun f=>k368 f a2;let u8:=fun f=>k369 f a2;let u9:=dne (fun f=>k41 u7 f u3);let u10:=fun f=>k255 u9 f;let u11:=dne (fun f=>k328 u2 u1 a0 u8 f u4);let u12:=dne (fun f=>k56 u6 u10 f);let u13:=fun f=>k249 u11 f;let u14:=fun f=>k260 f u12;k45 u13 u5 u14
  have k371:T 20 2→F 18 2→T 11 2→False:=fun a0 a1 a2=>let u0:=fun f=>k24 f a0;let u1:=fun f=>k122 f a0;let u2:=fun f=>k148 a2 f;let u3:=fun f=>k151 a2 f;let u4:=fun f=>k200 a0 f;let u5:=fun f=>k285 f;let u6:=fun f=>k318 f;let u7:=fun f=>k345 f;let u8:=fun f=>k348 f;let u9:=fun f=>k368 f a2;let u10:=dne (fun f=>k38 u8 f u4);let u11:=dne (fun f=>k41 u9 f u2);let u12:=fun f=>k251 u10 f;let u13:=fun f=>k255 u11 f;let u14:=dne (fun f=>k56 u6 u13 f);let u15:=dne (fun f=>k59 f u12 u7);let u16:=fun f=>k129 f u15;let u17:=fun f=>k188 f u15;let u18:=fun f=>k215 f u14;let u19:=fun f=>k260 f u14;let u20:=dne (fun f=>k10 u16 f u1);let u21:=dne (fun f=>k21 u17 f a1);let u22:=dne (fun f=>k45 f u5 u19);let u23:=fun f=>k124 u20 f;let u24:=fun f=>k180 u21 f;let u25:=fun f=>k249 f u22;let u26:=fun f=>k364 f u0 u25 a2;let u27:=dne (fun f=>k26 f u24 u18);let u28:=dne (fun f=>k30 u26 u23 f);let u29:=fun f=>k209 u27 f;let u30:=fun f=>k319 f u29 u2 u3;k352 u28 u16 u30
  have k372:F 18 2→T 11 2→False:=fun a0 a1=>let u0:=fun f=>k148 a1 f;let u1:=fun f=>k151 a1 f;let u2:=fun f=>k285 f;let u3:=fun f=>k318 f;let u4:=fun f=>k345 f;let u5:=fun f=>k368 f a1;let u6:=fun f=>k369 f a1;let u7:=fun f=>k371 f a0 a1;let u8:=dne (fun f=>k23 f u6 u7);let u9:=dne (fun f=>k41 u5 f u0);let u10:=fun f=>k120 f u8;let u11:=fun f=>k201 u8 f;let u12:=fun f=>k255 u9 f;let u13:=dne (fun f=>k370 u11 f a1);let u14:=dne (fun f=>k56 u3 u12 f);let u15:=fun f=>k215 f u14;let u16:=fun f=>k234 f u13;let u17:=fun f=>k260 f u14;let u18:=dne (fun f=>k45 f u2 u17);let u19:=fun f=>k249 f u18;let u20:=fun f=>k364 f u6 u19 a1;let u21:=dne (fun f=>k30 u20 u16 f);let u22:=fun f=>k125 f u21;let u23:=dne (fun f=>k352 u21 u10 f);let u24:=dne (fun f=>k10 u10 f u22);let u25:=fun f=>k130 u24 f;let u26:=dne (fun f=>k319 u23 f u0 u1);let u27:=dne (fun f=>k59 f u25 u4);let u28:=fun f=>k188 f u27;let u29:=fun f=>k209 f u26;let u30:=dne (fun f=>k21 u28 f a0);let u31:=dne (fun f=>k26 u29 f u15);k180 u30 u31
  have k373:T 11 2→False:=fun a0=>let u0:=fun f=>k148 a0 f;let u1:=fun f=>k285 f;let u2:=fun f=>k318 f;let u3:=fun f=>k368 f a0;let u4:=fun f=>k369 f a0;let u5:=dne (fun f=>k372 f a0);let u6:=dne (fun f=>k41 u3 f u0);let u7:=fun f=>k184 u5 f;let u8:=fun f=>k255 u6 f;let u9:=dne (fun f=>k56 u2 u8 f);let u10:=fun f=>k260 f u9;let u11:=dne (fun f=>k45 f u1 u10);let u12:=fun f=>k249 f u11;let u13:=fun f=>k364 f u4 u12 a0;let u14:=fun f=>k355 f u13 u7;let u15:=dne (fun f=>k23 f u4 u14);let u16:=fun f=>k120 f u15;let u17:=fun f=>k201 u15 f;let u18:=fun f=>k352 f u16 u7;let u19:=dne (fun f=>k370 u17 f a0);let u20:=dne (fun f=>k30 u13 f u18);k234 u20 u19
  have k374:F 11 0→False:=fun a0=>let u0:=fun f=>k363 f;let u1:=fun f=>k373 f;k14 a0 u0 u1
  have k375:T 13 0→False:=fun a0=>let u0:=fun f=>k140 f a0;k374 u0
  have k376:T 21 0→False:=fun a0=>let u0:=fun f=>k143 f a0;k374 u0
  have k377:T 35 0→False:=fun a0=>let u0:=fun f=>k146 f a0;k374 u0
  have k378:T 48 0→False:=fun a0=>let u0:=fun f=>k149 f a0;k374 u0
  have k379:F 26 0→T 35 1→F 39 2→F 48 2→F 20 1→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k247 f a1;let u1:=fun f=>k255 a1 f;let u2:=fun f=>k285 f;let u3:=fun f=>k318 f;let u4:=fun f=>k355 f a0 a2;let u5:=dne (fun f=>k23 f a4 u4);let u6:=dne (fun f=>k56 u3 u1 f);let u7:=fun f=>k120 f u5;let u8:=fun f=>k201 u5 f;let u9:=fun f=>k260 f u6;let u10:=fun f=>k352 f u7 a2;let u11:=dne (fun f=>k30 a0 f u10);let u12:=dne (fun f=>k45 f u2 u9);let u13:=fun f=>k234 u11 f;let u14:=fun f=>k249 f u12;let u15:=dne (fun f=>k36 u14 u0 f);let u16:=dne (fun f=>k53 u8 u13 f);let u17:=fun f=>k86 f u16;let u18:=fun f=>k159 f u15;k328 u18 u17 u8 a4 u14 a3
  have k380:T 35 1→F 39 2→F 48 2→F 20 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k247 f a0;let u1:=fun f=>k255 a0 f;let u2:=fun f=>k281 f;let u3:=fun f=>k285 f;let u4:=fun f=>k318 f;let u5:=dne (fun f=>k379 f a0 a1 a2 a3);let u6:=dne (fun f=>k56 u4 u1 f);let u7:=fun f=>k231 u5 f;let u8:=fun f=>k233 u5 f;let u9:=fun f=>k260 f u6;let u10:=dne (fun f=>k32 u7 u2 f);let u11:=dne (fun f=>k45 f u3 u9);let u12:=fun f=>k81 f u10;let u13:=fun f=>k249 f u11;let u14:=dne (fun f=>k328 f u12 u8 a3 u13 a2);let u15:=dne (fun f=>k36 u13 u0 f);k159 u14 u15
  have k381:F 39 2→F 48 2→F 20 1→False:=fun a0 a1 a2=>let u0:=fun f=>k376 f;let u1:=fun f=>k377 f;let u2:=fun f=>k380 f a0 a1 a2;let u3:=dne (fun f=>k41 u1 u2 f);let u4:=fun f=>k242 f u3;let u5:=fun f=>k330 f u4 u0;let u6:=fun f=>k357 f u4 u2;k47 u5 u6 a0
  have k382:F 13 1→F 8 2→F 48 2→F 20 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k375 f;let u1:=fun f=>k378 f;let u2:=dne (fun f=>k381 f a2 a3);let u3:=dne (fun f=>k16 u0 a0 f);let u4:=fun f=>k49 f u2;let u5:=dne (fun f=>k58 u1 f a2);let u6:=fun f=>k102 f u3;let u7:=fun f=>k110 f u5;let u8:=fun f=>k184 f u2;let u9:=fun f=>k305 f u4 u8;let u10:=dne (fun f=>k360 a1 a3 u9 f u6 a0);let u11:=dne (fun f=>k7 f u7 u6);k106 u11 u10
  have k383:T 35 2→F 48 2→F 20 1→False:=fun a0 a1 a2=>let u0:=fun f=>k43 f a0;let u1:=fun f=>k242 f a0;let u2:=fun f=>k248 f a0;let u3:=fun f=>k281 f;let u4:=fun f=>k284 f;let u5:=fun f=>k345 f;let u6:=fun f=>k359 f u1 u0;let u7:=fun f=>k361 f u6;let u8:=fun f=>k378 f;let u9:=dne (fun f=>k381 f a1 a2);let u10:=fun f=>k49 f u9;let u11:=dne (fun f=>k58 u8 f a1);let u12:=fun f=>k110 f u11;let u13:=fun f=>k184 f u9;let u14:=fun f=>k305 f u10 u13;let u15:=dne (fun f=>k21 u7 f u13);let u16:=fun f=>k186 u15 f;let u17:=fun f=>k189 u15 f;let u18:=dne (fun f=>k54 u14 u16 f);let u19:=dne (fun f=>k59 f u17 u5);let u20:=fun f=>k128 f u18;let u21:=fun f=>k129 f u19;let u22:=fun f=>k297 f u14 u20;let u23:=dne (fun f=>k382 f u20 a1 a2);let u24:=dne (fun f=>k10 u21 f u20);let u25:=fun f=>k124 u24 f;let u26:=dne (fun f=>k303 u23 f u2);let u27:=fun f=>k9 u26 f;let u28:=dne (fun f=>k30 u22 u25 f);let u29:=fun f=>k115 u26 f;let u30:=fun f=>k118 u26 f;let u31:=fun f=>k232 u28 f;let u32:=fun f=>k235 u28 f;let u33:=dne (fun f=>k32 f u3 u31);let u34:=dne (fun f=>k40 u30 u4 f);let u35:=fun f=>k80 f u33;let u36:=fun f=>k83 f u34;let u37:=fun f=>k336 f u22 u36;let u38:=dne (fun f=>k3 u35 f u36);let u39:=dne (fun f=>k53 f u37 u32);let u40:=fun f=>k78 u38 f;let u41:=fun f=>k201 f u39;let u42:=dne (fun f=>k288 u39 u27 u29 f);let u43:=dne (fun f=>k23 u41 a2 f);let u44:=dne (fun f=>k27 u29 u40 f);let u45:=fun f=>k105 f u44;let u46:=fun f=>k200 u43 f;let u47:=dne (fun f=>k301 u42 u32 f u46);let u48:=dne (fun f=>k7 f u12 u45);k106 u48 u47
  have k384:F 48 2→F 20 1→False:=fun a0 a1=>let u0:=fun f=>k281 f;let u1:=fun f=>k285 f;let u2:=fun f=>k318 f;let u3:=fun f=>k345 f;let u4:=fun f=>k348 f;let u5:=fun f=>k377 f;let u6:=dne (fun f=>k381 f a0 a1);let u7:=fun f=>k383 f a0 a1;let u8:=dne (fun f=>k41 u5 f u7);let u9:=fun f=>k184 f u6;let u10:=fun f=>k247 f u8;let u11:=fun f=>k255 u8 f;let u12:=dne (fun f=>k319 u6 f u7 a0);let u13:=dne (fun f=>k56 u2 u11 f);let u14:=fun f=>k209 f u12;let u15:=fun f=>k215 f u13;let u16:=fun f=>k260 f u13;let u17:=dne (fun f=>k26 u14 f u15);let u18:=dne (fun f=>k45 f u1 u16);let u19:=fun f=>k180 f u17;let u20:=fun f=>k249 f u18;let u21:=dne (fun f=>k21 f u19 u9);let u22:=dne (fun f=>k36 u20 u10 f);let u23:=fun f=>k159 f u22;let u24:=fun f=>k188 u21 f;let u25:=dne (fun f=>k59 u24 f u3);let u26:=fun f=>k130 f u25;let u27:=fun f=>k251 f u25;let u28:=dne (fun f=>k38 u4 u27 f);let u29:=fun f=>k200 f u28;let u30:=dne (fun f=>k23 f a1 u29);let u31:=fun f=>k120 f u30;let u32:=fun f=>k201 u30 f;let u33:=dne (fun f=>k328 u23 f u32 a1 u20 a0);let u34:=dne (fun f=>k10 u31 u26 f);let u35:=fun f=>k81 u33 f;let u36:=fun f=>k86 u33 f;let u37:=fun f=>k125 u34 f;let u38:=dne (fun f=>k32 f u0 u35);let u39:=dne (fun f=>k53 u32 f u36);let u40:=fun f=>k231 f u38;let u41:=fun f=>k234 f u39;k30 u40 u41 u37
  have k385:T 8 2→T 2 2→F 20 1→False:=fun a0 a1 a2=>let u0:=fun f=>k81 a1 f;let u1:=fun f=>k86 a1 f;let u2:=fun f=>k122 a0 f;let u3:=fun f=>k125 a0 f;let u4:=fun f=>k281 f;let u5:=dne (fun f=>k23 f a2 u2);let u6:=dne (fun f=>k32 f u4 u0);let u7:=fun f=>k201 u5 f;let u8:=fun f=>k231 f u6;let u9:=dne (fun f=>k30 u8 f u3);let u10:=dne (fun f=>k53 u7 f u1);k234 u9 u10
  have k386:F 8 0→T 26 2→F 8 2→F 22 2→F 30 1→False:=fun a0 a1 a2 a3 a4=>let u0:=dne (fun f=>k10 a0 f a2);let u1:=fun f=>k130 u0 f;let u2:=fun f=>k345 f;let u3:=dne (fun f=>k352 a1 a0 f);let u4:=dne (fun f=>k59 f u1 u2);let u5:=fun f=>k184 f u3;let u6:=fun f=>k188 f u4;let u7:=fun f=>k245 f u3;let u8:=dne (fun f=>k21 u6 f u5);let u9:=dne (fun f=>k35 f a4 u7);let u10:=fun f=>k180 u8 f;let u11:=fun f=>k209 f u9;k26 u11 u10 a3
  have k387:T 8 0→F 20 1→False:=fun a0 a1=>let u0:=fun f=>k120 a0 f;let u1:=fun f=>k129 a0 f;let u2:=fun f=>k345 f;let u3:=fun f=>k348 f;let u4:=dne (fun f=>k23 u0 a1 f);let u5:=dne (fun f=>k59 u1 f u2);let u6:=fun f=>k200 u4 f;let u7:=fun f=>k251 f u5;k38 u3 u7 u6
  have k388:T 31 2→F 20 1→False:=fun a0 a1=>let u0:=fun f=>k37 f a0;let u1:=fun f=>k159 f a0;let u2:=fun f=>k248 a0 f;let u3:=fun f=>k281 f;let u4:=fun f=>k318 f;let u5:=fun f=>k327 f u1 u0;let u6:=fun f=>k375 f;let u7:=fun f=>k377 f;let u8:=dne (fun f=>k384 f a1);let u9:=fun f=>k387 f a1;let u10:=dne (fun f=>k16 u6 f u1);let u11:=dne (fun f=>k41 u7 f u2);let u12:=fun f=>k101 f u10;let u13:=fun f=>k111 f u8;let u14:=fun f=>k113 f u10;let u15:=fun f=>k241 f u11;let u16:=fun f=>k255 u11 f;let u17:=dne (fun f=>k7 f u12 u13);let u18:=dne (fun f=>k8 u5 u14 f);let u19:=dne (fun f=>k56 u4 u16 f);let u20:=fun f=>k103 u17 f;let u21:=fun f=>k215 f u19;let u22:=dne (fun f=>k325 u18 u20 f);let u23:=fun f=>k385 f u22 a1;let u24:=fun f=>k386 u9 f u23 u21 u15;let u25:=dne (fun f=>k10 u9 f u23);let u26:=fun f=>k81 u22 f;let u27:=fun f=>k124 u25 f;let u28:=dne (fun f=>k30 f u27 u24);let u29:=dne (fun f=>k32 f u3 u26);k231 u28 u29
  have k389:T 35 1→F 31 2→False:=fun a0 a1=>let u0:=fun f=>k247 f a0;let u1:=fun f=>k255 a0 f;let u2:=fun f=>k285 f;let u3:=fun f=>k318 f;let u4:=dne (fun f=>k36 f u0 a1);let u5:=dne (fun f=>k56 u3 u1 f);let u6:=fun f=>k249 u4 f;let u7:=fun f=>k260 f u5;k45 u6 u2 u7
  have k390:F 8 2→F 20 1→False:=fun a0 a1=>let u0:=fun f=>k284 f;let u1:=fun f=>k286 f;let u2:=fun f=>k376 f;let u3:=fun f=>k377 f;let u4:=dne (fun f=>k384 f a1);let u5:=fun f=>k387 f a1;let u6:=fun f=>k388 f a1;let u7:=fun f=>k389 f u6;let u8:=dne (fun f=>k10 u5 f a0);let u9:=dne (fun f=>k41 u3 u7 f);let u10:=fun f=>k111 f u4;let u11:=fun f=>k124 u8 f;let u12:=fun f=>k242 f u9;let u13:=fun f=>k266 f u4;let u14:=fun f=>k330 f u12 u2;let u15:=fun f=>k357 f u12 u7;let u16:=dne (fun f=>k47 u14 u15 f);let u17:=dne (fun f=>k51 f u1 u13);let u18:=fun f=>k184 f u16;let u19:=fun f=>k261 f u17;let u20:=fun f=>k305 f u14 u18;let u21:=dne (fun f=>k360 a0 a1 u20 u19 u10 f);let u22:=fun f=>k101 f u21;let u23:=fun f=>k297 f u20 a0;let u24:=dne (fun f=>k303 u21 f u6);let u25:=dne (fun f=>k7 f u22 u10);let u26:=fun f=>k9 u24 f;let u27:=dne (fun f=>k30 u23 u11 f);let u28:=fun f=>k103 u25 f;let u29:=fun f=>k118 u24 f;let u30:=fun f=>k235 u27 f;let u31:=dne (fun f=>k40 u29 u0 f);let u32:=fun f=>k83 f u31;let u33:=fun f=>k336 f u23 u32;let u34:=dne (fun f=>k53 f u33 u30);let u35:=fun f=>k201 f u34;let u36:=dne (fun f=>k288 u34 u26 u28 f);let u37:=dne (fun f=>k301 u36 u30 u19 f);let u38:=dne (fun f=>k23 u35 a1 f);k200 u38 u37
  have k391:F 20 1→False:=fun a0=>let u0:=fun f=>k376 f;let u1:=fun f=>k377 f;let u2:=fun f=>k388 f a0;let u3:=fun f=>k389 f u2;let u4:=dne (fun f=>k390 f a0);let u5:=dne (fun f=>k41 u1 u3 f);let u6:=fun f=>k128 u4 f;let u7:=fun f=>k242 f u5;let u8:=fun f=>k330 f u7 u0;let u9:=fun f=>k357 f u7 u3;let u10:=fun f=>k359 f u7 u3;let u11:=fun f=>k361 f u10;let u12:=dne (fun f=>k47 u8 u9 f);let u13:=fun f=>k184 f u12;let u14:=fun f=>k305 f u8 u13;let u15:=dne (fun f=>k21 u11 f u13);let u16:=dne (fun f=>k54 u14 f u6);k186 u15 u16
  have k392:T 8 1→False:=fun a0=>let u0:=fun f=>k11 a0 f;let u1:=fun f=>k121 a0 f;k390 u0 u1
  have k393:T 43 1→False:=fun a0=>let u0:=fun f=>k202 f a0;k391 u0
  have k394:T 10 2→False:=fun a0=>let u0:=fun f=>k61 f a0;let u1:=fun f=>k354 f u0;k391 u1
  have k395:T 24 2→False:=fun a0=>let u0:=fun f=>k67 f a0;let u1:=fun f=>k354 f u0;k391 u1
  have k396:F 10 0→False:=fun a0=>let u0:=fun f=>k277 f;let u1:=fun f=>k394 f;k13 a0 u0 u1
  have k397:T 38 0→False:=fun a0=>let u0:=fun f=>k138 f a0;k396 u0
  have k398:F 35 1→False:=fun a0=>let u0:=fun f=>k345 f;let u1:=fun f=>k376 f;let u2:=fun f=>k377 f;let u3:=fun f=>k392 f;let u4:=dne (fun f=>k41 u2 a0 f);let u5:=fun f=>k242 f u4;let u6:=fun f=>k330 f u5 u1;let u7:=fun f=>k357 f u5 a0;let u8:=fun f=>k359 f u5 a0;let u9:=fun f=>k361 f u8;let u10:=dne (fun f=>k47 u6 u7 f);let u11:=fun f=>k184 f u10;let u12:=fun f=>k305 f u6 u11;let u13:=dne (fun f=>k21 u9 f u11);let u14:=fun f=>k186 u13 f;let u15:=fun f=>k189 u13 f;let u16:=dne (fun f=>k54 u12 u14 f);let u17:=dne (fun f=>k59 f u15 u0);let u18:=fun f=>k128 f u16;let u19:=fun f=>k129 f u17;k10 u19 u3 u18
  have k399:T 31 0→False:=fun a0=>let u0:=fun f=>k37 a0 f;let u1:=fun f=>k389 f u0;k398 u1
  have k400:T 5 2→False:=fun a0=>let u0:=fun f=>k99 a0 f;let u1:=fun f=>k389 f u0;k398 u1
  have k401:T 13 2→False:=fun a0=>let u0:=fun f=>k159 a0 f;let u1:=fun f=>k389 f u0;k398 u1
  have k402:T 7 0→False:=fun a0=>let u0:=fun f=>k95 f a0;let u1:=fun f=>k275 f;let u2:=fun f=>k400 f;k6 u0 u1 u2
  have k403:F 13 1→False:=fun a0=>let u0:=fun f=>k375 f;let u1:=fun f=>k401 f;k16 u0 a0 u1
  have k404:T 6 1→False:=fun a0=>let u0:=fun f=>k101 a0 f;k403 u0
  have k405:T 7 1→False:=fun a0=>let u0:=fun f=>k113 a0 f;k403 u0
  have k406:F 7 2→False:=fun a0=>let u0:=fun f=>k402 f;let u1:=fun f=>k405 f;k8 u0 u1 a0
  have k407:T 23 2→False:=fun a0=>let u0:=fun f=>k117 f a0;k406 u0
  have k408:T 2 0→False:=fun a0=>let u0:=fun f=>k4 a0 f;let u1:=fun f=>k77 a0 f;let u2:=fun f=>k325 f u1 u0;k406 u2
  have k409:T 23 0→False:=fun a0=>let u0:=fun f=>k103 f a0;let u1:=fun f=>k216 a0 f;let u2:=fun f=>k395 f;let u3:=fun f=>k397 f;let u4:=fun f=>k399 f;let u5:=fun f=>k401 f;let u6:=fun f=>k404 f;let u7:=dne (fun f=>k7 u0 u6 f);let u8:=dne (fun f=>k28 u1 f u2);let u9:=fun f=>k111 u7 f;k324 u8 u3 u5 u4 u9
  have k410:F 2 2→False:=fun a0=>let u0:=fun f=>k407 f;let u1:=fun f=>k408 f;let u2:=fun f=>k409 f;let u3:=dne (fun f=>k3 u1 f a0);let u4:=dne (fun f=>k27 u2 f u0);k78 u3 u4
  have k411:F 23 1→False:=fun a0=>let u0:=fun f=>k407 f;let u1:=fun f=>k409 f;k27 u1 a0 u0
  have k412:T 43 2→False:=fun a0=>let u0:=fun f=>k86 f a0;k410 u0
  have k413:T 24 1→False:=fun a0=>let u0:=fun f=>k217 f a0;k411 u0
  have k414:F 43 0→False:=fun a0=>let u0:=fun f=>k393 f;let u1:=fun f=>k412 f;k53 a0 u0 u1
  have k415:F 24 0→False:=fun a0=>let u0:=fun f=>k395 f;let u1:=fun f=>k413 f;k28 a0 u1 u0
  have k416:False:=let u0:=dne (fun f=>k414 f);let u1:=dne (fun f=>k415 f);k222 u1 u0
  exact k416
