theorem PEqualNP.Outside.L_lib_27478 : (∀ (E : List (Nat × Nat)),
  E = [(0, 2), (0, 6), (0, 7), (0, 34), (1, 7), (1, 17), (1, 22), (1, 38), (2, 15), (2, 18), (3, 9), (3, 25), (3, 28), (3, 29), (4, 11), (4, 16), (4, 35), (5, 11), (5, 27), (5, 35), (6, 8), (6, 15), (6, 25), (6, 28), (6, 36), (7, 23), (7, 32), (8, 22), (8, 23), (8, 32), (9, 17), (9, 33), (10, 17), (10, 25), (10, 33), (11, 19), (11, 21), (11, 26), (11, 31), (11, 38), (12, 19), (12, 27), (12, 31), (12, 35), (13, 15), (13, 16), (13, 18), (14, 18), (14, 22), (14, 38), (15, 23), (16, 24), (16, 39), (17, 29), (18, 20), (18, 34), (19, 39), (20, 22), (20, 32), (21, 24), (21, 39), (23, 38), (24, 26), (24, 30), (25, 37), (26, 27), (27, 30), (28, 33), (29, 36), (29, 37), (30, 31), (30, 38), (32, 34), (33, 36), (33, 37), (35, 39)] →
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
  let c : Nat → Fin 3 := fun v => perm (col 11) (col 38) (col v)
  let T : Nat → Fin 3 → Prop := fun v k => c v = k
  let F : Nat → Fin 3 → Prop := fun v k => c v ≠ k
  have e0:c 0≠c 2:=perm_ne he39 he0
  have e1:c 0≠c 6:=perm_ne he39 he1
  have e2:c 0≠c 7:=perm_ne he39 he2
  have e3:c 0≠c 34:=perm_ne he39 he3
  have e4:c 1≠c 7:=perm_ne he39 he4
  have e5:c 1≠c 17:=perm_ne he39 he5
  have e6:c 1≠c 22:=perm_ne he39 he6
  have e7:c 1≠c 38:=perm_ne he39 he7
  have e8:c 2≠c 15:=perm_ne he39 he8
  have e9:c 2≠c 18:=perm_ne he39 he9
  have e10:c 3≠c 9:=perm_ne he39 he10
  have e11:c 3≠c 25:=perm_ne he39 he11
  have e12:c 3≠c 28:=perm_ne he39 he12
  have e13:c 3≠c 29:=perm_ne he39 he13
  have e14:c 4≠c 11:=perm_ne he39 he14
  have e15:c 4≠c 16:=perm_ne he39 he15
  have e16:c 4≠c 35:=perm_ne he39 he16
  have e17:c 5≠c 11:=perm_ne he39 he17
  have e18:c 5≠c 27:=perm_ne he39 he18
  have e19:c 5≠c 35:=perm_ne he39 he19
  have e20:c 6≠c 8:=perm_ne he39 he20
  have e21:c 6≠c 15:=perm_ne he39 he21
  have e22:c 6≠c 25:=perm_ne he39 he22
  have e23:c 6≠c 28:=perm_ne he39 he23
  have e24:c 6≠c 36:=perm_ne he39 he24
  have e25:c 7≠c 23:=perm_ne he39 he25
  have e26:c 7≠c 32:=perm_ne he39 he26
  have e27:c 8≠c 22:=perm_ne he39 he27
  have e28:c 8≠c 23:=perm_ne he39 he28
  have e29:c 8≠c 32:=perm_ne he39 he29
  have e30:c 9≠c 17:=perm_ne he39 he30
  have e31:c 9≠c 33:=perm_ne he39 he31
  have e32:c 10≠c 17:=perm_ne he39 he32
  have e33:c 10≠c 25:=perm_ne he39 he33
  have e34:c 10≠c 33:=perm_ne he39 he34
  have e35:c 11≠c 19:=perm_ne he39 he35
  have e36:c 11≠c 21:=perm_ne he39 he36
  have e37:c 11≠c 26:=perm_ne he39 he37
  have e38:c 11≠c 31:=perm_ne he39 he38
  have e39:c 11≠c 38:=perm_ne he39 he39
  have e40:c 12≠c 19:=perm_ne he39 he40
  have e41:c 12≠c 27:=perm_ne he39 he41
  have e42:c 12≠c 31:=perm_ne he39 he42
  have e43:c 12≠c 35:=perm_ne he39 he43
  have e44:c 13≠c 15:=perm_ne he39 he44
  have e45:c 13≠c 16:=perm_ne he39 he45
  have e46:c 13≠c 18:=perm_ne he39 he46
  have e47:c 14≠c 18:=perm_ne he39 he47
  have e48:c 14≠c 22:=perm_ne he39 he48
  have e49:c 14≠c 38:=perm_ne he39 he49
  have e50:c 15≠c 23:=perm_ne he39 he50
  have e51:c 16≠c 24:=perm_ne he39 he51
  have e52:c 16≠c 39:=perm_ne he39 he52
  have e53:c 17≠c 29:=perm_ne he39 he53
  have e54:c 18≠c 20:=perm_ne he39 he54
  have e55:c 18≠c 34:=perm_ne he39 he55
  have e56:c 19≠c 39:=perm_ne he39 he56
  have e57:c 20≠c 22:=perm_ne he39 he57
  have e58:c 20≠c 32:=perm_ne he39 he58
  have e59:c 21≠c 24:=perm_ne he39 he59
  have e60:c 21≠c 39:=perm_ne he39 he60
  have e61:c 23≠c 38:=perm_ne he39 he61
  have e62:c 24≠c 26:=perm_ne he39 he62
  have e63:c 24≠c 30:=perm_ne he39 he63
  have e64:c 25≠c 37:=perm_ne he39 he64
  have e65:c 26≠c 27:=perm_ne he39 he65
  have e66:c 27≠c 30:=perm_ne he39 he66
  have e67:c 28≠c 33:=perm_ne he39 he67
  have e68:c 29≠c 36:=perm_ne he39 he68
  have e69:c 29≠c 37:=perm_ne he39 he69
  have e70:c 30≠c 31:=perm_ne he39 he70
  have e71:c 30≠c 38:=perm_ne he39 he71
  have e72:c 32≠c 34:=perm_ne he39 he72
  have e73:c 33≠c 36:=perm_ne he39 he73
  have e74:c 33≠c 37:=perm_ne he39 he74
  have e75:c 35≠c 39:=perm_ne he39 he75
  have hu0 : c 11 = 0 := perm_a _ _
  have hv0 : c 38 = 1 := perm_b he39
  have k0:F 0 0→F 0 1→F 0 2→False:=@B (c 0)
  have k1:F 1 0→F 1 1→F 1 2→False:=@B (c 1)
  have k2:F 2 0→F 2 1→F 2 2→False:=@B (c 2)
  have k3:F 3 0→F 3 1→F 3 2→False:=@B (c 3)
  have k4:F 4 0→F 4 1→F 4 2→False:=@B (c 4)
  have k5:F 5 0→F 5 1→F 5 2→False:=@B (c 5)
  have k6:F 6 0→F 6 1→F 6 2→False:=@B (c 6)
  have k7:F 7 0→F 7 1→F 7 2→False:=@B (c 7)
  have k8:F 8 0→F 8 1→F 8 2→False:=@B (c 8)
  have k9:F 9 0→F 9 1→F 9 2→False:=@B (c 9)
  have k10:F 10 0→F 10 1→F 10 2→False:=@B (c 10)
  have k11:F 12 0→F 12 1→F 12 2→False:=@B (c 12)
  have k12:F 13 0→F 13 1→F 13 2→False:=@B (c 13)
  have k13:F 14 0→F 14 1→F 14 2→False:=@B (c 14)
  have k14:F 15 0→F 15 1→F 15 2→False:=@B (c 15)
  have k15:F 16 0→F 16 1→F 16 2→False:=@B (c 16)
  have k16:F 17 0→F 17 1→F 17 2→False:=@B (c 17)
  have k17:F 18 0→F 18 1→F 18 2→False:=@B (c 18)
  have k18:F 19 0→F 19 1→F 19 2→False:=@B (c 19)
  have k19:F 20 0→F 20 1→F 20 2→False:=@B (c 20)
  have k20:F 21 0→F 21 1→F 21 2→False:=@B (c 21)
  have k21:F 22 0→F 22 1→F 22 2→False:=@B (c 22)
  have k22:F 23 0→F 23 1→F 23 2→False:=@B (c 23)
  have k23:F 24 0→F 24 1→F 24 2→False:=@B (c 24)
  have k24:F 25 0→F 25 1→F 25 2→False:=@B (c 25)
  have k25:F 26 0→F 26 1→F 26 2→False:=@B (c 26)
  have k26:F 27 0→F 27 1→F 27 2→False:=@B (c 27)
  have k27:F 28 0→F 28 1→F 28 2→False:=@B (c 28)
  have k28:F 29 0→F 29 1→F 29 2→False:=@B (c 29)
  have k29:F 30 0→F 30 1→F 30 2→False:=@B (c 30)
  have k30:F 31 0→F 31 1→F 31 2→False:=@B (c 31)
  have k31:F 32 0→F 32 1→F 32 2→False:=@B (c 32)
  have k32:F 33 0→F 33 1→F 33 2→False:=@B (c 33)
  have k33:F 34 0→F 34 1→F 34 2→False:=@B (c 34)
  have k34:F 35 0→F 35 1→F 35 2→False:=@B (c 35)
  have k35:F 36 0→F 36 1→F 36 2→False:=@B (c 36)
  have k36:F 37 0→F 37 1→F 37 2→False:=@B (c 37)
  have k37:F 39 0→F 39 1→F 39 2→False:=@B (c 39)
  have k38:T 0 0→T 2 0→False:=fun u v=>e0 (u.trans v.symm)
  have k39:T 0 2→T 2 2→False:=fun u v=>e0 (u.trans v.symm)
  have k40:T 0 0→T 6 0→False:=fun u v=>e1 (u.trans v.symm)
  have k41:T 0 1→T 6 1→False:=fun u v=>e1 (u.trans v.symm)
  have k42:T 0 2→T 6 2→False:=fun u v=>e1 (u.trans v.symm)
  have k43:T 0 0→T 7 0→False:=fun u v=>e2 (u.trans v.symm)
  have k44:T 0 1→T 7 1→False:=fun u v=>e2 (u.trans v.symm)
  have k45:T 0 2→T 7 2→False:=fun u v=>e2 (u.trans v.symm)
  have k46:T 0 0→T 34 0→False:=fun u v=>e3 (u.trans v.symm)
  have k47:T 0 1→T 34 1→False:=fun u v=>e3 (u.trans v.symm)
  have k48:T 0 2→T 34 2→False:=fun u v=>e3 (u.trans v.symm)
  have k49:T 1 0→T 7 0→False:=fun u v=>e4 (u.trans v.symm)
  have k50:T 1 2→T 7 2→False:=fun u v=>e4 (u.trans v.symm)
  have k51:T 1 0→T 17 0→False:=fun u v=>e5 (u.trans v.symm)
  have k52:T 1 2→T 17 2→False:=fun u v=>e5 (u.trans v.symm)
  have k53:T 1 0→T 22 0→False:=fun u v=>e6 (u.trans v.symm)
  have k54:T 1 2→T 22 2→False:=fun u v=>e6 (u.trans v.symm)
  have k55:T 1 1→T 38 1→False:=fun u v=>e7 (u.trans v.symm)
  have k56:T 2 0→T 15 0→False:=fun u v=>e8 (u.trans v.symm)
  have k57:T 2 1→T 15 1→False:=fun u v=>e8 (u.trans v.symm)
  have k58:T 2 2→T 15 2→False:=fun u v=>e8 (u.trans v.symm)
  have k59:T 2 0→T 18 0→False:=fun u v=>e9 (u.trans v.symm)
  have k60:T 2 1→T 18 1→False:=fun u v=>e9 (u.trans v.symm)
  have k61:T 2 2→T 18 2→False:=fun u v=>e9 (u.trans v.symm)
  have k62:T 3 0→T 9 0→False:=fun u v=>e10 (u.trans v.symm)
  have k63:T 3 1→T 9 1→False:=fun u v=>e10 (u.trans v.symm)
  have k64:T 3 2→T 9 2→False:=fun u v=>e10 (u.trans v.symm)
  have k65:T 3 0→T 25 0→False:=fun u v=>e11 (u.trans v.symm)
  have k66:T 3 1→T 25 1→False:=fun u v=>e11 (u.trans v.symm)
  have k67:T 3 2→T 25 2→False:=fun u v=>e11 (u.trans v.symm)
  have k68:T 3 0→T 28 0→False:=fun u v=>e12 (u.trans v.symm)
  have k69:T 3 1→T 28 1→False:=fun u v=>e12 (u.trans v.symm)
  have k70:T 3 2→T 28 2→False:=fun u v=>e12 (u.trans v.symm)
  have k71:T 3 0→T 29 0→False:=fun u v=>e13 (u.trans v.symm)
  have k72:T 3 1→T 29 1→False:=fun u v=>e13 (u.trans v.symm)
  have k73:T 3 2→T 29 2→False:=fun u v=>e13 (u.trans v.symm)
  have k74:T 4 0→T 11 0→False:=fun u v=>e14 (u.trans v.symm)
  have k75:T 4 2→T 16 2→False:=fun u v=>e15 (u.trans v.symm)
  have k76:T 4 1→T 35 1→False:=fun u v=>e16 (u.trans v.symm)
  have k77:T 5 0→T 11 0→False:=fun u v=>e17 (u.trans v.symm)
  have k78:T 5 1→T 27 1→False:=fun u v=>e18 (u.trans v.symm)
  have k79:T 5 2→T 27 2→False:=fun u v=>e18 (u.trans v.symm)
  have k80:T 5 1→T 35 1→False:=fun u v=>e19 (u.trans v.symm)
  have k81:T 5 2→T 35 2→False:=fun u v=>e19 (u.trans v.symm)
  have k82:T 6 0→T 8 0→False:=fun u v=>e20 (u.trans v.symm)
  have k83:T 6 1→T 8 1→False:=fun u v=>e20 (u.trans v.symm)
  have k84:T 6 2→T 8 2→False:=fun u v=>e20 (u.trans v.symm)
  have k85:T 6 0→T 15 0→False:=fun u v=>e21 (u.trans v.symm)
  have k86:T 6 1→T 15 1→False:=fun u v=>e21 (u.trans v.symm)
  have k87:T 6 2→T 15 2→False:=fun u v=>e21 (u.trans v.symm)
  have k88:T 6 0→T 25 0→False:=fun u v=>e22 (u.trans v.symm)
  have k89:T 6 1→T 25 1→False:=fun u v=>e22 (u.trans v.symm)
  have k90:T 6 2→T 25 2→False:=fun u v=>e22 (u.trans v.symm)
  have k91:T 6 0→T 28 0→False:=fun u v=>e23 (u.trans v.symm)
  have k92:T 6 2→T 28 2→False:=fun u v=>e23 (u.trans v.symm)
  have k93:T 6 0→T 36 0→False:=fun u v=>e24 (u.trans v.symm)
  have k94:T 6 2→T 36 2→False:=fun u v=>e24 (u.trans v.symm)
  have k95:T 7 0→T 23 0→False:=fun u v=>e25 (u.trans v.symm)
  have k96:T 7 2→T 23 2→False:=fun u v=>e25 (u.trans v.symm)
  have k97:T 7 0→T 32 0→False:=fun u v=>e26 (u.trans v.symm)
  have k98:T 7 1→T 32 1→False:=fun u v=>e26 (u.trans v.symm)
  have k99:T 7 2→T 32 2→False:=fun u v=>e26 (u.trans v.symm)
  have k100:T 8 0→T 22 0→False:=fun u v=>e27 (u.trans v.symm)
  have k101:T 8 1→T 22 1→False:=fun u v=>e27 (u.trans v.symm)
  have k102:T 8 2→T 22 2→False:=fun u v=>e27 (u.trans v.symm)
  have k103:T 8 0→T 23 0→False:=fun u v=>e28 (u.trans v.symm)
  have k104:T 8 2→T 23 2→False:=fun u v=>e28 (u.trans v.symm)
  have k105:T 8 0→T 32 0→False:=fun u v=>e29 (u.trans v.symm)
  have k106:T 8 1→T 32 1→False:=fun u v=>e29 (u.trans v.symm)
  have k107:T 8 2→T 32 2→False:=fun u v=>e29 (u.trans v.symm)
  have k108:T 9 0→T 17 0→False:=fun u v=>e30 (u.trans v.symm)
  have k109:T 9 1→T 17 1→False:=fun u v=>e30 (u.trans v.symm)
  have k110:T 9 2→T 17 2→False:=fun u v=>e30 (u.trans v.symm)
  have k111:T 9 0→T 33 0→False:=fun u v=>e31 (u.trans v.symm)
  have k112:T 9 1→T 33 1→False:=fun u v=>e31 (u.trans v.symm)
  have k113:T 9 2→T 33 2→False:=fun u v=>e31 (u.trans v.symm)
  have k114:T 10 0→T 17 0→False:=fun u v=>e32 (u.trans v.symm)
  have k115:T 10 1→T 17 1→False:=fun u v=>e32 (u.trans v.symm)
  have k116:T 10 2→T 17 2→False:=fun u v=>e32 (u.trans v.symm)
  have k117:T 10 0→T 25 0→False:=fun u v=>e33 (u.trans v.symm)
  have k118:T 10 1→T 25 1→False:=fun u v=>e33 (u.trans v.symm)
  have k119:T 10 2→T 25 2→False:=fun u v=>e33 (u.trans v.symm)
  have k120:T 10 0→T 33 0→False:=fun u v=>e34 (u.trans v.symm)
  have k121:T 10 1→T 33 1→False:=fun u v=>e34 (u.trans v.symm)
  have k122:T 10 2→T 33 2→False:=fun u v=>e34 (u.trans v.symm)
  have k123:T 11 0→T 19 0→False:=fun u v=>e35 (u.trans v.symm)
  have k124:T 11 0→T 21 0→False:=fun u v=>e36 (u.trans v.symm)
  have k125:T 11 0→T 26 0→False:=fun u v=>e37 (u.trans v.symm)
  have k126:T 11 0→T 31 0→False:=fun u v=>e38 (u.trans v.symm)
  have k127:T 12 1→T 19 1→False:=fun u v=>e40 (u.trans v.symm)
  have k128:T 12 2→T 19 2→False:=fun u v=>e40 (u.trans v.symm)
  have k129:T 12 0→T 27 0→False:=fun u v=>e41 (u.trans v.symm)
  have k130:T 12 1→T 27 1→False:=fun u v=>e41 (u.trans v.symm)
  have k131:T 12 2→T 27 2→False:=fun u v=>e41 (u.trans v.symm)
  have k132:T 12 1→T 31 1→False:=fun u v=>e42 (u.trans v.symm)
  have k133:T 12 0→T 35 0→False:=fun u v=>e43 (u.trans v.symm)
  have k134:T 12 2→T 35 2→False:=fun u v=>e43 (u.trans v.symm)
  have k135:T 13 0→T 15 0→False:=fun u v=>e44 (u.trans v.symm)
  have k136:T 13 2→T 15 2→False:=fun u v=>e44 (u.trans v.symm)
  have k137:T 13 1→T 16 1→False:=fun u v=>e45 (u.trans v.symm)
  have k138:T 13 0→T 18 0→False:=fun u v=>e46 (u.trans v.symm)
  have k139:T 13 2→T 18 2→False:=fun u v=>e46 (u.trans v.symm)
  have k140:T 14 0→T 18 0→False:=fun u v=>e47 (u.trans v.symm)
  have k141:T 14 2→T 18 2→False:=fun u v=>e47 (u.trans v.symm)
  have k142:T 14 0→T 22 0→False:=fun u v=>e48 (u.trans v.symm)
  have k143:T 14 2→T 22 2→False:=fun u v=>e48 (u.trans v.symm)
  have k144:T 14 1→T 38 1→False:=fun u v=>e49 (u.trans v.symm)
  have k145:T 15 0→T 23 0→False:=fun u v=>e50 (u.trans v.symm)
  have k146:T 15 2→T 23 2→False:=fun u v=>e50 (u.trans v.symm)
  have k147:T 16 0→T 24 0→False:=fun u v=>e51 (u.trans v.symm)
  have k148:T 16 2→T 24 2→False:=fun u v=>e51 (u.trans v.symm)
  have k149:T 16 0→T 39 0→False:=fun u v=>e52 (u.trans v.symm)
  have k150:T 16 2→T 39 2→False:=fun u v=>e52 (u.trans v.symm)
  have k151:T 17 0→T 29 0→False:=fun u v=>e53 (u.trans v.symm)
  have k152:T 17 1→T 29 1→False:=fun u v=>e53 (u.trans v.symm)
  have k153:T 17 2→T 29 2→False:=fun u v=>e53 (u.trans v.symm)
  have k154:T 18 0→T 20 0→False:=fun u v=>e54 (u.trans v.symm)
  have k155:T 18 1→T 20 1→False:=fun u v=>e54 (u.trans v.symm)
  have k156:T 18 2→T 20 2→False:=fun u v=>e54 (u.trans v.symm)
  have k157:T 18 0→T 34 0→False:=fun u v=>e55 (u.trans v.symm)
  have k158:T 18 1→T 34 1→False:=fun u v=>e55 (u.trans v.symm)
  have k159:T 18 2→T 34 2→False:=fun u v=>e55 (u.trans v.symm)
  have k160:T 19 1→T 39 1→False:=fun u v=>e56 (u.trans v.symm)
  have k161:T 19 2→T 39 2→False:=fun u v=>e56 (u.trans v.symm)
  have k162:T 20 0→T 22 0→False:=fun u v=>e57 (u.trans v.symm)
  have k163:T 20 1→T 22 1→False:=fun u v=>e57 (u.trans v.symm)
  have k164:T 20 2→T 22 2→False:=fun u v=>e57 (u.trans v.symm)
  have k165:T 20 0→T 32 0→False:=fun u v=>e58 (u.trans v.symm)
  have k166:T 20 2→T 32 2→False:=fun u v=>e58 (u.trans v.symm)
  have k167:T 21 1→T 24 1→False:=fun u v=>e59 (u.trans v.symm)
  have k168:T 21 2→T 24 2→False:=fun u v=>e59 (u.trans v.symm)
  have k169:T 21 1→T 39 1→False:=fun u v=>e60 (u.trans v.symm)
  have k170:T 21 2→T 39 2→False:=fun u v=>e60 (u.trans v.symm)
  have k171:T 23 1→T 38 1→False:=fun u v=>e61 (u.trans v.symm)
  have k172:T 24 1→T 26 1→False:=fun u v=>e62 (u.trans v.symm)
  have k173:T 24 2→T 26 2→False:=fun u v=>e62 (u.trans v.symm)
  have k174:T 24 0→T 30 0→False:=fun u v=>e63 (u.trans v.symm)
  have k175:T 24 2→T 30 2→False:=fun u v=>e63 (u.trans v.symm)
  have k176:T 25 0→T 37 0→False:=fun u v=>e64 (u.trans v.symm)
  have k177:T 25 1→T 37 1→False:=fun u v=>e64 (u.trans v.symm)
  have k178:T 25 2→T 37 2→False:=fun u v=>e64 (u.trans v.symm)
  have k179:T 26 1→T 27 1→False:=fun u v=>e65 (u.trans v.symm)
  have k180:T 26 2→T 27 2→False:=fun u v=>e65 (u.trans v.symm)
  have k181:T 27 0→T 30 0→False:=fun u v=>e66 (u.trans v.symm)
  have k182:T 27 2→T 30 2→False:=fun u v=>e66 (u.trans v.symm)
  have k183:T 28 0→T 33 0→False:=fun u v=>e67 (u.trans v.symm)
  have k184:T 28 1→T 33 1→False:=fun u v=>e67 (u.trans v.symm)
  have k185:T 28 2→T 33 2→False:=fun u v=>e67 (u.trans v.symm)
  have k186:T 29 0→T 36 0→False:=fun u v=>e68 (u.trans v.symm)
  have k187:T 29 1→T 36 1→False:=fun u v=>e68 (u.trans v.symm)
  have k188:T 29 2→T 36 2→False:=fun u v=>e68 (u.trans v.symm)
  have k189:T 29 0→T 37 0→False:=fun u v=>e69 (u.trans v.symm)
  have k190:T 29 1→T 37 1→False:=fun u v=>e69 (u.trans v.symm)
  have k191:T 29 2→T 37 2→False:=fun u v=>e69 (u.trans v.symm)
  have k192:T 30 2→T 31 2→False:=fun u v=>e70 (u.trans v.symm)
  have k193:T 30 1→T 38 1→False:=fun u v=>e71 (u.trans v.symm)
  have k194:T 32 0→T 34 0→False:=fun u v=>e72 (u.trans v.symm)
  have k195:T 32 1→T 34 1→False:=fun u v=>e72 (u.trans v.symm)
  have k196:T 32 2→T 34 2→False:=fun u v=>e72 (u.trans v.symm)
  have k197:T 33 0→T 36 0→False:=fun u v=>e73 (u.trans v.symm)
  have k198:T 33 1→T 36 1→False:=fun u v=>e73 (u.trans v.symm)
  have k199:T 33 2→T 36 2→False:=fun u v=>e73 (u.trans v.symm)
  have k200:T 33 0→T 37 0→False:=fun u v=>e74 (u.trans v.symm)
  have k201:T 33 1→T 37 1→False:=fun u v=>e74 (u.trans v.symm)
  have k202:T 33 2→T 37 2→False:=fun u v=>e74 (u.trans v.symm)
  have k203:T 35 0→T 39 0→False:=fun u v=>e75 (u.trans v.symm)
  have k204:T 35 1→T 39 1→False:=fun u v=>e75 (u.trans v.symm)
  have k205:T 35 2→T 39 2→False:=fun u v=>e75 (u.trans v.symm)
  have k206:F 11 0→False:=fun h=>h hu0
  have k207:F 38 1→False:=fun h=>h hv0
  have k208:T 4 0→False:=fun a0=>let u0:=fun f=>k74 a0 f;k206 u0
  have k209:T 5 0→False:=fun a0=>let u0:=fun f=>k77 a0 f;k206 u0
  have k210:T 19 0→False:=fun a0=>let u0:=fun f=>k123 f a0;k206 u0
  have k211:T 21 0→False:=fun a0=>let u0:=fun f=>k124 f a0;k206 u0
  have k212:T 26 0→False:=fun a0=>let u0:=fun f=>k125 f a0;k206 u0
  have k213:T 31 0→False:=fun a0=>let u0:=fun f=>k126 f a0;k206 u0
  have k214:T 1 1→False:=fun a0=>let u0:=fun f=>k55 a0 f;k207 u0
  have k215:T 14 1→False:=fun a0=>let u0:=fun f=>k144 a0 f;k207 u0
  have k216:T 23 1→False:=fun a0=>let u0:=fun f=>k171 a0 f;k207 u0
  have k217:T 30 1→False:=fun a0=>let u0:=fun f=>k193 a0 f;k207 u0
  have k218:T 30 0→F 27 2→F 24 1→False:=fun a0 a1 a2=>let u0:=fun f=>k174 f a0;let u1:=fun f=>k181 f a0;let u2:=fun f=>k212 f;let u3:=dne (fun f=>k23 u0 a2 f);let u4:=dne (fun f=>k26 u1 f a1);let u5:=fun f=>k173 u3 f;let u6:=fun f=>k179 f u4;k25 u2 u6 u5
  have k219:T 3 0→F 17 1→T 32 1→F 9 1→F 6 2→F 25 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k62 a0 f;let u1:=fun f=>k65 a0 f;let u2:=fun f=>k98 f a2;let u3:=fun f=>k106 f a2;let u4:=fun f=>k214 f;let u5:=fun f=>k216 f;let u6:=dne (fun f=>k9 u0 a3 f);let u7:=dne (fun f=>k24 u1 f a5);let u8:=fun f=>k89 f u7;let u9:=fun f=>k110 u6 f;let u10:=dne (fun f=>k6 f u8 a4);let u11:=dne (fun f=>k16 f a1 u9);let u12:=fun f=>k51 f u11;let u13:=fun f=>k82 u10 f;let u14:=dne (fun f=>k1 u12 u4 f);let u15:=dne (fun f=>k8 u13 u3 f);let u16:=fun f=>k50 u14 f;let u17:=fun f=>k104 u15 f;let u18:=dne (fun f=>k7 f u2 u16);let u19:=dne (fun f=>k22 f u5 u17);k95 u18 u19
  have k220:T 29 1→T 32 1→T 33 1→F 6 2→F 25 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k72 f a0;let u1:=fun f=>k112 f a2;let u2:=fun f=>k121 f a2;let u3:=fun f=>k152 f a0;let u4:=fun f=>k184 f a2;let u5:=fun f=>k219 f u3 a1 u1 a3 a4;let u6:=dne (fun f=>k3 u5 u0 f);let u7:=fun f=>k64 u6 f;let u8:=fun f=>k70 u6 f;let u9:=dne (fun f=>k9 f u1 u7);let u10:=dne (fun f=>k27 f u4 u8);let u11:=fun f=>k91 f u10;let u12:=fun f=>k108 u9 f;let u13:=dne (fun f=>k6 u11 f a3);let u14:=dne (fun f=>k16 u12 u3 f);let u15:=fun f=>k89 u13 f;let u16:=fun f=>k116 f u14;let u17:=dne (fun f=>k10 f u2 u16);let u18:=dne (fun f=>k24 f u15 a4);k117 u17 u18
  have k221:T 6 1→F 7 1→T 34 2→F 13 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k41 f a0;let u1:=fun f=>k48 f a2;let u2:=fun f=>k86 a0 f;let u3:=fun f=>k159 f a2;let u4:=fun f=>k216 f;let u5:=dne (fun f=>k0 f u0 u1);let u6:=fun f=>k38 u5 f;let u7:=fun f=>k43 u5 f;let u8:=dne (fun f=>k7 u7 a1 f);let u9:=fun f=>k96 u8 f;let u10:=dne (fun f=>k22 f u4 u9);let u11:=fun f=>k145 f u10;let u12:=dne (fun f=>k14 u11 u2 f);let u13:=fun f=>k58 f u12;let u14:=fun f=>k136 f u12;let u15:=dne (fun f=>k2 u6 f u13);let u16:=dne (fun f=>k12 f a3 u14);let u17:=fun f=>k60 u15 f;let u18:=fun f=>k138 u16 f;k17 u18 u17 u3
  have k222:T 32 1→T 33 1→T 34 2→F 13 1→F 6 2→T 37 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k98 f a0;let u1:=fun f=>k178 f a5;let u2:=fun f=>k184 f a1;let u3:=fun f=>k191 f a5;let u4:=fun f=>k220 f a0 a1 a4 u1;let u5:=fun f=>k221 f u0 a2 a3;let u6:=dne (fun f=>k6 f u5 a4);let u7:=dne (fun f=>k28 f u4 u3);let u8:=fun f=>k71 f u7;let u9:=fun f=>k88 u6 f;let u10:=fun f=>k91 u6 f;let u11:=dne (fun f=>k24 u9 f u1);let u12:=dne (fun f=>k27 u10 u2 f);let u13:=fun f=>k66 f u11;let u14:=fun f=>k70 f u12;k3 u8 u13 u14
  have k223:T 6 0→F 7 0→F 28 1→F 9 1→F 0 2→T 37 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k40 f a0;let u1:=fun f=>k88 a0 f;let u2:=fun f=>k91 a0 f;let u3:=fun f=>k178 f a5;let u4:=fun f=>k191 f a5;let u5:=fun f=>k214 f;let u6:=dne (fun f=>k0 u0 f a4);let u7:=dne (fun f=>k24 u1 f u3);let u8:=dne (fun f=>k27 u2 a2 f);let u9:=fun f=>k44 u6 f;let u10:=fun f=>k66 f u7;let u11:=fun f=>k70 f u8;let u12:=dne (fun f=>k3 f u10 u11);let u13:=dne (fun f=>k7 a1 u9 f);let u14:=fun f=>k50 f u13;let u15:=fun f=>k62 u12 f;let u16:=fun f=>k71 u12 f;let u17:=dne (fun f=>k1 f u5 u14);let u18:=dne (fun f=>k9 u15 a3 f);let u19:=dne (fun f=>k28 u16 f u4);let u20:=fun f=>k51 u17 f;let u21:=fun f=>k110 u18 f;let u22:=fun f=>k152 f u19;k16 u20 u22 u21
  have k224:T 33 1→T 34 2→F 13 1→F 6 2→T 37 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k48 f a1;let u1:=fun f=>k112 f a0;let u2:=fun f=>k159 f a1;let u3:=fun f=>k184 f a0;let u4:=fun f=>k196 f a1;let u5:=fun f=>k216 f;let u6:=fun f=>k222 f a0 a1 a2 a3 a4;let u7:=dne (fun f=>k31 f u6 u4);let u8:=fun f=>k97 f u7;let u9:=fun f=>k105 f u7;let u10:=fun f=>k223 f u8 u3 u1 u0 a4;let u11:=dne (fun f=>k6 u10 f a3);let u12:=fun f=>k41 f u11;let u13:=fun f=>k83 u11 f;let u14:=fun f=>k86 u11 f;let u15:=dne (fun f=>k0 f u12 u0);let u16:=dne (fun f=>k8 u9 u13 f);let u17:=fun f=>k38 u15 f;let u18:=fun f=>k104 u16 f;let u19:=dne (fun f=>k22 f u5 u18);let u20:=fun f=>k145 f u19;let u21:=dne (fun f=>k14 u20 u14 f);let u22:=fun f=>k58 f u21;let u23:=fun f=>k136 f u21;let u24:=dne (fun f=>k2 u17 f u22);let u25:=dne (fun f=>k12 f a2 u23);let u26:=fun f=>k60 u24 f;let u27:=fun f=>k138 u25 f;k17 u27 u26 u2
  have k225:T 6 1→T 34 2→F 13 1→False:=fun a0 a1 a2=>let u0:=fun f=>k41 f a0;let u1:=fun f=>k48 f a1;let u2:=fun f=>k83 a0 f;let u3:=fun f=>k86 a0 f;let u4:=fun f=>k159 f a1;let u5:=fun f=>k196 f a1;let u6:=fun f=>k216 f;let u7:=dne (fun f=>k221 a0 f a1 a2);let u8:=dne (fun f=>k0 f u0 u1);let u9:=fun f=>k38 u8 f;let u10:=fun f=>k98 u7 f;let u11:=dne (fun f=>k31 f u10 u5);let u12:=fun f=>k105 f u11;let u13:=dne (fun f=>k8 u12 u2 f);let u14:=fun f=>k104 u13 f;let u15:=dne (fun f=>k22 f u6 u14);let u16:=fun f=>k145 f u15;let u17:=dne (fun f=>k14 u16 u3 f);let u18:=fun f=>k58 f u17;let u19:=fun f=>k136 f u17;let u20:=dne (fun f=>k2 u9 f u18);let u21:=dne (fun f=>k12 f a2 u19);let u22:=fun f=>k60 u20 f;let u23:=fun f=>k138 u21 f;k17 u23 u22 u4
  have k226:T 17 1→F 3 1→F 9 0→F 29 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k109 f a0;let u1:=fun f=>k152 a0 f;let u2:=dne (fun f=>k9 a2 u0 f);let u3:=dne (fun f=>k28 f u1 a3);let u4:=fun f=>k64 f u2;let u5:=fun f=>k71 f u3;k3 u5 a1 u4
  have k227:T 34 2→F 13 1→F 6 2→T 37 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k48 f a0;let u1:=fun f=>k178 f a3;let u2:=fun f=>k191 f a3;let u3:=fun f=>k196 f a0;let u4:=fun f=>k202 f a3;let u5:=fun f=>k214 f;let u6:=fun f=>k216 f;let u7:=fun f=>k224 f a0 a1 a2 a3;let u8:=fun f=>k225 f a0 a1;let u9:=dne (fun f=>k6 f u8 a2);let u10:=dne (fun f=>k32 f u7 u4);let u11:=fun f=>k40 f u9;let u12:=fun f=>k82 u9 f;let u13:=fun f=>k88 u9 f;let u14:=fun f=>k111 f u10;let u15:=fun f=>k120 f u10;let u16:=dne (fun f=>k0 u11 f u0);let u17:=dne (fun f=>k24 u13 f u1);let u18:=fun f=>k44 u16 f;let u19:=fun f=>k66 f u17;let u20:=fun f=>k118 f u17;let u21:=fun f=>k226 f u19 u14 u2;let u22:=dne (fun f=>k10 u15 u20 f);let u23:=fun f=>k116 u22 f;let u24:=dne (fun f=>k16 f u21 u23);let u25:=fun f=>k51 f u24;let u26:=dne (fun f=>k1 u25 u5 f);let u27:=fun f=>k50 u26 f;let u28:=dne (fun f=>k7 f u18 u27);let u29:=fun f=>k95 u28 f;let u30:=fun f=>k97 u28 f;let u31:=dne (fun f=>k22 u29 u6 f);let u32:=dne (fun f=>k31 u30 f u3);let u33:=fun f=>k104 f u31;let u34:=fun f=>k106 f u32;k8 u12 u34 u33
  have k228:T 0 1→T 1 2→F 8 0→F 34 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k44 a0 f;let u1:=fun f=>k47 a0 f;let u2:=fun f=>k50 a1 f;let u3:=fun f=>k54 a1 f;let u4:=fun f=>k215 f;let u5:=fun f=>k216 f;let u6:=dne (fun f=>k7 f u0 u2);let u7:=dne (fun f=>k33 f u1 a3);let u8:=fun f=>k95 u6 f;let u9:=fun f=>k97 u6 f;let u10:=fun f=>k157 f u7;let u11:=dne (fun f=>k22 u8 u5 f);let u12:=fun f=>k104 f u11;let u13:=dne (fun f=>k8 a2 f u12);let u14:=fun f=>k101 u13 f;let u15:=fun f=>k106 u13 f;let u16:=dne (fun f=>k21 f u14 u3);let u17:=dne (fun f=>k31 u9 u15 f);let u18:=fun f=>k142 f u16;let u19:=fun f=>k162 f u16;let u20:=fun f=>k166 f u17;let u21:=dne (fun f=>k13 u18 u4 f);let u22:=dne (fun f=>k19 u19 f u20);let u23:=fun f=>k141 u21 f;let u24:=fun f=>k155 f u22;k17 u10 u24 u23
  have k229:T 18 0→F 2 2→F 15 0→F 13 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k59 f a0;let u1:=fun f=>k138 f a0;let u2:=dne (fun f=>k2 u0 f a1);let u3:=dne (fun f=>k12 u1 a3 f);let u4:=fun f=>k57 u2 f;let u5:=fun f=>k136 u3 f;k14 a2 u4 u5
  have k230:T 32 2→F 20 1→F 22 2→F 8 0→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k107 f a0;let u1:=fun f=>k166 f a0;let u2:=dne (fun f=>k8 a3 f u0);let u3:=dne (fun f=>k19 f a1 u1);let u4:=fun f=>k101 u2 f;let u5:=fun f=>k162 u3 f;k21 u5 u4 a2
  have k231:T 32 1→F 7 2→F 8 0→False:=fun a0 a1 a2=>let u0:=fun f=>k98 f a0;let u1:=fun f=>k106 f a0;let u2:=fun f=>k216 f;let u3:=dne (fun f=>k7 f u0 a1);let u4:=dne (fun f=>k8 a2 u1 f);let u5:=fun f=>k95 u3 f;let u6:=fun f=>k104 u4 f;k22 u5 u2 u6
  have k232:T 20 1→F 18 0→F 22 2→False:=fun a0 a1 a2=>let u0:=fun f=>k155 f a0;let u1:=fun f=>k163 a0 f;let u2:=fun f=>k215 f;let u3:=dne (fun f=>k17 a1 u0 f);let u4:=dne (fun f=>k21 f u1 a2);let u5:=fun f=>k141 f u3;let u6:=fun f=>k142 f u4;k13 u6 u2 u5
  have k233:T 1 2→T 6 0→F 34 2→F 13 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k40 f a1;let u1:=fun f=>k50 a0 f;let u2:=fun f=>k54 a0 f;let u3:=fun f=>k82 a1 f;let u4:=fun f=>k85 a1 f;let u5:=fun f=>k228 f a0 u3 a2;let u6:=fun f=>k231 f u1 u3;let u7:=dne (fun f=>k0 u0 u5 f);let u8:=fun f=>k39 u7 f;let u9:=fun f=>k229 f u8 u4 a3;let u10:=fun f=>k232 f u9 u2;let u11:=fun f=>k230 f u10 u2 u3;let u12:=dne (fun f=>k31 f u6 u11);let u13:=fun f=>k165 f u12;let u14:=fun f=>k194 u12 f;let u15:=dne (fun f=>k19 u13 u10 f);let u16:=dne (fun f=>k33 u14 f a2);let u17:=fun f=>k156 f u15;let u18:=fun f=>k158 f u16;k17 u9 u18 u17
  have k234:T 9 0→F 28 0→F 3 1→F 33 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k62 f a0;let u1:=fun f=>k111 a0 f;let u2:=dne (fun f=>k3 u0 a2 f);let u3:=dne (fun f=>k32 u1 f a3);let u4:=fun f=>k70 u2 f;let u5:=fun f=>k184 f u3;k27 a1 u5 u4
  have k235:T 25 1→F 13 1→F 6 2→T 37 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k66 f a0;let u1:=fun f=>k89 f a0;let u2:=fun f=>k118 f a0;let u3:=fun f=>k191 f a3;let u4:=fun f=>k202 f a3;let u5:=fun f=>k214 f;let u6:=fun f=>k227 f a1 a2 a3;let u7:=dne (fun f=>k6 f u1 a2);let u8:=fun f=>k91 u7 f;let u9:=fun f=>k233 f u7 u6 a1;let u10:=fun f=>k234 f u8 u0 u4;let u11:=dne (fun f=>k1 f u5 u9);let u12:=fun f=>k51 u11 f;let u13:=fun f=>k226 f u0 u10 u3;let u14:=dne (fun f=>k16 u12 u13 f);let u15:=fun f=>k110 f u14;let u16:=fun f=>k116 f u14;let u17:=dne (fun f=>k9 u10 f u15);let u18:=dne (fun f=>k10 f u2 u16);let u19:=fun f=>k112 u17 f;let u20:=fun f=>k120 u18 f;k32 u20 u19 u4
  have k236:T 32 1→F 8 0→F 0 1→F 34 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k195 a0 f;let u1:=dne (fun f=>k231 a0 f a1);let u2:=dne (fun f=>k33 f u0 a3);let u3:=fun f=>k45 f u1;let u4:=fun f=>k46 f u2;k0 u4 a2 u3
  have k237:F 8 0→F 22 0→F 15 1→F 8 1→F 0 1→F 34 2→F 13 1→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=dne (fun f=>k8 a0 a3 f);let u1:=fun f=>k102 u0 f;let u2:=fun f=>k104 u0 f;let u3:=fun f=>k107 u0 f;let u4:=fun f=>k216 f;let u5:=fun f=>k236 f a0 a4 a5;let u6:=dne (fun f=>k21 a1 f u1);let u7:=dne (fun f=>k22 f u4 u2);let u8:=dne (fun f=>k31 f u5 u3);let u9:=fun f=>k145 f u7;let u10:=fun f=>k163 f u6;let u11:=fun f=>k165 f u8;let u12:=fun f=>k194 u8 f;let u13:=dne (fun f=>k14 u9 a2 f);let u14:=dne (fun f=>k19 u11 u10 f);let u15:=dne (fun f=>k33 u12 f a5);let u16:=fun f=>k58 f u13;let u17:=fun f=>k156 f u14;let u18:=fun f=>k158 f u15;let u19:=fun f=>k229 f u16 u9 a6;k17 u19 u18 u17
  have k238:T 18 0→F 20 2→F 22 0→False:=fun a0 a1 a2=>let u0:=fun f=>k140 f a0;let u1:=fun f=>k154 a0 f;let u2:=fun f=>k215 f;let u3:=dne (fun f=>k13 u0 u2 f);let u4:=dne (fun f=>k19 u1 f a1);let u5:=fun f=>k143 u3 f;let u6:=fun f=>k163 u4 f;k21 a2 u6 u5
  have k239:T 1 0→F 15 1→F 8 1→F 0 1→F 34 2→F 13 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k49 a0 f;let u1:=fun f=>k53 a0 f;let u2:=fun f=>k216 f;let u3:=dne (fun f=>k237 f u1 a1 a2 a3 a4 a5);let u4:=fun f=>k103 u3 f;let u5:=fun f=>k105 u3 f;let u6:=dne (fun f=>k22 u4 u2 f);let u7:=fun f=>k96 f u6;let u8:=fun f=>k146 f u6;let u9:=dne (fun f=>k7 u0 f u7);let u10:=dne (fun f=>k14 f a1 u8);let u11:=fun f=>k56 f u10;let u12:=fun f=>k98 u9 f;let u13:=fun f=>k135 f u10;let u14:=dne (fun f=>k12 u13 a5 f);let u15:=dne (fun f=>k31 u5 u12 f);let u16:=fun f=>k139 u14 f;let u17:=fun f=>k166 f u15;let u18:=fun f=>k238 f u17 u1;let u19:=dne (fun f=>k17 u18 f u16);let u20:=fun f=>k60 f u19;let u21:=fun f=>k158 u19 f;let u22:=dne (fun f=>k2 u11 u20 f);let u23:=dne (fun f=>k33 f u21 a4);let u24:=fun f=>k39 f u22;let u25:=fun f=>k46 f u23;k0 u25 a3 u24
  have k240:T 32 2→F 15 1→F 8 1→F 0 1→F 34 2→F 13 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k107 f a0;let u1:=fun f=>k166 f a0;let u2:=fun f=>k216 f;let u3:=dne (fun f=>k8 f a2 u0);let u4:=fun f=>k100 u3 f;let u5:=fun f=>k103 u3 f;let u6:=fun f=>k238 f u1 u4;let u7:=dne (fun f=>k22 u5 u2 f);let u8:=fun f=>k146 f u7;let u9:=dne (fun f=>k14 f a1 u8);let u10:=fun f=>k56 f u9;let u11:=fun f=>k135 f u9;let u12:=dne (fun f=>k12 u11 a5 f);let u13:=fun f=>k139 u12 f;let u14:=dne (fun f=>k17 u6 f u13);let u15:=fun f=>k60 f u14;let u16:=fun f=>k158 u14 f;let u17:=dne (fun f=>k2 u10 u15 f);let u18:=dne (fun f=>k33 f u16 a4);let u19:=fun f=>k39 f u17;let u20:=fun f=>k46 f u18;k0 u20 a3 u19
  have k241:T 18 1→F 32 2→F 7 2→F 15 1→F 0 1→F 34 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k60 f a0;let u1:=fun f=>k158 a0 f;let u2:=fun f=>k216 f;let u3:=dne (fun f=>k33 f u1 a5);let u4:=fun f=>k46 f u3;let u5:=fun f=>k194 f u3;let u6:=dne (fun f=>k0 u4 a4 f);let u7:=dne (fun f=>k31 u5 f a1);let u8:=fun f=>k39 u6 f;let u9:=fun f=>k98 f u7;let u10:=dne (fun f=>k2 f u0 u8);let u11:=dne (fun f=>k7 f u9 a2);let u12:=fun f=>k56 u10 f;let u13:=fun f=>k95 u11 f;let u14:=dne (fun f=>k14 u12 a3 f);let u15:=dne (fun f=>k22 u13 u2 f);k146 u14 u15
  have k242:T 8 0→F 18 1→F 32 2→F 15 1→F 34 2→F 13 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k103 a0 f;let u1:=fun f=>k105 a0 f;let u2:=fun f=>k216 f;let u3:=dne (fun f=>k22 u0 u2 f);let u4:=dne (fun f=>k31 u1 f a2);let u5:=fun f=>k146 f u3;let u6:=fun f=>k195 u4 f;let u7:=dne (fun f=>k14 f a3 u5);let u8:=dne (fun f=>k33 f u6 a4);let u9:=fun f=>k135 f u7;let u10:=fun f=>k157 f u8;let u11:=dne (fun f=>k12 u9 a5 f);let u12:=dne (fun f=>k17 u10 a1 f);k139 u11 u12
  have k243:F 13 1→F 6 2→T 37 2→False:=fun a0 a1 a2=>let u0:=fun f=>k178 f a2;let u1:=fun f=>k214 f;let u2:=fun f=>k215 f;let u3:=fun f=>k216 f;let u4:=fun f=>k227 f a0 a1 a2;let u5:=fun f=>k235 f a0 a1 a2;let u6:=dne (fun f=>k24 f u5 u0);let u7:=fun f=>k88 f u6;let u8:=dne (fun f=>k6 u7 f a1);let u9:=fun f=>k41 f u8;let u10:=fun f=>k83 u8 f;let u11:=fun f=>k86 u8 f;let u12:=fun f=>k239 f u11 u10 u9 u4 a0;let u13:=fun f=>k240 f u11 u10 u9 u4 a0;let u14:=dne (fun f=>k1 u12 u1 f);let u15:=fun f=>k50 u14 f;let u16:=fun f=>k241 f u13 u15 u11 u9 u4;let u17:=fun f=>k242 f u16 u13 u11 u4 a0;let u18:=dne (fun f=>k8 u17 u10 f);let u19:=fun f=>k104 u18 f;let u20:=dne (fun f=>k237 u17 f u11 u10 u9 u4 a0);let u21:=dne (fun f=>k22 f u3 u19);let u22:=fun f=>k142 f u20;let u23:=fun f=>k145 f u21;let u24:=dne (fun f=>k13 u22 u2 f);let u25:=dne (fun f=>k14 u23 u11 f);let u26:=fun f=>k58 f u25;let u27:=fun f=>k141 u24 f;let u28:=fun f=>k229 f u26 u23 a0;k17 u28 u16 u27
  have k244:T 17 1→F 3 1→F 36 2→F 33 2→F 29 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k152 a0 f;let u1:=dne (fun f=>k226 a0 a1 f a4);let u2:=dne (fun f=>k28 f u0 a4);let u3:=fun f=>k111 u1 f;let u4:=fun f=>k186 u2 f;let u5:=dne (fun f=>k32 u3 f a3);let u6:=dne (fun f=>k35 u4 f a2);k198 u5 u6
  have k245:F 3 1→F 3 0→F 17 2→F 36 2→F 33 2→F 29 2→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=dne (fun f=>k3 a1 a0 f);let u1:=fun f=>k64 u0 f;let u2:=fun f=>k244 f a0 a3 a4 a5;let u3:=dne (fun f=>k16 f u2 a2);let u4:=fun f=>k108 f u3;let u5:=fun f=>k151 u3 f;let u6:=dne (fun f=>k9 u4 f u1);let u7:=dne (fun f=>k28 u5 f a5);let u8:=fun f=>k112 u6 f;let u9:=fun f=>k187 u7 f;let u10:=dne (fun f=>k32 f u8 a4);let u11:=dne (fun f=>k35 f u9 a3);k197 u10 u11
  have k246:T 3 1→F 36 2→F 28 2→F 33 2→F 29 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k69 a0 f;let u1:=fun f=>k72 a0 f;let u2:=dne (fun f=>k27 f u0 a2);let u3:=dne (fun f=>k28 f u1 a4);let u4:=fun f=>k183 u2 f;let u5:=fun f=>k186 u3 f;let u6:=dne (fun f=>k32 u4 f a3);let u7:=dne (fun f=>k35 u5 f a1);k198 u6 u7
  have k247:T 3 0→F 36 2→F 28 2→F 33 2→F 29 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k68 a0 f;let u1:=fun f=>k71 a0 f;let u2:=dne (fun f=>k27 u0 f a2);let u3:=dne (fun f=>k28 u1 f a4);let u4:=fun f=>k184 u2 f;let u5:=fun f=>k187 u3 f;let u6:=dne (fun f=>k32 f u4 a3);let u7:=dne (fun f=>k35 f u5 a1);k197 u6 u7
  have k248:T 8 1→F 34 2→F 18 1→F 32 2→T 37 2→F 13 1→False:=fun a0 a1 a2 a3 a4 a5=>let u0:=fun f=>k101 a0 f;let u1:=fun f=>k106 a0 f;let u2:=fun f=>k191 f a4;let u3:=fun f=>k202 f a4;let u4:=fun f=>k214 f;let u5:=dne (fun f=>k243 a5 f a4);let u6:=dne (fun f=>k31 f u1 a3);let u7:=fun f=>k42 f u5;let u8:=fun f=>k87 u5 f;let u9:=fun f=>k92 u5 f;let u10:=fun f=>k94 u5 f;let u11:=fun f=>k194 u6 f;let u12:=fun f=>k246 f u10 u9 u3 u2;let u13:=fun f=>k247 f u10 u9 u3 u2;let u14:=dne (fun f=>k33 u11 f a1);let u15:=fun f=>k47 f u14;let u16:=dne (fun f=>k245 u12 u13 f u10 u3 u2);let u17:=dne (fun f=>k0 f u15 u7);let u18:=fun f=>k38 u17 f;let u19:=fun f=>k52 f u16;let u20:=dne (fun f=>k1 f u4 u19);let u21:=fun f=>k53 u20 f;let u22:=dne (fun f=>k21 u21 u0 f);let u23:=fun f=>k164 f u22;let u24:=fun f=>k238 f u23 u21;let u25:=dne (fun f=>k17 u24 a2 f);let u26:=fun f=>k61 f u25;let u27:=fun f=>k139 f u25;let u28:=dne (fun f=>k2 u18 f u26);let u29:=dne (fun f=>k12 f a5 u27);let u30:=fun f=>k57 u28 f;let u31:=fun f=>k135 u29 f;k14 u31 u30 u8
  have k249:T 8 0→F 32 2→F 7 0→False:=fun a0 a1 a2=>let u0:=fun f=>k103 a0 f;let u1:=fun f=>k105 a0 f;let u2:=fun f=>k216 f;let u3:=dne (fun f=>k22 u0 u2 f);let u4:=dne (fun f=>k31 u1 f a1);let u5:=fun f=>k96 f u3;let u6:=fun f=>k98 f u4;k7 a2 u6 u5
  have k250:F 32 2→T 37 2→F 13 1→False:=fun a0 a1 a2=>let u0:=fun f=>k191 f a1;let u1:=fun f=>k202 f a1;let u2:=fun f=>k214 f;let u3:=dne (fun f=>k243 a2 f a1);let u4:=fun f=>k84 u3 f;let u5:=fun f=>k92 u3 f;let u6:=fun f=>k94 u3 f;let u7:=fun f=>k246 f u6 u5 u1 u0;let u8:=fun f=>k247 f u6 u5 u1 u0;let u9:=dne (fun f=>k245 u7 u8 f u6 u1 u0);let u10:=fun f=>k52 f u9;let u11:=dne (fun f=>k1 f u2 u10);let u12:=fun f=>k49 u11 f;let u13:=fun f=>k53 u11 f;let u14:=fun f=>k249 f a0 u12;let u15:=dne (fun f=>k8 u14 f u4);let u16:=fun f=>k101 u15 f;let u17:=fun f=>k106 u15 f;let u18:=dne (fun f=>k21 u13 u16 f);let u19:=dne (fun f=>k31 f u17 a0);let u20:=fun f=>k164 f u18;let u21:=fun f=>k165 f u19;let u22:=fun f=>k238 f u20 u13;let u23:=dne (fun f=>k19 u21 f u20);let u24:=fun f=>k155 f u23;let u25:=dne (fun f=>k248 u15 f u24 a0 a1 a2);let u26:=dne (fun f=>k17 u22 u24 f);k159 u26 u25
  have k251:T 37 2→F 13 1→False:=fun a0 a1=>let u0:=fun f=>k191 f a0;let u1:=fun f=>k202 f a0;let u2:=fun f=>k214 f;let u3:=dne (fun f=>k243 a1 f a0);let u4:=dne (fun f=>k250 f a0 a1);let u5:=fun f=>k42 f u3;let u6:=fun f=>k87 u3 f;let u7:=fun f=>k92 u3 f;let u8:=fun f=>k94 u3 f;let u9:=fun f=>k99 f u4;let u10:=fun f=>k166 f u4;let u11:=fun f=>k196 u4 f;let u12:=fun f=>k246 f u8 u7 u1 u0;let u13:=fun f=>k247 f u8 u7 u1 u0;let u14:=dne (fun f=>k245 u12 u13 f u8 u1 u0);let u15:=fun f=>k52 f u14;let u16:=dne (fun f=>k1 f u2 u15);let u17:=fun f=>k49 u16 f;let u18:=fun f=>k53 u16 f;let u19:=fun f=>k238 f u10 u18;let u20:=dne (fun f=>k7 u17 f u9);let u21:=fun f=>k44 f u20;let u22:=dne (fun f=>k0 f u21 u5);let u23:=fun f=>k38 u22 f;let u24:=fun f=>k46 u22 f;let u25:=dne (fun f=>k33 u24 f u11);let u26:=fun f=>k158 f u25;let u27:=dne (fun f=>k17 u19 u26 f);let u28:=fun f=>k61 f u27;let u29:=fun f=>k139 f u27;let u30:=dne (fun f=>k2 u23 f u28);let u31:=dne (fun f=>k12 f a1 u29);let u32:=fun f=>k57 u30 f;let u33:=fun f=>k135 u31 f;k14 u33 u32 u6
  have k252:T 29 0→F 3 1→F 25 0→F 37 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k71 f a0;let u1:=fun f=>k189 a0 f;let u2:=dne (fun f=>k3 u0 a1 f);let u3:=dne (fun f=>k36 u1 f a3);let u4:=fun f=>k67 u2 f;let u5:=fun f=>k177 f u3;k24 a2 u5 u4
  have k253:F 3 1→T 36 1→F 25 0→F 17 0→F 37 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k187 f a1;let u1:=fun f=>k198 f a1;let u2:=fun f=>k252 f a0 a2 a4;let u3:=dne (fun f=>k28 u2 u0 f);let u4:=fun f=>k73 f u3;let u5:=fun f=>k153 f u3;let u6:=dne (fun f=>k3 f a0 u4);let u7:=dne (fun f=>k16 a3 f u5);let u8:=fun f=>k62 u6 f;let u9:=fun f=>k109 f u7;let u10:=fun f=>k115 f u7;let u11:=dne (fun f=>k9 u8 u9 f);let u12:=fun f=>k113 u11 f;let u13:=dne (fun f=>k32 f u1 u12);let u14:=fun f=>k120 f u13;let u15:=fun f=>k200 u13 f;let u16:=dne (fun f=>k10 u14 u10 f);let u17:=dne (fun f=>k36 u15 f a4);let u18:=fun f=>k119 u16 f;let u19:=fun f=>k177 f u17;k24 a2 u19 u18
  have k254:T 36 1→T 6 0→F 17 0→F 37 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k88 a1 f;let u1:=fun f=>k91 a1 f;let u2:=fun f=>k198 f a0;let u3:=dne (fun f=>k253 f a0 u0 a2 a3);let u4:=fun f=>k63 u3 f;let u5:=fun f=>k66 u3 f;let u6:=fun f=>k69 u3 f;let u7:=dne (fun f=>k24 u0 u5 f);let u8:=dne (fun f=>k27 u1 u6 f);let u9:=fun f=>k119 f u7;let u10:=fun f=>k185 u8 f;let u11:=dne (fun f=>k32 f u2 u10);let u12:=fun f=>k111 f u11;let u13:=fun f=>k120 f u11;let u14:=dne (fun f=>k9 u12 u4 f);let u15:=dne (fun f=>k10 u13 f u9);let u16:=fun f=>k110 u14 f;let u17:=fun f=>k115 u15 f;k16 a2 u17 u16
  have k255:T 3 1→T 6 0→F 17 0→F 37 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k63 a0 f;let u1:=fun f=>k66 a0 f;let u2:=fun f=>k69 a0 f;let u3:=fun f=>k72 a0 f;let u4:=fun f=>k88 a1 f;let u5:=fun f=>k91 a1 f;let u6:=fun f=>k93 a1 f;let u7:=fun f=>k254 f a1 a2 a3;let u8:=dne (fun f=>k24 u4 u1 f);let u9:=dne (fun f=>k27 u5 u2 f);let u10:=dne (fun f=>k35 u6 u7 f);let u11:=fun f=>k119 f u8;let u12:=fun f=>k185 u9 f;let u13:=fun f=>k188 f u10;let u14:=dne (fun f=>k28 f u3 u13);let u15:=fun f=>k189 u14 f;let u16:=dne (fun f=>k36 u15 f a3);let u17:=fun f=>k201 f u16;let u18:=dne (fun f=>k32 f u17 u12);let u19:=fun f=>k111 f u18;let u20:=fun f=>k120 f u18;let u21:=dne (fun f=>k9 u19 u0 f);let u22:=dne (fun f=>k10 u20 f u11);let u23:=fun f=>k110 u21 f;let u24:=fun f=>k115 u22 f;k16 a2 u24 u23
  have k256:T 6 0→F 17 0→F 37 2→False:=fun a0 a1 a2=>let u0:=fun f=>k88 a0 f;let u1:=fun f=>k91 a0 f;let u2:=fun f=>k93 a0 f;let u3:=fun f=>k254 f a0 a1 a2;let u4:=fun f=>k255 f a0 a1 a2;let u5:=dne (fun f=>k35 u2 u3 f);let u6:=fun f=>k188 f u5;let u7:=fun f=>k199 f u5;let u8:=fun f=>k234 f u1 u4 u7;let u9:=fun f=>k252 f u4 u0 a2;let u10:=dne (fun f=>k28 u9 f u6);let u11:=fun f=>k152 f u10;let u12:=fun f=>k190 u10 f;let u13:=dne (fun f=>k16 a1 u11 f);let u14:=dne (fun f=>k36 f u12 a2);let u15:=fun f=>k110 f u13;let u16:=fun f=>k200 f u14;let u17:=dne (fun f=>k9 u8 f u15);let u18:=dne (fun f=>k32 u16 f u7);k112 u17 u18
  have k257:T 6 2→F 15 0→F 2 2→F 0 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k42 f a0;let u1:=fun f=>k87 a0 f;let u2:=dne (fun f=>k0 f a3 u0);let u3:=dne (fun f=>k14 a1 f u1);let u4:=fun f=>k38 u2 f;let u5:=fun f=>k57 f u3;k2 u4 u5 a2
  have k258:T 6 1→F 0 1→T 32 2→F 13 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k83 a0 f;let u1:=fun f=>k86 a0 f;let u2:=fun f=>k196 a2 f;k240 a2 u1 u0 a1 u2 a3
  have k259:T 6 0→F 34 2→F 13 1→False:=fun a0 a1 a2=>let u0:=fun f=>k214 f;let u1:=fun f=>k233 f a0 a1 a2;let u2:=fun f=>k251 f a2;let u3:=dne (fun f=>k256 a0 f u2);let u4:=dne (fun f=>k1 f u0 u1);k51 u4 u3
  have k260:T 18 2→T 6 2→F 0 1→F 13 1→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k61 f a0;let u1:=fun f=>k139 f a0;let u2:=dne (fun f=>k257 a1 f u0 a2);let u3:=dne (fun f=>k12 f a3 u1);k135 u3 u2
  have k261:F 25 0→F 3 1→F 29 1→F 9 1→F 17 0→T 6 2→F 37 2→False:=fun a0 a1 a2 a3 a4 a5 a6=>let u0:=fun f=>k92 a5 f;let u1:=fun f=>k94 a5 f;let u2:=fun f=>k252 f a1 a0 a6;let u3:=fun f=>k253 a1 f a0 a4 a6;let u4:=dne (fun f=>k28 u2 a2 f);let u5:=dne (fun f=>k35 f u3 u1);let u6:=fun f=>k73 f u4;let u7:=fun f=>k197 f u5;let u8:=dne (fun f=>k3 f a1 u6);let u9:=fun f=>k62 u8 f;let u10:=fun f=>k68 u8 f;let u11:=dne (fun f=>k9 u9 a3 f);let u12:=dne (fun f=>k27 u10 f u0);let u13:=fun f=>k113 u11 f;let u14:=fun f=>k184 u12 f;k32 u7 u14 u13
  have k262:F 3 1→T 17 1→F 17 0→T 6 2→F 37 2→False:=fun a0 a1 a2 a3 a4=>let u0:=fun f=>k94 a3 f;let u1:=fun f=>k109 f a1;let u2:=fun f=>k115 f a1;let u3:=fun f=>k152 a1 f;let u4:=dne (fun f=>k261 f a0 u3 u1 a2 a3 a4);let u5:=fun f=>k65 f u4;let u6:=fun f=>k117 f u4;let u7:=dne (fun f=>k3 u5 a0 f);let u8:=dne (fun f=>k10 u6 u2 f);let u9:=fun f=>k73 u7 f;let u10:=fun f=>k122 u8 f;k244 a1 a0 u0 u10 u9
  have k263:F 17 0→F 17 2→T 6 2→F 37 2→False:=fun a0 a1 a2 a3=>let u0:=dne (fun f=>k16 a0 f a1);let u1:=fun f=>k90 a2 f;let u2:=fun f=>k92 a2 f;let u3:=fun f=>k115 f u0;let u4:=dne (fun f=>k262 f u0 a0 a2 a3);let u5:=fun f=>k66 u4 f;let u6:=fun f=>k69 u4 f;let u7:=dne (fun f=>k24 f u5 u1);let u8:=dne (fun f=>k27 f u6 u2);let u9:=fun f=>k117 f u7;let u10:=fun f=>k176 u7 f;let u11:=fun f=>k183 u8 f;let u12:=dne (fun f=>k10 u9 u3 f);let u13:=dne (fun f=>k36 u10 f a3);let u14:=fun f=>k122 u12 f;let u15:=fun f=>k201 f u13;k32 u11 u15 u14
  have k264:T 3 1→F 9 0→T 6 2→F 37 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k63 a0 f;let u1:=fun f=>k66 a0 f;let u2:=fun f=>k69 a0 f;let u3:=fun f=>k90 a2 f;let u4:=fun f=>k92 a2 f;let u5:=dne (fun f=>k9 a1 u0 f);let u6:=dne (fun f=>k24 f u1 u3);let u7:=dne (fun f=>k27 f u2 u4);let u8:=fun f=>k113 u5 f;let u9:=fun f=>k176 u6 f;let u10:=fun f=>k183 u7 f;let u11:=dne (fun f=>k32 u10 f u8);let u12:=dne (fun f=>k36 u9 f a3);k201 u11 u12
  have k265:T 25 0→F 3 1→F 29 0→F 37 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k65 f a0;let u1:=fun f=>k176 a0 f;let u2:=dne (fun f=>k3 u0 a1 f);let u3:=dne (fun f=>k36 u1 f a3);let u4:=fun f=>k73 u2 f;let u5:=fun f=>k190 f u3;k28 a2 u5 u4
  have k266:T 17 0→T 6 2→F 37 2→False:=fun a0 a1 a2=>let u0:=fun f=>k90 a1 f;let u1:=fun f=>k92 a1 f;let u2:=fun f=>k108 f a0;let u3:=fun f=>k114 f a0;let u4:=fun f=>k151 a0 f;let u5:=fun f=>k264 f u2 a1 a2;let u6:=fun f=>k265 f u5 u4 a2;let u7:=dne (fun f=>k24 u6 f u0);let u8:=fun f=>k118 f u7;let u9:=fun f=>k177 u7 f;let u10:=dne (fun f=>k10 u3 u8 f);let u11:=dne (fun f=>k36 f u9 a2);let u12:=fun f=>k122 u10 f;let u13:=fun f=>k200 f u11;let u14:=dne (fun f=>k32 u13 f u12);let u15:=fun f=>k112 f u14;let u16:=fun f=>k184 f u14;let u17:=dne (fun f=>k9 u2 u15 f);let u18:=dne (fun f=>k27 f u16 u1);let u19:=fun f=>k64 f u17;let u20:=fun f=>k68 f u18;k3 u20 u5 u19
  have k267:F 0 1→T 32 2→F 13 1→False:=fun a0 a1 a2=>let u0:=fun f=>k166 f a1;let u1:=fun f=>k196 a1 f;let u2:=fun f=>k214 f;let u3:=fun f=>k251 f a2;let u4:=fun f=>k258 f a0 a1 a2;let u5:=fun f=>k259 f u1 a2;let u6:=dne (fun f=>k6 u5 u4 f);let u7:=fun f=>k42 f u6;let u8:=fun f=>k260 f u6 a0 a2;let u9:=fun f=>k266 f u6 u3;let u10:=dne (fun f=>k0 f a0 u7);let u11:=fun f=>k46 u10 f;let u12:=dne (fun f=>k263 u9 f u6 u3);let u13:=dne (fun f=>k33 u11 f u1);let u14:=fun f=>k52 f u12;let u15:=fun f=>k158 f u13;let u16:=dne (fun f=>k1 f u2 u14);let u17:=dne (fun f=>k17 f u15 u8);let u18:=fun f=>k53 u16 f;k238 u17 u0 u18
  have k268:T 32 2→F 13 1→False:=fun a0 a1=>let u0:=fun f=>k99 f a0;let u1:=fun f=>k196 a0 f;let u2:=fun f=>k214 f;let u3:=fun f=>k251 f a1;let u4:=fun f=>k259 f u1 a1;let u5:=dne (fun f=>k267 f a0 a1);let u6:=fun f=>k41 u5 f;let u7:=fun f=>k44 u5 f;let u8:=dne (fun f=>k6 u4 u6 f);let u9:=dne (fun f=>k7 f u7 u0);let u10:=fun f=>k49 f u9;let u11:=fun f=>k266 f u8 u3;let u12:=dne (fun f=>k1 u10 u2 f);let u13:=fun f=>k52 u12 f;k263 u11 u13 u8 u3
  have k269:T 6 2→F 13 1→False:=fun a0 a1=>let u0:=fun f=>k84 a0 f;let u1:=fun f=>k214 f;let u2:=fun f=>k251 f a1;let u3:=fun f=>k266 f a0 u2;let u4:=fun f=>k268 f a1;let u5:=dne (fun f=>k263 u3 f a0 u2);let u6:=fun f=>k52 f u5;let u7:=dne (fun f=>k1 f u1 u6);let u8:=fun f=>k49 u7 f;let u9:=fun f=>k53 u7 f;let u10:=fun f=>k249 f u4 u8;let u11:=dne (fun f=>k8 u10 f u0);let u12:=fun f=>k101 u11 f;let u13:=fun f=>k106 u11 f;let u14:=dne (fun f=>k21 u9 u12 f);let u15:=dne (fun f=>k31 f u13 u4);let u16:=fun f=>k164 f u14;let u17:=fun f=>k165 f u15;let u18:=fun f=>k194 u15 f;let u19:=fun f=>k238 f u16 u9;let u20:=dne (fun f=>k19 u17 f u16);let u21:=fun f=>k155 f u20;let u22:=dne (fun f=>k17 u19 u21 f);let u23:=fun f=>k159 u22 f;let u24:=dne (fun f=>k260 u22 a0 f a1);let u25:=dne (fun f=>k33 u18 f u23);k47 u24 u25
  have k270:T 6 1→F 13 1→False:=fun a0 a1=>let u0:=fun f=>k41 f a0;let u1:=fun f=>k83 a0 f;let u2:=fun f=>k86 a0 f;let u3:=fun f=>k214 f;let u4:=fun f=>k215 f;let u5:=fun f=>k216 f;let u6:=fun f=>k225 a0 f a1;let u7:=fun f=>k239 f u2 u1 u0 u6 a1;let u8:=fun f=>k240 f u2 u1 u0 u6 a1;let u9:=dne (fun f=>k1 u7 u3 f);let u10:=fun f=>k50 u9 f;let u11:=fun f=>k241 f u8 u10 u2 u0 u6;let u12:=fun f=>k242 f u11 u8 u2 u6 a1;let u13:=dne (fun f=>k8 u12 u1 f);let u14:=fun f=>k104 u13 f;let u15:=dne (fun f=>k237 u12 f u2 u1 u0 u6 a1);let u16:=dne (fun f=>k22 f u5 u14);let u17:=fun f=>k142 f u15;let u18:=fun f=>k145 f u16;let u19:=dne (fun f=>k13 u17 u4 f);let u20:=dne (fun f=>k14 u18 u2 f);let u21:=fun f=>k58 f u20;let u22:=fun f=>k141 u19 f;let u23:=fun f=>k229 f u21 u18 a1;k17 u23 u11 u22
  have k271:F 13 1→False:=fun a0=>let u0:=fun f=>k214 f;let u1:=fun f=>k251 f a0;let u2:=fun f=>k268 f a0;let u3:=fun f=>k269 f a0;let u4:=fun f=>k270 f a0;let u5:=dne (fun f=>k6 f u4 u3);let u6:=fun f=>k40 f u5;let u7:=fun f=>k82 u5 f;let u8:=dne (fun f=>k256 u5 f u1);let u9:=dne (fun f=>k259 u5 f a0);let u10:=fun f=>k48 f u9;let u11:=fun f=>k51 f u8;let u12:=dne (fun f=>k0 u6 f u10);let u13:=dne (fun f=>k1 u11 u0 f);let u14:=fun f=>k44 u12 f;let u15:=fun f=>k50 u13 f;let u16:=fun f=>k231 f u15 u7;let u17:=dne (fun f=>k7 f u14 u15);let u18:=dne (fun f=>k31 f u16 u2);k97 u17 u18
  have k272:T 16 1→False:=fun a0=>let u0:=fun f=>k137 f a0;k271 u0
  have k273:T 12 2→T 16 2→False:=fun a0 a1=>let u0:=fun f=>k75 f a1;let u1:=fun f=>k128 a0 f;let u2:=fun f=>k134 a0 f;let u3:=fun f=>k150 a1 f;let u4:=fun f=>k208 f;let u5:=fun f=>k210 f;let u6:=dne (fun f=>k4 u4 f u0);let u7:=dne (fun f=>k18 u5 f u1);let u8:=fun f=>k76 u6 f;let u9:=fun f=>k160 u7 f;let u10:=dne (fun f=>k34 f u8 u2);let u11:=dne (fun f=>k37 f u9 u3);k203 u10 u11
  have k274:T 16 2→T 30 2→False:=fun a0 a1=>let u0:=fun f=>k75 f a0;let u1:=fun f=>k182 f a1;let u2:=fun f=>k192 a1 f;let u3:=fun f=>k208 f;let u4:=fun f=>k209 f;let u5:=fun f=>k213 f;let u6:=fun f=>k273 f a0;let u7:=dne (fun f=>k4 u3 f u0);let u8:=dne (fun f=>k30 u5 f u2);let u9:=fun f=>k76 u7 f;let u10:=fun f=>k132 f u8;let u11:=dne (fun f=>k11 f u10 u6);let u12:=fun f=>k129 u11 f;let u13:=fun f=>k133 u11 f;let u14:=dne (fun f=>k26 u12 f u1);let u15:=dne (fun f=>k34 u13 u9 f);let u16:=fun f=>k78 f u14;let u17:=fun f=>k81 f u15;k5 u4 u16 u17
  have k275:T 30 2→False:=fun a0=>let u0:=fun f=>k175 f a0;let u1:=fun f=>k182 f a0;let u2:=fun f=>k192 a0 f;let u3:=fun f=>k209 f;let u4:=fun f=>k210 f;let u5:=fun f=>k211 f;let u6:=fun f=>k213 f;let u7:=fun f=>k272 f;let u8:=fun f=>k274 f a0;let u9:=dne (fun f=>k15 f u7 u8);let u10:=dne (fun f=>k30 u6 f u2);let u11:=fun f=>k132 f u10;let u12:=fun f=>k147 u9 f;let u13:=fun f=>k149 u9 f;let u14:=dne (fun f=>k23 u12 f u0);let u15:=fun f=>k167 f u14;let u16:=dne (fun f=>k20 u5 u15 f);let u17:=fun f=>k170 u16 f;let u18:=dne (fun f=>k37 u13 f u17);let u19:=fun f=>k160 f u18;let u20:=fun f=>k204 f u18;let u21:=dne (fun f=>k18 u4 u19 f);let u22:=fun f=>k128 f u21;let u23:=dne (fun f=>k11 f u11 u22);let u24:=fun f=>k129 u23 f;let u25:=fun f=>k133 u23 f;let u26:=dne (fun f=>k26 u24 f u1);let u27:=dne (fun f=>k34 u25 u20 f);let u28:=fun f=>k78 f u26;let u29:=fun f=>k81 f u27;k5 u3 u28 u29
  have k276:F 30 0→False:=fun a0=>let u0:=fun f=>k217 f;let u1:=fun f=>k275 f;k29 a0 u0 u1
  have k277:T 24 0→False:=fun a0=>let u0:=fun f=>k174 a0 f;k276 u0
  have k278:T 27 0→False:=fun a0=>let u0:=fun f=>k181 a0 f;k276 u0
  have k279:T 35 2→False:=fun a0=>let u0:=fun f=>k81 f a0;let u1:=fun f=>k205 a0 f;let u2:=fun f=>k209 f;let u3:=fun f=>k211 f;let u4:=fun f=>k212 f;let u5:=fun f=>k272 f;let u6:=fun f=>k277 f;let u7:=fun f=>k278 f;let u8:=dne (fun f=>k5 u2 f u0);let u9:=fun f=>k78 u8 f;let u10:=dne (fun f=>k26 u7 u9 f);let u11:=fun f=>k180 f u10;let u12:=dne (fun f=>k25 u4 f u11);let u13:=fun f=>k172 f u12;let u14:=dne (fun f=>k23 u6 u13 f);let u15:=fun f=>k148 f u14;let u16:=fun f=>k168 f u14;let u17:=dne (fun f=>k15 f u5 u15);let u18:=dne (fun f=>k20 u3 f u16);let u19:=fun f=>k149 u17 f;let u20:=fun f=>k169 u18 f;k37 u19 u20 u1
  have k280:T 35 1→False:=fun a0=>let u0:=fun f=>k76 f a0;let u1:=fun f=>k80 f a0;let u2:=fun f=>k204 a0 f;let u3:=fun f=>k208 f;let u4:=fun f=>k209 f;let u5:=fun f=>k211 f;let u6:=fun f=>k272 f;let u7:=dne (fun f=>k276 f);let u8:=dne (fun f=>k4 u3 u0 f);let u9:=dne (fun f=>k5 u4 u1 f);let u10:=fun f=>k75 u8 f;let u11:=fun f=>k79 u9 f;let u12:=dne (fun f=>k218 u7 u11 f);let u13:=dne (fun f=>k15 f u6 u10);let u14:=fun f=>k149 u13 f;let u15:=fun f=>k167 f u12;let u16:=dne (fun f=>k20 u5 u15 f);let u17:=dne (fun f=>k37 u14 u2 f);k170 u16 u17
  have k281:F 35 0→False:=fun a0=>let u0:=fun f=>k279 f;let u1:=fun f=>k280 f;k34 a0 u1 u0
  have k282:T 12 0→False:=fun a0=>let u0:=fun f=>k133 a0 f;k281 u0
  have k283:T 39 0→False:=fun a0=>let u0:=fun f=>k203 f a0;k281 u0
  have k284:T 12 1→False:=fun a0=>let u0:=fun f=>k127 a0 f;let u1:=fun f=>k130 a0 f;let u2:=fun f=>k210 f;let u3:=fun f=>k211 f;let u4:=fun f=>k212 f;let u5:=fun f=>k277 f;let u6:=fun f=>k278 f;let u7:=fun f=>k283 f;let u8:=dne (fun f=>k18 u2 u0 f);let u9:=dne (fun f=>k26 u6 u1 f);let u10:=fun f=>k161 u8 f;let u11:=fun f=>k180 f u9;let u12:=dne (fun f=>k25 u4 f u11);let u13:=dne (fun f=>k37 u7 f u10);let u14:=fun f=>k169 f u13;let u15:=fun f=>k172 f u12;let u16:=dne (fun f=>k20 u3 u14 f);let u17:=dne (fun f=>k23 u5 u15 f);k168 u16 u17
  have k285:F 12 2→False:=fun a0=>let u0:=fun f=>k282 f;let u1:=fun f=>k284 f;k11 u0 u1 a0
  have k286:T 19 2→False:=fun a0=>let u0:=fun f=>k128 f a0;k285 u0
  have k287:T 27 2→False:=fun a0=>let u0:=fun f=>k131 f a0;k285 u0
  have k288:F 19 1→False:=fun a0=>let u0:=fun f=>k210 f;let u1:=fun f=>k286 f;k18 u0 a0 u1
  have k289:F 24 1→False:=fun a0=>let u0:=dne (fun f=>k276 f);let u1:=fun f=>k287 f;k218 u0 u1 a0
  have k290:T 39 1→False:=fun a0=>let u0:=fun f=>k160 f a0;k288 u0
  have k291:T 21 1→False:=fun a0=>let u0:=fun f=>k167 a0 f;k289 u0
  have k292:F 39 2→False:=fun a0=>let u0:=fun f=>k283 f;let u1:=fun f=>k290 f;k37 u0 u1 a0
  have k293:F 21 2→False:=fun a0=>let u0:=fun f=>k211 f;let u1:=fun f=>k291 f;k20 u0 u1 a0
  have k294:False:=let u0:=dne (fun f=>k292 f);let u1:=dne (fun f=>k293 f);k170 u1 u0
  exact k294
