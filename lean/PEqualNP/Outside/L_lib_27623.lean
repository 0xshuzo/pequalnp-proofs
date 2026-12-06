import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27623 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 14), (0, 32), (0, 38), (0, 41), (0, 48), (1, 7), (1, 14), (1, 42), (2, 14), (2, 38), (2, 48), (3, 22), (3, 24), (3, 32), (3, 40), (4, 13), (4, 19), (4, 20), (4, 38), (5, 21), (5, 26), (5, 33), (5, 35), (5, 50), (6, 9), (6, 15), (6, 42), (6, 49), (7, 22), (7, 23), (7, 24), (7, 30), (7, 36), (8, 11), (8, 12), (8, 21), (8, 43), (8, 50), (9, 28), (9, 37), (9, 41), (10, 22), (10, 25), (10, 32), (10, 48), (11, 15), (11, 20), (11, 46), (11, 51), (12, 34), (12, 42), (12, 46), (12, 49), (13, 30), (13, 44), (13, 45), (14, 23), (14, 30), (15, 32), (15, 40), (15, 41), (16, 27), (16, 29), (16, 30), (16, 45), (17, 31), (17, 34), (17, 39), (17, 46), (17, 49), (18, 26), (18, 31), (18, 33), (18, 39), (18, 49), (19, 26), (19, 37), (20, 36), (20, 44), (21, 25), (21, 42), (21, 47), (21, 48), (22, 33), (22, 37), (23, 31), (23, 37), (23, 41), (24, 42), (24, 46), (25, 28), (25, 37), (25, 43), (26, 38), (27, 33), (27, 43), (27, 50), (28, 42), (29, 38), (29, 43), (30, 38), (31, 44), (31, 45), (33, 45), (34, 38), (35, 38), (35, 47), (35, 51), (36, 38), (36, 47), (36, 51), (38, 39), (38, 49), (40, 42), (40, 47), (42, 43), (44, 46), (50, 51)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  rintro E rfl ⟨col, hcol⟩
  simp only [List.forall_mem_cons] at hcol
  rcases hcol with ⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10, h0_11, h0_12, h0_13, h0_14, h0_15, h0_16, h0_17, h0_18, h0_19, h0_20, h0_21, h0_22, h0_23, h0_24, h0_25, h0_26, h0_27, h0_28, h0_29, h0_30, h0_31, h0_32, h0_33, h0_34, h0_35, h0_36, h0_37, h0_38, h0_39, h0_40, h0_41, h0_42, h0_43, h0_44, h0_45, h0_46, h0_47, h0_48, h0_49, h0_50, h0_51, h0_52, h0_53, h0_54, h0_55, h0_56, h0_57, h0_58, h0_59, h0_60, h0_61, h0_62, h0_63, h0_64, h0_65, h0_66, h0_67, h0_68, h0_69, h0_70, h0_71, h0_72, h0_73, h0_74, h0_75, h0_76, h0_77, h0_78, h0_79, h0_80, h0_81, h0_82, h0_83, h0_84, h0_85, h0_86, h0_87, h0_88, h0_89, h0_90, h0_91, h0_92, h0_93, h0_94, h0_95, h0_96, h0_97, h0_98, h0_99, h0_100, h0_101, h0_102, h0_103, h0_104, h0_105, h0_106, h0_107, h0_108, h0_109, h0_110, h0_111, h0_112, h0_113, h0_114, h0_115, h0_116, h0_117, _⟩
  let w : Fin 3 → Fin 3 → ℤ := fun x y => if x = y then 0 else if y = x + 1 then 1 else -1
  have hw_anti : ∀ x y : Fin 3, w y x = - w x y := by decide
  have hw_tri : ∀ x y z : Fin 3, x ≠ y → y ≠ z → w x y + w y z = -2 * w x z := by decide
  have hw_odd : ∀ x y : Fin 3, x ≠ y → w x y % 2 = 1 := by decide
  by_cases h2_42 : col 2 = col 42
  · have h42_38 : col 42 ≠ col 38 := by
      rw [← h2_42]; exact h0_9
    let W9 : (Fin 9 → Fin 3) → ℤ := fun f => w (f 0) (f 2) + w (f 1) (f 3) + w (f 2) (f 4) + w (f 3) (f 5) + w (f 4) (f 6) + w (f 5) (f 7) + w (f 6) (f 8) + w (f 7) (f 0) + w (f 8) (f 1)
    have hstep9 : ∀ f g : Fin 9 → Fin 3, g 0 ≠ f 8 → g 0 ≠ f 1 → g 1 ≠ f 0 → g 1 ≠ f 2 → g 2 ≠ f 1 → g 2 ≠ f 3 → g 3 ≠ f 2 → g 3 ≠ f 4 → g 4 ≠ f 3 → g 4 ≠ f 5 → g 5 ≠ f 4 → g 5 ≠ f 6 → g 6 ≠ f 5 → g 6 ≠ f 7 → g 7 ≠ f 6 → g 7 ≠ f 8 → g 8 ≠ f 7 → g 8 ≠ f 0 → W9 g = W9 f := by
      intro f g hl0 hr0 hl1 hr1 hl2 hr2 hl3 hr3 hl4 hr4 hl5 hr5 hl6 hr6 hl7 hr7 hl8 hr8
      have hf0 := hw_tri (f 8) (g 0) (f 1) hl0.symm hr0
      have hg0 := hw_tri (g 8) (f 0) (g 1) hr8 hl1.symm
      have ha0 := hw_anti (f 8) (g 0)
      have hb0 := hw_anti (g 0) (f 1)
      have hf1 := hw_tri (f 0) (g 1) (f 2) hl1.symm hr1
      have hg1 := hw_tri (g 0) (f 1) (g 2) hr0 hl2.symm
      have ha1 := hw_anti (f 0) (g 1)
      have hb1 := hw_anti (g 1) (f 2)
      have hf2 := hw_tri (f 1) (g 2) (f 3) hl2.symm hr2
      have hg2 := hw_tri (g 1) (f 2) (g 3) hr1 hl3.symm
      have ha2 := hw_anti (f 1) (g 2)
      have hb2 := hw_anti (g 2) (f 3)
      have hf3 := hw_tri (f 2) (g 3) (f 4) hl3.symm hr3
      have hg3 := hw_tri (g 2) (f 3) (g 4) hr2 hl4.symm
      have ha3 := hw_anti (f 2) (g 3)
      have hb3 := hw_anti (g 3) (f 4)
      have hf4 := hw_tri (f 3) (g 4) (f 5) hl4.symm hr4
      have hg4 := hw_tri (g 3) (f 4) (g 5) hr3 hl5.symm
      have ha4 := hw_anti (f 3) (g 4)
      have hb4 := hw_anti (g 4) (f 5)
      have hf5 := hw_tri (f 4) (g 5) (f 6) hl5.symm hr5
      have hg5 := hw_tri (g 4) (f 5) (g 6) hr4 hl6.symm
      have ha5 := hw_anti (f 4) (g 5)
      have hb5 := hw_anti (g 5) (f 6)
      have hf6 := hw_tri (f 5) (g 6) (f 7) hl6.symm hr6
      have hg6 := hw_tri (g 5) (f 6) (g 7) hr5 hl7.symm
      have ha6 := hw_anti (f 5) (g 6)
      have hb6 := hw_anti (g 6) (f 7)
      have hf7 := hw_tri (f 6) (g 7) (f 8) hl7.symm hr7
      have hg7 := hw_tri (g 6) (f 7) (g 8) hr6 hl8.symm
      have ha7 := hw_anti (f 6) (g 7)
      have hb7 := hw_anti (g 7) (f 8)
      have hf8 := hw_tri (f 7) (g 8) (f 0) hl8.symm hr8
      have hg8 := hw_tri (g 7) (f 8) (g 0) hr7 hl0.symm
      have ha8 := hw_anti (f 7) (g 8)
      have hb8 := hw_anti (g 8) (f 0)
      dsimp only [W9]
      omega
    have htop9 : ∀ (a : Fin 3) (f : Fin 9 → Fin 3), f 0 ≠ a → f 1 ≠ a → f 2 ≠ a → f 3 ≠ a → f 4 ≠ a → f 5 ≠ a → f 6 ≠ a → f 7 ≠ a → f 8 ≠ a → W9 f = 0 := by
      intro a f h0 h1 h2 h3 h4 h5 h6 h7 h8
      have ht0 := hw_tri (f 0) a (f 2) h0 h2.symm
      have ha0 := hw_anti a (f 0)
      have ht1 := hw_tri (f 1) a (f 3) h1 h3.symm
      have ha1 := hw_anti a (f 1)
      have ht2 := hw_tri (f 2) a (f 4) h2 h4.symm
      have ha2 := hw_anti a (f 2)
      have ht3 := hw_tri (f 3) a (f 5) h3 h5.symm
      have ha3 := hw_anti a (f 3)
      have ht4 := hw_tri (f 4) a (f 6) h4 h6.symm
      have ha4 := hw_anti a (f 4)
      have ht5 := hw_tri (f 5) a (f 7) h5 h7.symm
      have ha5 := hw_anti a (f 5)
      have ht6 := hw_tri (f 6) a (f 8) h6 h8.symm
      have ha6 := hw_anti a (f 6)
      have ht7 := hw_tri (f 7) a (f 0) h7 h0.symm
      have ha7 := hw_anti a (f 7)
      have ht8 := hw_tri (f 8) a (f 1) h8 h1.symm
      have ha8 := hw_anti a (f 8)
      dsimp only [W9]
      omega
    have hbot9 : ∀ f : Fin 9 → Fin 3, f 0 ≠ f 1 → f 1 ≠ f 2 → f 2 ≠ f 3 → f 3 ≠ f 4 → f 4 ≠ f 5 → f 5 ≠ f 6 → f 6 ≠ f 7 → f 7 ≠ f 8 → f 8 ≠ f 0 → W9 f ≠ 0 := by
      intro f h0 h1 h2 h3 h4 h5 h6 h7 h8
      have ht0 := hw_tri (f 0) (f 1) (f 2) h0 h1
      have ho0 := hw_odd (f 0) (f 1) h0
      have ht1 := hw_tri (f 1) (f 2) (f 3) h1 h2
      have ho1 := hw_odd (f 1) (f 2) h1
      have ht2 := hw_tri (f 2) (f 3) (f 4) h2 h3
      have ho2 := hw_odd (f 2) (f 3) h2
      have ht3 := hw_tri (f 3) (f 4) (f 5) h3 h4
      have ho3 := hw_odd (f 3) (f 4) h3
      have ht4 := hw_tri (f 4) (f 5) (f 6) h4 h5
      have ho4 := hw_odd (f 4) (f 5) h4
      have ht5 := hw_tri (f 5) (f 6) (f 7) h5 h6
      have ho5 := hw_odd (f 5) (f 6) h5
      have ht6 := hw_tri (f 6) (f 7) (f 8) h6 h7
      have ho6 := hw_odd (f 6) (f 7) h6
      have ht7 := hw_tri (f 7) (f 8) (f 0) h7 h8
      have ho7 := hw_odd (f 7) (f 8) h7
      have ht8 := hw_tri (f 8) (f 0) (f 1) h8 h0
      have ho8 := hw_odd (f 8) (f 0) h8
      dsimp only [W9]
      omega
    let f9_0 : Fin 9 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 8 | ⟨1, _⟩ => col 11 | ⟨2, _⟩ => col 46 | ⟨3, _⟩ => col 44 | ⟨4, _⟩ => col 31 | ⟨5, _⟩ => col 45 | ⟨6, _⟩ => col 33 | ⟨7, _⟩ => col 27 | ⟨8, _⟩ => col 50
    let f9_1 : Fin 9 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 51 | ⟨1, _⟩ => col 12 | ⟨2, _⟩ => col 20 | ⟨3, _⟩ => col 17 | ⟨4, _⟩ => col 13 | ⟨5, _⟩ => col 18 | ⟨6, _⟩ => col 16 | ⟨7, _⟩ => col 5 | ⟨8, _⟩ => col 43
    let f9_2 : Fin 9 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 42 | ⟨1, _⟩ => col 36 | ⟨2, _⟩ => col 49 | ⟨3, _⟩ => col 4 | ⟨4, _⟩ => col 39 | ⟨5, _⟩ => col 30 | ⟨6, _⟩ => col 26 | ⟨7, _⟩ => col 29 | ⟨8, _⟩ => col 35
    have hW9_2 : W9 f9_2 = 0 := htop9 (col 38) f9_2 h42_38 h0_108 h0_112.symm h0_18 h0_111.symm h0_100 h0_93 h0_98 h0_105
    have hW9_1 : W9 f9_1 = 0 := by
      have heq := hstep9 f9_1 f9_2 h0_115 h0_50.symm h0_110 h0_77.symm h0_52.symm h0_69.symm h0_17 h0_15 h0_67.symm h0_73.symm h0_53.symm h0_63.symm h0_70.symm h0_20.symm h0_62.symm h0_99 h0_22.symm h0_107
      omega
    have hW9_0 : W9 f9_0 = 0 := by
      have heq := hstep9 f9_0 f9_1 h0_117.symm h0_48.symm h0_34.symm h0_51 h0_46.symm h0_78 h0_68 h0_65 h0_54 h0_55 h0_71 h0_72 h0_64 h0_61 h0_21 h0_23 h0_95.symm h0_36.symm
      omega
    exact hbot9 f9_0 h0_33 h0_47 h0_116.symm h0_101.symm h0_102 h0_103.symm h0_94.symm h0_96 h0_37.symm hW9_0
  ·
    let W7 : (Fin 7 → Fin 3) → ℤ := fun f => w (f 0) (f 2) + w (f 1) (f 3) + w (f 2) (f 4) + w (f 3) (f 5) + w (f 4) (f 6) + w (f 5) (f 0) + w (f 6) (f 1)
    have hstep7 : ∀ f g : Fin 7 → Fin 3, g 0 ≠ f 6 → g 0 ≠ f 1 → g 1 ≠ f 0 → g 1 ≠ f 2 → g 2 ≠ f 1 → g 2 ≠ f 3 → g 3 ≠ f 2 → g 3 ≠ f 4 → g 4 ≠ f 3 → g 4 ≠ f 5 → g 5 ≠ f 4 → g 5 ≠ f 6 → g 6 ≠ f 5 → g 6 ≠ f 0 → W7 g = W7 f := by
      intro f g hl0 hr0 hl1 hr1 hl2 hr2 hl3 hr3 hl4 hr4 hl5 hr5 hl6 hr6
      have hf0 := hw_tri (f 6) (g 0) (f 1) hl0.symm hr0
      have hg0 := hw_tri (g 6) (f 0) (g 1) hr6 hl1.symm
      have ha0 := hw_anti (f 6) (g 0)
      have hb0 := hw_anti (g 0) (f 1)
      have hf1 := hw_tri (f 0) (g 1) (f 2) hl1.symm hr1
      have hg1 := hw_tri (g 0) (f 1) (g 2) hr0 hl2.symm
      have ha1 := hw_anti (f 0) (g 1)
      have hb1 := hw_anti (g 1) (f 2)
      have hf2 := hw_tri (f 1) (g 2) (f 3) hl2.symm hr2
      have hg2 := hw_tri (g 1) (f 2) (g 3) hr1 hl3.symm
      have ha2 := hw_anti (f 1) (g 2)
      have hb2 := hw_anti (g 2) (f 3)
      have hf3 := hw_tri (f 2) (g 3) (f 4) hl3.symm hr3
      have hg3 := hw_tri (g 2) (f 3) (g 4) hr2 hl4.symm
      have ha3 := hw_anti (f 2) (g 3)
      have hb3 := hw_anti (g 3) (f 4)
      have hf4 := hw_tri (f 3) (g 4) (f 5) hl4.symm hr4
      have hg4 := hw_tri (g 3) (f 4) (g 5) hr3 hl5.symm
      have ha4 := hw_anti (f 3) (g 4)
      have hb4 := hw_anti (g 4) (f 5)
      have hf5 := hw_tri (f 4) (g 5) (f 6) hl5.symm hr5
      have hg5 := hw_tri (g 4) (f 5) (g 6) hr4 hl6.symm
      have ha5 := hw_anti (f 4) (g 5)
      have hb5 := hw_anti (g 5) (f 6)
      have hf6 := hw_tri (f 5) (g 6) (f 0) hl6.symm hr6
      have hg6 := hw_tri (g 5) (f 6) (g 0) hr5 hl0.symm
      have ha6 := hw_anti (f 5) (g 6)
      have hb6 := hw_anti (g 6) (f 0)
      dsimp only [W7]
      omega
    have htop7 : ∀ (a : Fin 3) (f : Fin 7 → Fin 3), f 0 ≠ a → f 1 ≠ a → f 2 ≠ a → f 3 ≠ a → f 4 ≠ a → f 5 ≠ a → f 6 ≠ a → W7 f = 0 := by
      intro a f h0 h1 h2 h3 h4 h5 h6
      have ht0 := hw_tri (f 0) a (f 2) h0 h2.symm
      have ha0 := hw_anti a (f 0)
      have ht1 := hw_tri (f 1) a (f 3) h1 h3.symm
      have ha1 := hw_anti a (f 1)
      have ht2 := hw_tri (f 2) a (f 4) h2 h4.symm
      have ha2 := hw_anti a (f 2)
      have ht3 := hw_tri (f 3) a (f 5) h3 h5.symm
      have ha3 := hw_anti a (f 3)
      have ht4 := hw_tri (f 4) a (f 6) h4 h6.symm
      have ha4 := hw_anti a (f 4)
      have ht5 := hw_tri (f 5) a (f 0) h5 h0.symm
      have ha5 := hw_anti a (f 5)
      have ht6 := hw_tri (f 6) a (f 1) h6 h1.symm
      have ha6 := hw_anti a (f 6)
      dsimp only [W7]
      omega
    have hbot7 : ∀ f : Fin 7 → Fin 3, f 0 ≠ f 1 → f 1 ≠ f 2 → f 2 ≠ f 3 → f 3 ≠ f 4 → f 4 ≠ f 5 → f 5 ≠ f 6 → f 6 ≠ f 0 → W7 f ≠ 0 := by
      intro f h0 h1 h2 h3 h4 h5 h6
      have ht0 := hw_tri (f 0) (f 1) (f 2) h0 h1
      have ho0 := hw_odd (f 0) (f 1) h0
      have ht1 := hw_tri (f 1) (f 2) (f 3) h1 h2
      have ho1 := hw_odd (f 1) (f 2) h1
      have ht2 := hw_tri (f 2) (f 3) (f 4) h2 h3
      have ho2 := hw_odd (f 2) (f 3) h2
      have ht3 := hw_tri (f 3) (f 4) (f 5) h3 h4
      have ho3 := hw_odd (f 3) (f 4) h3
      have ht4 := hw_tri (f 4) (f 5) (f 6) h4 h5
      have ho4 := hw_odd (f 4) (f 5) h4
      have ht5 := hw_tri (f 5) (f 6) (f 0) h5 h6
      have ho5 := hw_odd (f 5) (f 6) h5
      have ht6 := hw_tri (f 6) (f 0) (f 1) h6 h0
      have ho6 := hw_odd (f 6) (f 0) h6
      dsimp only [W7]
      omega
    let f7_0 : Fin 7 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 0 | ⟨1, _⟩ => col 41 | ⟨2, _⟩ => col 23 | ⟨3, _⟩ => col 37 | ⟨4, _⟩ => col 22 | ⟨5, _⟩ => col 10 | ⟨6, _⟩ => col 32
    let f7_1 : Fin 7 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 15 | ⟨1, _⟩ => col 14 | ⟨2, _⟩ => col 9 | ⟨3, _⟩ => col 7 | ⟨4, _⟩ => col 25 | ⟨5, _⟩ => col 3 | ⟨6, _⟩ => col 48
    let f7_2 : Fin 7 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 2 | ⟨1, _⟩ => col 6 | ⟨2, _⟩ => col 1 | ⟨3, _⟩ => col 28 | ⟨4, _⟩ => col 24 | ⟨5, _⟩ => col 21 | ⟨6, _⟩ => col 40
    have hW7_2 : W7 f7_2 = 0 := htop7 (col 42) f7_2 h2_42 h0_26 h0_7 h0_97 h0_88 h0_80 h0_113
    have hW7_1 : W7 f7_1 = 0 := by
      have heq := hstep7 f7_1 f7_2 h0_10 h0_8 h0_25 h0_24 h0_6 h0_5 h0_38.symm h0_90.symm h0_30.symm h0_12.symm h0_79 h0_82 h0_14.symm h0_59.symm
      omega
    have hW7_0 : W7 f7_0 = 0 := by
      have heq := hstep7 f7_0 f7_1 h0_58 h0_60 h0_0.symm h0_56 h0_40 h0_39 h0_29 h0_28 h0_91 h0_42.symm h0_11 h0_13 h0_44.symm h0_4.symm
      omega
    exact hbot7 f7_0 h0_3 h0_87.symm h0_86 h0_84.symm h0_41.symm h0_43 h0_1.symm hW7_0
