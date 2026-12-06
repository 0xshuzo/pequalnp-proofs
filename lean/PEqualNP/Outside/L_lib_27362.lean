import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27362 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 8), (0, 24), (0, 27), (1, 8), (1, 24), (1, 28), (2, 13), (2, 19), (2, 20), (2, 22), (2, 23), (3, 11), (3, 13), (3, 21), (3, 22), (4, 10), (4, 12), (4, 24), (5, 11), (5, 15), (5, 26), (5, 27), (6, 10), (6, 12), (6, 14), (6, 20), (6, 23), (7, 24), (7, 26), (7, 27), (8, 19), (8, 22), (9, 18), (9, 24), (9, 26), (10, 17), (10, 21), (11, 14), (11, 25), (12, 16), (12, 29), (13, 25), (13, 29), (14, 15), (14, 21), (15, 19), (15, 20), (16, 18), (16, 24), (17, 24), (17, 28), (18, 25), (18, 29), (19, 27), (20, 29), (21, 28), (22, 28), (23, 24), (25, 26)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  rintro E rfl ⟨col, hcol⟩
  simp only [List.forall_mem_cons] at hcol
  rcases hcol with ⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10, h0_11, h0_12, h0_13, h0_14, h0_15, h0_16, h0_17, h0_18, h0_19, h0_20, h0_21, h0_22, h0_23, h0_24, h0_25, h0_26, h0_27, h0_28, h0_29, h0_30, h0_31, h0_32, h0_33, h0_34, h0_35, h0_36, h0_37, h0_38, h0_39, h0_40, h0_41, h0_42, h0_43, h0_44, h0_45, h0_46, h0_47, h0_48, h0_49, h0_50, h0_51, h0_52, h0_53, h0_54, h0_55, h0_56, h0_57, h0_58, _⟩
  let w : Fin 3 → Fin 3 → ℤ := fun x y => if x = y then 0 else if y = x + 1 then 1 else -1
  have hw_anti : ∀ x y : Fin 3, w y x = - w x y := by decide
  have hw_tri : ∀ x y z : Fin 3, x ≠ y → y ≠ z → w x y + w y z = -2 * w x z := by decide
  have hw_odd : ∀ x y : Fin 3, x ≠ y → w x y % 2 = 1 := by decide
  let W : (Fin 7 → Fin 3) → ℤ := fun f => w (f 0) (f 2) + w (f 1) (f 3) + w (f 2) (f 4) + w (f 3) (f 5) + w (f 4) (f 6) + w (f 5) (f 0) + w (f 6) (f 1)
  have hstep : ∀ f g : Fin 7 → Fin 3, g 0 ≠ f 6 → g 0 ≠ f 1 → g 1 ≠ f 0 → g 1 ≠ f 2 → g 2 ≠ f 1 → g 2 ≠ f 3 → g 3 ≠ f 2 → g 3 ≠ f 4 → g 4 ≠ f 3 → g 4 ≠ f 5 → g 5 ≠ f 4 → g 5 ≠ f 6 → g 6 ≠ f 5 → g 6 ≠ f 0 → W g = W f := by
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
    dsimp only [W]
    omega
  have htop : ∀ (a : Fin 3) (f : Fin 7 → Fin 3), f 0 ≠ a → f 1 ≠ a → f 2 ≠ a → f 3 ≠ a → f 4 ≠ a → f 5 ≠ a → f 6 ≠ a → W f = 0 := by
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
    dsimp only [W]
    omega
  have hbot : ∀ f : Fin 7 → Fin 3, f 0 ≠ f 1 → f 1 ≠ f 2 → f 2 ≠ f 3 → f 3 ≠ f 4 → f 4 ≠ f 5 → f 5 ≠ f 6 → f 6 ≠ f 0 → W f ≠ 0 := by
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
    dsimp only [W]
    omega
  let f0 : Fin 7 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 20 | ⟨1, _⟩ => col 2 | ⟨2, _⟩ => col 13 | ⟨3, _⟩ => col 3 | ⟨4, _⟩ => col 11 | ⟨5, _⟩ => col 14 | ⟨6, _⟩ => col 15
  let f1 : Fin 7 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 19 | ⟨1, _⟩ => col 29 | ⟨2, _⟩ => col 22 | ⟨3, _⟩ => col 25 | ⟨4, _⟩ => col 21 | ⟨5, _⟩ => col 5 | ⟨6, _⟩ => col 6
  let f2 : Fin 7 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 12 | ⟨1, _⟩ => col 8 | ⟨2, _⟩ => col 18 | ⟨3, _⟩ => col 28 | ⟨4, _⟩ => col 26 | ⟨5, _⟩ => col 10 | ⟨6, _⟩ => col 27
  let f3 : Fin 7 → Fin 3 := fun i => match i with | ⟨0, _⟩ => col 0 | ⟨1, _⟩ => col 16 | ⟨2, _⟩ => col 1 | ⟨3, _⟩ => col 9 | ⟨4, _⟩ => col 17 | ⟨5, _⟩ => col 7 | ⟨6, _⟩ => col 4
  have hW3 : W f3 = 0 := htop (col 24) f3 h0_1 h0_48 h0_4 h0_33 h0_49 h0_27 h0_17
  have hW2 : W f2 = 0 := by
    have heq := hstep f2 f3 h0_2 h0_0 h0_39.symm h0_47 h0_3 h0_5 h0_32 h0_34 h0_50 h0_35.symm h0_28 h0_29 h0_15 h0_16
    omega
  have hW1 : W f1 = 0 := by
    have heq := hstep f1 f2 h0_23.symm h0_40 h0_30 h0_31 h0_52 h0_51 h0_56.symm h0_55.symm h0_58.symm h0_20.symm h0_36 h0_22.symm h0_21.symm h0_53.symm
    omega
  have hW0 : W f0 = 0 := by
    have heq := hstep f0 f1 h0_45.symm h0_7.symm h0_54.symm h0_42.symm h0_9.symm h0_14.symm h0_41.symm h0_38.symm h0_13.symm h0_44.symm h0_18 h0_19 h0_24 h0_25
    omega
  exact hbot f0 h0_8.symm h0_6 h0_12.symm h0_11 h0_37 h0_43 h0_46 hW0
