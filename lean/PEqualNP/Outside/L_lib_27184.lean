import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27184 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 7), (0, 8), (0, 11), (0, 13), (0, 18), (1, 8), (1, 10), (1, 12), (1, 13), (2, 7), (2, 9), (2, 12), (2, 13), (2, 15), (3, 10), (3, 11), (3, 14), (3, 17), (3, 18), (4, 6), (4, 8), (4, 10), (5, 7), (5, 8), (5, 10), (5, 14), (5, 18), (6, 7), (6, 11), (6, 15), (6, 17), (7, 9), (7, 14), (7, 15), (8, 9), (8, 11), (8, 12), (8, 14), (8, 17), (9, 12), (9, 13), (10, 16), (11, 16), (12, 13), (12, 16), (13, 15), (14, 16), (14, 18)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  rintro E rfl ⟨col0, hcol0⟩
  simp only [List.forall_mem_cons] at hcol0
  rcases hcol0 with ⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10, h0_11, h0_12, h0_13, h0_14, h0_15, h0_16, h0_17, h0_18, h0_19, h0_20, h0_21, h0_22, h0_23, h0_24, h0_25, h0_26, h0_27, h0_28, h0_29, h0_30, h0_31, h0_32, h0_33, h0_34, h0_35, h0_36, h0_37, h0_38, h0_39, h0_40, h0_41, h0_42, h0_43, h0_44, h0_45, h0_46, h0_47, h0_48, _⟩
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    rintro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
  let σ : Fin 3 → Fin 3 := fun x => if x = col0 0 then 0 else if x = col0 8 then 1 else 2
  have hσ_aux : ∀ u v : Fin 3, u ≠ v → ∀ x y : Fin 3, x ≠ y →
      (if x = u then (0 : Fin 3) else if x = v then 1 else 2) ≠
      (if y = u then (0 : Fin 3) else if y = v then 1 else 2) := by decide
  have hσ_inj : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y := hσ_aux (col0 0) (col0 8) h0_2
  let col : ℕ → Fin 3 := fun v => σ (col0 v)
  have hc0 : col 0 = 0 := if_pos rfl
  have hc8 : col 8 = 1 := by dsimp only [col, σ]; rw [if_neg (Ne.symm h0_2), if_pos rfl]
  have hc11 : col 11 = 2 := by dsimp only [col, σ]; rw [if_neg (Ne.symm h0_3), if_neg (Ne.symm h0_36)]
  have he0 : col 0 ≠ col 4 := hσ_inj _ _ h0_0
  have he1 : col 0 ≠ col 7 := hσ_inj _ _ h0_1
  have he2 : col 0 ≠ col 8 := hσ_inj _ _ h0_2
  have he3 : col 0 ≠ col 11 := hσ_inj _ _ h0_3
  have he10 : col 2 ≠ col 7 := hσ_inj _ _ h0_10
  have he11 : col 2 ≠ col 9 := hσ_inj _ _ h0_11
  have he12 : col 2 ≠ col 12 := hσ_inj _ _ h0_12
  have he14 : col 2 ≠ col 15 := hσ_inj _ _ h0_14
  have he20 : col 4 ≠ col 6 := hσ_inj _ _ h0_20
  have he21 : col 4 ≠ col 8 := hσ_inj _ _ h0_21
  have he23 : col 5 ≠ col 7 := hσ_inj _ _ h0_23
  have he24 : col 5 ≠ col 8 := hσ_inj _ _ h0_24
  have he26 : col 5 ≠ col 14 := hσ_inj _ _ h0_26
  have he28 : col 6 ≠ col 7 := hσ_inj _ _ h0_28
  have he30 : col 6 ≠ col 15 := hσ_inj _ _ h0_30
  have he31 : col 6 ≠ col 17 := hσ_inj _ _ h0_31
  have he32 : col 7 ≠ col 9 := hσ_inj _ _ h0_32
  have he33 : col 7 ≠ col 14 := hσ_inj _ _ h0_33
  have he34 : col 7 ≠ col 15 := hσ_inj _ _ h0_34
  have he36 : col 8 ≠ col 11 := hσ_inj _ _ h0_36
  have he37 : col 8 ≠ col 12 := hσ_inj _ _ h0_37
  have he38 : col 8 ≠ col 14 := hσ_inj _ _ h0_38
  have he39 : col 8 ≠ col 17 := hσ_inj _ _ h0_39
  have he40 : col 9 ≠ col 12 := hσ_inj _ _ h0_40
  have hc4 : col 4 = 2 := by
    rcases hfin3 (col 4) with hv | hv | hv
    · exact False.elim (he0.symm (hv.trans hc0.symm))
    · exact False.elim (he21 (hv.trans hc8.symm))
    · exact hv
  rcases hfin3 (col 6) with hc6 | hc6 | hc6
  ·
    have hc17 : col 17 = 2 := by
      rcases hfin3 (col 17) with hv | hv | hv
      · exact False.elim (he31.symm (hv.trans hc6.symm))
      · exact False.elim (he39.symm (hv.trans hc8.symm))
      · exact hv
    rcases hfin3 (col 7) with hc7 | hc7 | hc7
    · exact he1.symm (hc7.trans hc0.symm)
    ·
      have hc15 : col 15 = 2 := by
        rcases hfin3 (col 15) with hv | hv | hv
        · exact False.elim (he30.symm (hv.trans hc6.symm))
        · exact False.elim (he34.symm (hv.trans hc7.symm))
        · exact hv
      have hc2 : col 2 = 0 := by
        rcases hfin3 (col 2) with hv | hv | hv
        · exact hv
        · exact False.elim (he10 (hv.trans hc7.symm))
        · exact False.elim (he14 (hv.trans hc15.symm))
      have hc9 : col 9 = 2 := by
        rcases hfin3 (col 9) with hv | hv | hv
        · exact False.elim (he11.symm (hv.trans hc2.symm))
        · exact False.elim (he32.symm (hv.trans hc7.symm))
        · exact hv
      rcases hfin3 (col 12) with hv | hv | hv
      · exact he12.symm (hv.trans hc2.symm)
      · exact he37.symm (hv.trans hc8.symm)
      · exact he40.symm (hv.trans hc9.symm)
    ·
      have hc5 : col 5 = 0 := by
        rcases hfin3 (col 5) with hv | hv | hv
        · exact hv
        · exact False.elim (he24 (hv.trans hc8.symm))
        · exact False.elim (he23 (hv.trans hc7.symm))
      rcases hfin3 (col 14) with hv | hv | hv
      · exact he26.symm (hv.trans hc5.symm)
      · exact he38.symm (hv.trans hc8.symm)
      · exact he33.symm (hv.trans hc7.symm)
  ·
    have hc7 : col 7 = 2 := by
      rcases hfin3 (col 7) with hv | hv | hv
      · exact False.elim (he1.symm (hv.trans hc0.symm))
      · exact False.elim (he28.symm (hv.trans hc6.symm))
      · exact hv
    have hc5 : col 5 = 0 := by
      rcases hfin3 (col 5) with hv | hv | hv
      · exact hv
      · exact False.elim (he24 (hv.trans hc8.symm))
      · exact False.elim (he23 (hv.trans hc7.symm))
    rcases hfin3 (col 14) with hv | hv | hv
    · exact he26.symm (hv.trans hc5.symm)
    · exact he38.symm (hv.trans hc8.symm)
    · exact he33.symm (hv.trans hc7.symm)
  · exact he20.symm (hc6.trans hc4.symm)
