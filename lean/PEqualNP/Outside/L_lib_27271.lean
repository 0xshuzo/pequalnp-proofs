import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27271 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 7), (0, 8), (0, 10), (1, 4), (1, 17), (1, 20), (2, 5), (2, 7), (2, 9), (2, 18), (3, 5), (3, 18), (3, 21), (3, 24), (4, 8), (4, 20), (5, 18), (5, 21), (6, 11), (6, 19), (6, 23), (7, 10), (7, 20), (8, 15), (9, 12), (9, 16), (9, 21), (10, 17), (10, 22), (11, 12), (11, 14), (12, 13), (12, 23), (13, 14), (13, 21), (13, 24), (14, 19), (14, 22), (15, 17), (15, 22), (16, 19), (16, 22), (16, 23), (17, 22), (18, 24), (22, 24)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  rintro E rfl ⟨col0, hcol0⟩
  simp only [List.forall_mem_cons] at hcol0
  rcases hcol0 with ⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10, h0_11, h0_12, h0_13, h0_14, h0_15, h0_16, h0_17, h0_18, h0_19, h0_20, h0_21, h0_22, h0_23, h0_24, h0_25, h0_26, h0_27, h0_28, h0_29, h0_30, h0_31, h0_32, h0_33, h0_34, h0_35, h0_36, h0_37, h0_38, h0_39, h0_40, h0_41, h0_42, h0_43, h0_44, h0_45, _⟩
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    rintro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
  let σ : Fin 3 → Fin 3 := fun x => if x = col0 1 then 0 else if x = col0 4 then 1 else 2
  have hσ_aux : ∀ u v : Fin 3, u ≠ v → ∀ x y : Fin 3, x ≠ y →
      (if x = u then (0 : Fin 3) else if x = v then 1 else 2) ≠
      (if y = u then (0 : Fin 3) else if y = v then 1 else 2) := by decide
  have hσ_inj : ∀ x y : Fin 3, x ≠ y → σ x ≠ σ y := hσ_aux (col0 1) (col0 4) h0_3
  let col : ℕ → Fin 3 := fun v => σ (col0 v)
  have hc1 : col 1 = 0 := by simp only [col, σ, ite_true]
  have hc4 : col 4 = 1 := by simp only [col, σ, Ne.symm h0_3, ite_false, ite_true]
  have hc20 : col 20 = 2 := by simp only [col, σ, Ne.symm h0_5, Ne.symm h0_15, ite_false]
  have he0 : col 0 ≠ col 7 := hσ_inj _ _ h0_0
  have he1 : col 0 ≠ col 8 := hσ_inj _ _ h0_1
  have he2 : col 0 ≠ col 10 := hσ_inj _ _ h0_2
  have he3 : col 1 ≠ col 4 := hσ_inj _ _ h0_3
  have he4 : col 1 ≠ col 17 := hσ_inj _ _ h0_4
  have he5 : col 1 ≠ col 20 := hσ_inj _ _ h0_5
  have he6 : col 2 ≠ col 5 := hσ_inj _ _ h0_6
  have he7 : col 2 ≠ col 7 := hσ_inj _ _ h0_7
  have he8 : col 2 ≠ col 9 := hσ_inj _ _ h0_8
  have he9 : col 2 ≠ col 18 := hσ_inj _ _ h0_9
  have he10 : col 3 ≠ col 5 := hσ_inj _ _ h0_10
  have he11 : col 3 ≠ col 18 := hσ_inj _ _ h0_11
  have he12 : col 3 ≠ col 21 := hσ_inj _ _ h0_12
  have he13 : col 3 ≠ col 24 := hσ_inj _ _ h0_13
  have he14 : col 4 ≠ col 8 := hσ_inj _ _ h0_14
  have he15 : col 4 ≠ col 20 := hσ_inj _ _ h0_15
  have he16 : col 5 ≠ col 18 := hσ_inj _ _ h0_16
  have he17 : col 5 ≠ col 21 := hσ_inj _ _ h0_17
  have he18 : col 6 ≠ col 11 := hσ_inj _ _ h0_18
  have he19 : col 6 ≠ col 19 := hσ_inj _ _ h0_19
  have he20 : col 6 ≠ col 23 := hσ_inj _ _ h0_20
  have he21 : col 7 ≠ col 10 := hσ_inj _ _ h0_21
  have he22 : col 7 ≠ col 20 := hσ_inj _ _ h0_22
  have he23 : col 8 ≠ col 15 := hσ_inj _ _ h0_23
  have he24 : col 9 ≠ col 12 := hσ_inj _ _ h0_24
  have he25 : col 9 ≠ col 16 := hσ_inj _ _ h0_25
  have he26 : col 9 ≠ col 21 := hσ_inj _ _ h0_26
  have he27 : col 10 ≠ col 17 := hσ_inj _ _ h0_27
  have he28 : col 10 ≠ col 22 := hσ_inj _ _ h0_28
  have he29 : col 11 ≠ col 12 := hσ_inj _ _ h0_29
  have he30 : col 11 ≠ col 14 := hσ_inj _ _ h0_30
  have he31 : col 12 ≠ col 13 := hσ_inj _ _ h0_31
  have he32 : col 12 ≠ col 23 := hσ_inj _ _ h0_32
  have he33 : col 13 ≠ col 14 := hσ_inj _ _ h0_33
  have he34 : col 13 ≠ col 21 := hσ_inj _ _ h0_34
  have he35 : col 13 ≠ col 24 := hσ_inj _ _ h0_35
  have he36 : col 14 ≠ col 19 := hσ_inj _ _ h0_36
  have he37 : col 14 ≠ col 22 := hσ_inj _ _ h0_37
  have he38 : col 15 ≠ col 17 := hσ_inj _ _ h0_38
  have he39 : col 15 ≠ col 22 := hσ_inj _ _ h0_39
  have he40 : col 16 ≠ col 19 := hσ_inj _ _ h0_40
  have he41 : col 16 ≠ col 22 := hσ_inj _ _ h0_41
  have he42 : col 16 ≠ col 23 := hσ_inj _ _ h0_42
  have he43 : col 17 ≠ col 22 := hσ_inj _ _ h0_43
  have he44 : col 18 ≠ col 24 := hσ_inj _ _ h0_44
  have he45 : col 22 ≠ col 24 := hσ_inj _ _ h0_45
  rcases hfin3 (col 7) with hc7 | hc7 | hc7
  ·
    rcases hfin3 (col 2) with hc2 | hc2 | hc2
    · exact he7 (hc2.trans hc7.symm)
    ·
      rcases hfin3 (col 5) with hc5 | hc5 | hc5
      ·
        have hc18 : col 18 = 2 := by
          rcases hfin3 (col 18) with hv | hv | hv
          · exact False.elim (he16.symm (hv.trans hc5.symm))
          · exact False.elim (he9.symm (hv.trans hc2.symm))
          · exact hv
        have hc3 : col 3 = 1 := by
          rcases hfin3 (col 3) with hv | hv | hv
          · exact False.elim (he10 (hv.trans hc5.symm))
          · exact hv
          · exact False.elim (he11 (hv.trans hc18.symm))
        have hc21 : col 21 = 2 := by
          rcases hfin3 (col 21) with hv | hv | hv
          · exact False.elim (he17.symm (hv.trans hc5.symm))
          · exact False.elim (he12.symm (hv.trans hc3.symm))
          · exact hv
        have hc9 : col 9 = 0 := by
          rcases hfin3 (col 9) with hv | hv | hv
          · exact hv
          · exact False.elim (he8.symm (hv.trans hc2.symm))
          · exact False.elim (he26 (hv.trans hc21.symm))
        have hc24 : col 24 = 0 := by
          rcases hfin3 (col 24) with hv | hv | hv
          · exact hv
          · exact False.elim (he13.symm (hv.trans hc3.symm))
          · exact False.elim (he44.symm (hv.trans hc18.symm))
        have hc13 : col 13 = 1 := by
          rcases hfin3 (col 13) with hv | hv | hv
          · exact False.elim (he35 (hv.trans hc24.symm))
          · exact hv
          · exact False.elim (he34 (hv.trans hc21.symm))
        have hc12 : col 12 = 2 := by
          rcases hfin3 (col 12) with hv | hv | hv
          · exact False.elim (he24.symm (hv.trans hc9.symm))
          · exact False.elim (he31 (hv.trans hc13.symm))
          · exact hv
        rcases hfin3 (col 22) with hc22 | hc22 | hc22
        · exact he45 (hc22.trans hc24.symm)
        ·
          have hc10 : col 10 = 2 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact False.elim (he28 (hv.trans hc22.symm))
            · exact hv
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he43 (hv.trans hc22.symm)
          · exact he27.symm (hv.trans hc10.symm)
        ·
          have hc10 : col 10 = 1 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact hv
            · exact False.elim (he28 (hv.trans hc22.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he27.symm (hv.trans hc10.symm)
          · exact he43 (hv.trans hc22.symm)
      · exact he6.symm (hc5.trans hc2.symm)
      ·
        have hc18 : col 18 = 0 := by
          rcases hfin3 (col 18) with hv | hv | hv
          · exact hv
          · exact False.elim (he9.symm (hv.trans hc2.symm))
          · exact False.elim (he16.symm (hv.trans hc5.symm))
        have hc3 : col 3 = 1 := by
          rcases hfin3 (col 3) with hv | hv | hv
          · exact False.elim (he11 (hv.trans hc18.symm))
          · exact hv
          · exact False.elim (he10 (hv.trans hc5.symm))
        have hc21 : col 21 = 0 := by
          rcases hfin3 (col 21) with hv | hv | hv
          · exact hv
          · exact False.elim (he12.symm (hv.trans hc3.symm))
          · exact False.elim (he17.symm (hv.trans hc5.symm))
        have hc9 : col 9 = 2 := by
          rcases hfin3 (col 9) with hv | hv | hv
          · exact False.elim (he26 (hv.trans hc21.symm))
          · exact False.elim (he8.symm (hv.trans hc2.symm))
          · exact hv
        have hc24 : col 24 = 2 := by
          rcases hfin3 (col 24) with hv | hv | hv
          · exact False.elim (he44.symm (hv.trans hc18.symm))
          · exact False.elim (he13.symm (hv.trans hc3.symm))
          · exact hv
        have hc13 : col 13 = 1 := by
          rcases hfin3 (col 13) with hv | hv | hv
          · exact False.elim (he34 (hv.trans hc21.symm))
          · exact hv
          · exact False.elim (he35 (hv.trans hc24.symm))
        have hc12 : col 12 = 0 := by
          rcases hfin3 (col 12) with hv | hv | hv
          · exact hv
          · exact False.elim (he31 (hv.trans hc13.symm))
          · exact False.elim (he24.symm (hv.trans hc9.symm))
        rcases hfin3 (col 22) with hc22 | hc22 | hc22
        ·
          have hc14 : col 14 = 2 := by
            rcases hfin3 (col 14) with hv | hv | hv
            · exact False.elim (he37 (hv.trans hc22.symm))
            · exact False.elim (he33.symm (hv.trans hc13.symm))
            · exact hv
          have hc11 : col 11 = 1 := by
            rcases hfin3 (col 11) with hv | hv | hv
            · exact False.elim (he29 (hv.trans hc12.symm))
            · exact hv
            · exact False.elim (he30 (hv.trans hc14.symm))
          have hc16 : col 16 = 1 := by
            rcases hfin3 (col 16) with hv | hv | hv
            · exact False.elim (he41 (hv.trans hc22.symm))
            · exact hv
            · exact False.elim (he25.symm (hv.trans hc9.symm))
          have hc19 : col 19 = 0 := by
            rcases hfin3 (col 19) with hv | hv | hv
            · exact hv
            · exact False.elim (he40.symm (hv.trans hc16.symm))
            · exact False.elim (he36.symm (hv.trans hc14.symm))
          have hc6 : col 6 = 2 := by
            rcases hfin3 (col 6) with hv | hv | hv
            · exact False.elim (he19 (hv.trans hc19.symm))
            · exact False.elim (he18 (hv.trans hc11.symm))
            · exact hv
          rcases hfin3 (col 23) with hv | hv | hv
          · exact he32.symm (hv.trans hc12.symm)
          · exact he42.symm (hv.trans hc16.symm)
          · exact he20.symm (hv.trans hc6.symm)
        ·
          have hc10 : col 10 = 2 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact False.elim (he28 (hv.trans hc22.symm))
            · exact hv
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he43 (hv.trans hc22.symm)
          · exact he27.symm (hv.trans hc10.symm)
        · exact he45 (hc22.trans hc24.symm)
    ·
      rcases hfin3 (col 5) with hc5 | hc5 | hc5
      ·
        have hc18 : col 18 = 1 := by
          rcases hfin3 (col 18) with hv | hv | hv
          · exact False.elim (he16.symm (hv.trans hc5.symm))
          · exact hv
          · exact False.elim (he9.symm (hv.trans hc2.symm))
        have hc3 : col 3 = 2 := by
          rcases hfin3 (col 3) with hv | hv | hv
          · exact False.elim (he10 (hv.trans hc5.symm))
          · exact False.elim (he11 (hv.trans hc18.symm))
          · exact hv
        have hc21 : col 21 = 1 := by
          rcases hfin3 (col 21) with hv | hv | hv
          · exact False.elim (he17.symm (hv.trans hc5.symm))
          · exact hv
          · exact False.elim (he12.symm (hv.trans hc3.symm))
        have hc9 : col 9 = 0 := by
          rcases hfin3 (col 9) with hv | hv | hv
          · exact hv
          · exact False.elim (he26 (hv.trans hc21.symm))
          · exact False.elim (he8.symm (hv.trans hc2.symm))
        have hc24 : col 24 = 0 := by
          rcases hfin3 (col 24) with hv | hv | hv
          · exact hv
          · exact False.elim (he44.symm (hv.trans hc18.symm))
          · exact False.elim (he13.symm (hv.trans hc3.symm))
        have hc13 : col 13 = 2 := by
          rcases hfin3 (col 13) with hv | hv | hv
          · exact False.elim (he35 (hv.trans hc24.symm))
          · exact False.elim (he34 (hv.trans hc21.symm))
          · exact hv
        have hc12 : col 12 = 1 := by
          rcases hfin3 (col 12) with hv | hv | hv
          · exact False.elim (he24.symm (hv.trans hc9.symm))
          · exact hv
          · exact False.elim (he31 (hv.trans hc13.symm))
        rcases hfin3 (col 22) with hc22 | hc22 | hc22
        · exact he45 (hc22.trans hc24.symm)
        ·
          have hc10 : col 10 = 2 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact False.elim (he28 (hv.trans hc22.symm))
            · exact hv
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he43 (hv.trans hc22.symm)
          · exact he27.symm (hv.trans hc10.symm)
        ·
          have hc10 : col 10 = 1 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact hv
            · exact False.elim (he28 (hv.trans hc22.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he27.symm (hv.trans hc10.symm)
          · exact he43 (hv.trans hc22.symm)
      ·
        have hc18 : col 18 = 0 := by
          rcases hfin3 (col 18) with hv | hv | hv
          · exact hv
          · exact False.elim (he16.symm (hv.trans hc5.symm))
          · exact False.elim (he9.symm (hv.trans hc2.symm))
        have hc3 : col 3 = 2 := by
          rcases hfin3 (col 3) with hv | hv | hv
          · exact False.elim (he11 (hv.trans hc18.symm))
          · exact False.elim (he10 (hv.trans hc5.symm))
          · exact hv
        have hc21 : col 21 = 0 := by
          rcases hfin3 (col 21) with hv | hv | hv
          · exact hv
          · exact False.elim (he17.symm (hv.trans hc5.symm))
          · exact False.elim (he12.symm (hv.trans hc3.symm))
        have hc9 : col 9 = 1 := by
          rcases hfin3 (col 9) with hv | hv | hv
          · exact False.elim (he26 (hv.trans hc21.symm))
          · exact hv
          · exact False.elim (he8.symm (hv.trans hc2.symm))
        have hc24 : col 24 = 1 := by
          rcases hfin3 (col 24) with hv | hv | hv
          · exact False.elim (he44.symm (hv.trans hc18.symm))
          · exact hv
          · exact False.elim (he13.symm (hv.trans hc3.symm))
        have hc13 : col 13 = 2 := by
          rcases hfin3 (col 13) with hv | hv | hv
          · exact False.elim (he34 (hv.trans hc21.symm))
          · exact False.elim (he35 (hv.trans hc24.symm))
          · exact hv
        have hc12 : col 12 = 0 := by
          rcases hfin3 (col 12) with hv | hv | hv
          · exact hv
          · exact False.elim (he24.symm (hv.trans hc9.symm))
          · exact False.elim (he31 (hv.trans hc13.symm))
        rcases hfin3 (col 22) with hc22 | hc22 | hc22
        ·
          have hc14 : col 14 = 1 := by
            rcases hfin3 (col 14) with hv | hv | hv
            · exact False.elim (he37 (hv.trans hc22.symm))
            · exact hv
            · exact False.elim (he33.symm (hv.trans hc13.symm))
          have hc11 : col 11 = 2 := by
            rcases hfin3 (col 11) with hv | hv | hv
            · exact False.elim (he29 (hv.trans hc12.symm))
            · exact False.elim (he30 (hv.trans hc14.symm))
            · exact hv
          have hc16 : col 16 = 2 := by
            rcases hfin3 (col 16) with hv | hv | hv
            · exact False.elim (he41 (hv.trans hc22.symm))
            · exact False.elim (he25.symm (hv.trans hc9.symm))
            · exact hv
          have hc19 : col 19 = 0 := by
            rcases hfin3 (col 19) with hv | hv | hv
            · exact hv
            · exact False.elim (he36.symm (hv.trans hc14.symm))
            · exact False.elim (he40.symm (hv.trans hc16.symm))
          have hc6 : col 6 = 1 := by
            rcases hfin3 (col 6) with hv | hv | hv
            · exact False.elim (he19 (hv.trans hc19.symm))
            · exact hv
            · exact False.elim (he18 (hv.trans hc11.symm))
          rcases hfin3 (col 23) with hv | hv | hv
          · exact he32.symm (hv.trans hc12.symm)
          · exact he20.symm (hv.trans hc6.symm)
          · exact he42.symm (hv.trans hc16.symm)
        · exact he45 (hc22.trans hc24.symm)
        ·
          have hc10 : col 10 = 1 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact hv
            · exact False.elim (he28 (hv.trans hc22.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he27.symm (hv.trans hc10.symm)
          · exact he43 (hv.trans hc22.symm)
      · exact he6.symm (hc5.trans hc2.symm)
  ·
    rcases hfin3 (col 2) with hc2 | hc2 | hc2
    ·
      rcases hfin3 (col 5) with hc5 | hc5 | hc5
      · exact he6.symm (hc5.trans hc2.symm)
      ·
        have hc18 : col 18 = 2 := by
          rcases hfin3 (col 18) with hv | hv | hv
          · exact False.elim (he9.symm (hv.trans hc2.symm))
          · exact False.elim (he16.symm (hv.trans hc5.symm))
          · exact hv
        have hc3 : col 3 = 0 := by
          rcases hfin3 (col 3) with hv | hv | hv
          · exact hv
          · exact False.elim (he10 (hv.trans hc5.symm))
          · exact False.elim (he11 (hv.trans hc18.symm))
        have hc21 : col 21 = 2 := by
          rcases hfin3 (col 21) with hv | hv | hv
          · exact False.elim (he12.symm (hv.trans hc3.symm))
          · exact False.elim (he17.symm (hv.trans hc5.symm))
          · exact hv
        have hc9 : col 9 = 1 := by
          rcases hfin3 (col 9) with hv | hv | hv
          · exact False.elim (he8.symm (hv.trans hc2.symm))
          · exact hv
          · exact False.elim (he26 (hv.trans hc21.symm))
        have hc24 : col 24 = 1 := by
          rcases hfin3 (col 24) with hv | hv | hv
          · exact False.elim (he13.symm (hv.trans hc3.symm))
          · exact hv
          · exact False.elim (he44.symm (hv.trans hc18.symm))
        have hc13 : col 13 = 0 := by
          rcases hfin3 (col 13) with hv | hv | hv
          · exact hv
          · exact False.elim (he35 (hv.trans hc24.symm))
          · exact False.elim (he34 (hv.trans hc21.symm))
        have hc12 : col 12 = 2 := by
          rcases hfin3 (col 12) with hv | hv | hv
          · exact False.elim (he31 (hv.trans hc13.symm))
          · exact False.elim (he24.symm (hv.trans hc9.symm))
          · exact hv
        rcases hfin3 (col 22) with hc22 | hc22 | hc22
        ·
          have hc10 : col 10 = 2 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he28 (hv.trans hc22.symm))
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact hv
          have hc0 : col 0 = 0 := by
            rcases hfin3 (col 0) with hv | hv | hv
            · exact hv
            · exact False.elim (he0 (hv.trans hc7.symm))
            · exact False.elim (he2 (hv.trans hc10.symm))
          have hc8 : col 8 = 2 := by
            rcases hfin3 (col 8) with hv | hv | hv
            · exact False.elim (he1.symm (hv.trans hc0.symm))
            · exact False.elim (he14.symm (hv.trans hc4.symm))
            · exact hv
          have hc15 : col 15 = 1 := by
            rcases hfin3 (col 15) with hv | hv | hv
            · exact False.elim (he39 (hv.trans hc22.symm))
            · exact hv
            · exact False.elim (he23.symm (hv.trans hc8.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he38.symm (hv.trans hc15.symm)
          · exact he27.symm (hv.trans hc10.symm)
        · exact he45 (hc22.trans hc24.symm)
        ·
          have hc10 : col 10 = 0 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact False.elim (he28 (hv.trans hc22.symm))
          have hc0 : col 0 = 2 := by
            rcases hfin3 (col 0) with hv | hv | hv
            · exact False.elim (he2 (hv.trans hc10.symm))
            · exact False.elim (he0 (hv.trans hc7.symm))
            · exact hv
          have hc8 : col 8 = 0 := by
            rcases hfin3 (col 8) with hv | hv | hv
            · exact hv
            · exact False.elim (he14.symm (hv.trans hc4.symm))
            · exact False.elim (he1.symm (hv.trans hc0.symm))
          have hc14 : col 14 = 1 := by
            rcases hfin3 (col 14) with hv | hv | hv
            · exact False.elim (he33.symm (hv.trans hc13.symm))
            · exact hv
            · exact False.elim (he37 (hv.trans hc22.symm))
          have hc11 : col 11 = 0 := by
            rcases hfin3 (col 11) with hv | hv | hv
            · exact hv
            · exact False.elim (he30 (hv.trans hc14.symm))
            · exact False.elim (he29 (hv.trans hc12.symm))
          have hc15 : col 15 = 1 := by
            rcases hfin3 (col 15) with hv | hv | hv
            · exact False.elim (he23.symm (hv.trans hc8.symm))
            · exact hv
            · exact False.elim (he39 (hv.trans hc22.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he38.symm (hv.trans hc15.symm)
          · exact he43 (hv.trans hc22.symm)
      ·
        have hc18 : col 18 = 1 := by
          rcases hfin3 (col 18) with hv | hv | hv
          · exact False.elim (he9.symm (hv.trans hc2.symm))
          · exact hv
          · exact False.elim (he16.symm (hv.trans hc5.symm))
        have hc3 : col 3 = 0 := by
          rcases hfin3 (col 3) with hv | hv | hv
          · exact hv
          · exact False.elim (he11 (hv.trans hc18.symm))
          · exact False.elim (he10 (hv.trans hc5.symm))
        have hc21 : col 21 = 1 := by
          rcases hfin3 (col 21) with hv | hv | hv
          · exact False.elim (he12.symm (hv.trans hc3.symm))
          · exact hv
          · exact False.elim (he17.symm (hv.trans hc5.symm))
        have hc9 : col 9 = 2 := by
          rcases hfin3 (col 9) with hv | hv | hv
          · exact False.elim (he8.symm (hv.trans hc2.symm))
          · exact False.elim (he26 (hv.trans hc21.symm))
          · exact hv
        have hc24 : col 24 = 2 := by
          rcases hfin3 (col 24) with hv | hv | hv
          · exact False.elim (he13.symm (hv.trans hc3.symm))
          · exact False.elim (he44.symm (hv.trans hc18.symm))
          · exact hv
        have hc13 : col 13 = 0 := by
          rcases hfin3 (col 13) with hv | hv | hv
          · exact hv
          · exact False.elim (he34 (hv.trans hc21.symm))
          · exact False.elim (he35 (hv.trans hc24.symm))
        have hc12 : col 12 = 1 := by
          rcases hfin3 (col 12) with hv | hv | hv
          · exact False.elim (he31 (hv.trans hc13.symm))
          · exact hv
          · exact False.elim (he24.symm (hv.trans hc9.symm))
        rcases hfin3 (col 22) with hc22 | hc22 | hc22
        ·
          have hc10 : col 10 = 2 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he28 (hv.trans hc22.symm))
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact hv
          have hc0 : col 0 = 0 := by
            rcases hfin3 (col 0) with hv | hv | hv
            · exact hv
            · exact False.elim (he0 (hv.trans hc7.symm))
            · exact False.elim (he2 (hv.trans hc10.symm))
          have hc8 : col 8 = 2 := by
            rcases hfin3 (col 8) with hv | hv | hv
            · exact False.elim (he1.symm (hv.trans hc0.symm))
            · exact False.elim (he14.symm (hv.trans hc4.symm))
            · exact hv
          have hc15 : col 15 = 1 := by
            rcases hfin3 (col 15) with hv | hv | hv
            · exact False.elim (he39 (hv.trans hc22.symm))
            · exact hv
            · exact False.elim (he23.symm (hv.trans hc8.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he38.symm (hv.trans hc15.symm)
          · exact he27.symm (hv.trans hc10.symm)
        ·
          have hc14 : col 14 = 2 := by
            rcases hfin3 (col 14) with hv | hv | hv
            · exact False.elim (he33.symm (hv.trans hc13.symm))
            · exact False.elim (he37 (hv.trans hc22.symm))
            · exact hv
          have hc11 : col 11 = 0 := by
            rcases hfin3 (col 11) with hv | hv | hv
            · exact hv
            · exact False.elim (he29 (hv.trans hc12.symm))
            · exact False.elim (he30 (hv.trans hc14.symm))
          have hc16 : col 16 = 0 := by
            rcases hfin3 (col 16) with hv | hv | hv
            · exact hv
            · exact False.elim (he41 (hv.trans hc22.symm))
            · exact False.elim (he25.symm (hv.trans hc9.symm))
          have hc17 : col 17 = 2 := by
            rcases hfin3 (col 17) with hv | hv | hv
            · exact False.elim (he4.symm (hv.trans hc1.symm))
            · exact False.elim (he43 (hv.trans hc22.symm))
            · exact hv
          have hc10 : col 10 = 0 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact hv
            · exact False.elim (he28 (hv.trans hc22.symm))
            · exact False.elim (he27 (hv.trans hc17.symm))
          have hc0 : col 0 = 2 := by
            rcases hfin3 (col 0) with hv | hv | hv
            · exact False.elim (he2 (hv.trans hc10.symm))
            · exact False.elim (he0 (hv.trans hc7.symm))
            · exact hv
          have hc8 : col 8 = 0 := by
            rcases hfin3 (col 8) with hv | hv | hv
            · exact hv
            · exact False.elim (he14.symm (hv.trans hc4.symm))
            · exact False.elim (he1.symm (hv.trans hc0.symm))
          rcases hfin3 (col 15) with hv | hv | hv
          · exact he23.symm (hv.trans hc8.symm)
          · exact he39 (hv.trans hc22.symm)
          · exact he38 (hv.trans hc17.symm)
        · exact he45 (hc22.trans hc24.symm)
    · exact he7 (hc2.trans hc7.symm)
    ·
      rcases hfin3 (col 5) with hc5 | hc5 | hc5
      ·
        have hc18 : col 18 = 1 := by
          rcases hfin3 (col 18) with hv | hv | hv
          · exact False.elim (he16.symm (hv.trans hc5.symm))
          · exact hv
          · exact False.elim (he9.symm (hv.trans hc2.symm))
        have hc3 : col 3 = 2 := by
          rcases hfin3 (col 3) with hv | hv | hv
          · exact False.elim (he10 (hv.trans hc5.symm))
          · exact False.elim (he11 (hv.trans hc18.symm))
          · exact hv
        have hc21 : col 21 = 1 := by
          rcases hfin3 (col 21) with hv | hv | hv
          · exact False.elim (he17.symm (hv.trans hc5.symm))
          · exact hv
          · exact False.elim (he12.symm (hv.trans hc3.symm))
        have hc9 : col 9 = 0 := by
          rcases hfin3 (col 9) with hv | hv | hv
          · exact hv
          · exact False.elim (he26 (hv.trans hc21.symm))
          · exact False.elim (he8.symm (hv.trans hc2.symm))
        have hc24 : col 24 = 0 := by
          rcases hfin3 (col 24) with hv | hv | hv
          · exact hv
          · exact False.elim (he44.symm (hv.trans hc18.symm))
          · exact False.elim (he13.symm (hv.trans hc3.symm))
        have hc13 : col 13 = 2 := by
          rcases hfin3 (col 13) with hv | hv | hv
          · exact False.elim (he35 (hv.trans hc24.symm))
          · exact False.elim (he34 (hv.trans hc21.symm))
          · exact hv
        have hc12 : col 12 = 1 := by
          rcases hfin3 (col 12) with hv | hv | hv
          · exact False.elim (he24.symm (hv.trans hc9.symm))
          · exact hv
          · exact False.elim (he31 (hv.trans hc13.symm))
        rcases hfin3 (col 22) with hc22 | hc22 | hc22
        · exact he45 (hc22.trans hc24.symm)
        ·
          have hc14 : col 14 = 0 := by
            rcases hfin3 (col 14) with hv | hv | hv
            · exact hv
            · exact False.elim (he37 (hv.trans hc22.symm))
            · exact False.elim (he33.symm (hv.trans hc13.symm))
          have hc11 : col 11 = 2 := by
            rcases hfin3 (col 11) with hv | hv | hv
            · exact False.elim (he30 (hv.trans hc14.symm))
            · exact False.elim (he29 (hv.trans hc12.symm))
            · exact hv
          have hc16 : col 16 = 2 := by
            rcases hfin3 (col 16) with hv | hv | hv
            · exact False.elim (he25.symm (hv.trans hc9.symm))
            · exact False.elim (he41 (hv.trans hc22.symm))
            · exact hv
          have hc17 : col 17 = 2 := by
            rcases hfin3 (col 17) with hv | hv | hv
            · exact False.elim (he4.symm (hv.trans hc1.symm))
            · exact False.elim (he43 (hv.trans hc22.symm))
            · exact hv
          have hc10 : col 10 = 0 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact hv
            · exact False.elim (he28 (hv.trans hc22.symm))
            · exact False.elim (he27 (hv.trans hc17.symm))
          have hc0 : col 0 = 2 := by
            rcases hfin3 (col 0) with hv | hv | hv
            · exact False.elim (he2 (hv.trans hc10.symm))
            · exact False.elim (he0 (hv.trans hc7.symm))
            · exact hv
          have hc8 : col 8 = 0 := by
            rcases hfin3 (col 8) with hv | hv | hv
            · exact hv
            · exact False.elim (he14.symm (hv.trans hc4.symm))
            · exact False.elim (he1.symm (hv.trans hc0.symm))
          rcases hfin3 (col 15) with hv | hv | hv
          · exact he23.symm (hv.trans hc8.symm)
          · exact he39 (hv.trans hc22.symm)
          · exact he38 (hv.trans hc17.symm)
        ·
          have hc10 : col 10 = 0 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact False.elim (he28 (hv.trans hc22.symm))
          have hc0 : col 0 = 2 := by
            rcases hfin3 (col 0) with hv | hv | hv
            · exact False.elim (he2 (hv.trans hc10.symm))
            · exact False.elim (he0 (hv.trans hc7.symm))
            · exact hv
          have hc8 : col 8 = 0 := by
            rcases hfin3 (col 8) with hv | hv | hv
            · exact hv
            · exact False.elim (he14.symm (hv.trans hc4.symm))
            · exact False.elim (he1.symm (hv.trans hc0.symm))
          have hc15 : col 15 = 1 := by
            rcases hfin3 (col 15) with hv | hv | hv
            · exact False.elim (he23.symm (hv.trans hc8.symm))
            · exact hv
            · exact False.elim (he39 (hv.trans hc22.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he38.symm (hv.trans hc15.symm)
          · exact he43 (hv.trans hc22.symm)
      ·
        have hc18 : col 18 = 0 := by
          rcases hfin3 (col 18) with hv | hv | hv
          · exact hv
          · exact False.elim (he16.symm (hv.trans hc5.symm))
          · exact False.elim (he9.symm (hv.trans hc2.symm))
        have hc3 : col 3 = 2 := by
          rcases hfin3 (col 3) with hv | hv | hv
          · exact False.elim (he11 (hv.trans hc18.symm))
          · exact False.elim (he10 (hv.trans hc5.symm))
          · exact hv
        have hc21 : col 21 = 0 := by
          rcases hfin3 (col 21) with hv | hv | hv
          · exact hv
          · exact False.elim (he17.symm (hv.trans hc5.symm))
          · exact False.elim (he12.symm (hv.trans hc3.symm))
        have hc9 : col 9 = 1 := by
          rcases hfin3 (col 9) with hv | hv | hv
          · exact False.elim (he26 (hv.trans hc21.symm))
          · exact hv
          · exact False.elim (he8.symm (hv.trans hc2.symm))
        have hc24 : col 24 = 1 := by
          rcases hfin3 (col 24) with hv | hv | hv
          · exact False.elim (he44.symm (hv.trans hc18.symm))
          · exact hv
          · exact False.elim (he13.symm (hv.trans hc3.symm))
        have hc13 : col 13 = 2 := by
          rcases hfin3 (col 13) with hv | hv | hv
          · exact False.elim (he34 (hv.trans hc21.symm))
          · exact False.elim (he35 (hv.trans hc24.symm))
          · exact hv
        have hc12 : col 12 = 0 := by
          rcases hfin3 (col 12) with hv | hv | hv
          · exact hv
          · exact False.elim (he24.symm (hv.trans hc9.symm))
          · exact False.elim (he31 (hv.trans hc13.symm))
        rcases hfin3 (col 22) with hc22 | hc22 | hc22
        ·
          have hc10 : col 10 = 2 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact False.elim (he28 (hv.trans hc22.symm))
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact hv
          have hc0 : col 0 = 0 := by
            rcases hfin3 (col 0) with hv | hv | hv
            · exact hv
            · exact False.elim (he0 (hv.trans hc7.symm))
            · exact False.elim (he2 (hv.trans hc10.symm))
          have hc8 : col 8 = 2 := by
            rcases hfin3 (col 8) with hv | hv | hv
            · exact False.elim (he1.symm (hv.trans hc0.symm))
            · exact False.elim (he14.symm (hv.trans hc4.symm))
            · exact hv
          have hc14 : col 14 = 1 := by
            rcases hfin3 (col 14) with hv | hv | hv
            · exact False.elim (he37 (hv.trans hc22.symm))
            · exact hv
            · exact False.elim (he33.symm (hv.trans hc13.symm))
          have hc11 : col 11 = 2 := by
            rcases hfin3 (col 11) with hv | hv | hv
            · exact False.elim (he29 (hv.trans hc12.symm))
            · exact False.elim (he30 (hv.trans hc14.symm))
            · exact hv
          have hc15 : col 15 = 1 := by
            rcases hfin3 (col 15) with hv | hv | hv
            · exact False.elim (he39 (hv.trans hc22.symm))
            · exact hv
            · exact False.elim (he23.symm (hv.trans hc8.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he38.symm (hv.trans hc15.symm)
          · exact he27.symm (hv.trans hc10.symm)
        · exact he45 (hc22.trans hc24.symm)
        ·
          have hc10 : col 10 = 0 := by
            rcases hfin3 (col 10) with hv | hv | hv
            · exact hv
            · exact False.elim (he21.symm (hv.trans hc7.symm))
            · exact False.elim (he28 (hv.trans hc22.symm))
          have hc0 : col 0 = 2 := by
            rcases hfin3 (col 0) with hv | hv | hv
            · exact False.elim (he2 (hv.trans hc10.symm))
            · exact False.elim (he0 (hv.trans hc7.symm))
            · exact hv
          have hc8 : col 8 = 0 := by
            rcases hfin3 (col 8) with hv | hv | hv
            · exact hv
            · exact False.elim (he14.symm (hv.trans hc4.symm))
            · exact False.elim (he1.symm (hv.trans hc0.symm))
          have hc15 : col 15 = 1 := by
            rcases hfin3 (col 15) with hv | hv | hv
            · exact False.elim (he23.symm (hv.trans hc8.symm))
            · exact hv
            · exact False.elim (he39 (hv.trans hc22.symm))
          rcases hfin3 (col 17) with hv | hv | hv
          · exact he4.symm (hv.trans hc1.symm)
          · exact he38.symm (hv.trans hc15.symm)
          · exact he43 (hv.trans hc22.symm)
      · exact he6.symm (hc5.trans hc2.symm)
  · exact he22 (hc7.trans hc20.symm)
