import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657974048751360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 6]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
