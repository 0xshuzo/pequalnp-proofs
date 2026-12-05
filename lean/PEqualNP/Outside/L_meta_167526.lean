import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71926747859290248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
