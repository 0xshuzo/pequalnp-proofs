import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149894302281826048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
