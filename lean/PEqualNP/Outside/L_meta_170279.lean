import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382061405503692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 1]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
