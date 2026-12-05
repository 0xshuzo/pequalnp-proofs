import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4503943225802832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
