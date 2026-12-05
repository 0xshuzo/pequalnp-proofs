import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057594037927935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
