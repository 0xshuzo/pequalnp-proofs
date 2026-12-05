import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (562958577041922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
