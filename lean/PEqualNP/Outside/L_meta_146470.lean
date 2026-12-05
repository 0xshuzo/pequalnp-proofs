import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71792676176858895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
