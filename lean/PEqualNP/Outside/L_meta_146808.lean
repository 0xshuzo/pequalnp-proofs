import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146808 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446485782966261077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
