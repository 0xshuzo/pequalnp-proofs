import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167091 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13830765496388075504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
