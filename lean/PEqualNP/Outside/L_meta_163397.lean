import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6868270839596384000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
