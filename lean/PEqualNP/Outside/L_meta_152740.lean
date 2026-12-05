import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152740 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292743084867583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
