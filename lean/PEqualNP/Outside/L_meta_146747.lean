import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146747 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3705457868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
