import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153771 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2861083136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
