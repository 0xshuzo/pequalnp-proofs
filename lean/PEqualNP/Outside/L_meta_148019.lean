import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687997760883967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
