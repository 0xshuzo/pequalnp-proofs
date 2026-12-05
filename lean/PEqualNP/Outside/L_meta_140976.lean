import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140976 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45036683478958080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
