import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146602 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313184911704271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
