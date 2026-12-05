import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170492 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725382011814143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
