import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154761 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035472220175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
