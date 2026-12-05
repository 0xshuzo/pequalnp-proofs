import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4160747519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
