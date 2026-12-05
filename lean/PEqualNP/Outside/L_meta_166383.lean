import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373277635909255168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
