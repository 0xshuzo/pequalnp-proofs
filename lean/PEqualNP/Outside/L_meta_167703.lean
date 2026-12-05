import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167703 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (886363928774115148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
