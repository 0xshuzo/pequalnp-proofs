import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14714160705111798579 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
