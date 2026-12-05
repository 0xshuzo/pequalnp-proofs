import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6160736820817518463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
