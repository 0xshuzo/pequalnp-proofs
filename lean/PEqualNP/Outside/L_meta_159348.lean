import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446723099952588968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
