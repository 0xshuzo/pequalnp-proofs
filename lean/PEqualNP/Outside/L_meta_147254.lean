import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147254 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446723170103717116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
