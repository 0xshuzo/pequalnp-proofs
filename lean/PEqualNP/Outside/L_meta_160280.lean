import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160280 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818700688818175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [7, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
