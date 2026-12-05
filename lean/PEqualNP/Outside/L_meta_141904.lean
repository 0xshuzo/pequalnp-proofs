import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141904 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269165557018864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 2]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
