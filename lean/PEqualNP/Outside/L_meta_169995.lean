import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169995 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378919646667409930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
