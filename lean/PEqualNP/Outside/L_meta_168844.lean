import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168844 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433233068653281024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [3, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
