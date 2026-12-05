import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166424 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360568345738670080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
