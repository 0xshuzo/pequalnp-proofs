import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446466270985913175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
