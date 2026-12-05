import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166262 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073608952570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [5, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
