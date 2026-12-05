import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146246 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691236648287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
