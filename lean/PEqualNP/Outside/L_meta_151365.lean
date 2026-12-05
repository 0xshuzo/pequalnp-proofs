import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151365 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557431166910595071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
