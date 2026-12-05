import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154044 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742976353796096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
