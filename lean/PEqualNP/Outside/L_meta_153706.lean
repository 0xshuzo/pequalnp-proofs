import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153706 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350755243931400874 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
