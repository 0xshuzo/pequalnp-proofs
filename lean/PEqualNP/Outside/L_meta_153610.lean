import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153610 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187501092317696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
