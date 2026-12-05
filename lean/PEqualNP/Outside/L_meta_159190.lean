import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159190 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742909773413104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [4, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
