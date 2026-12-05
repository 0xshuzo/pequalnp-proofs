import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157717 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102936173776735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
