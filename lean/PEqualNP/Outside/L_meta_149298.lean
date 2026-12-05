import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149298 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940370590354440191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
