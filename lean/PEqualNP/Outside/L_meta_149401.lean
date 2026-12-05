import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149401 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69806378356048008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
