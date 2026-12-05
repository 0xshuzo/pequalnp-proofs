import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149919 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6727777361185332701 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
