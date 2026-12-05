import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151622 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403444662272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
