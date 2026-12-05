import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150398 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17308445197313766195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
