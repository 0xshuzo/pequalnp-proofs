import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152189 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250540862001512962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 0]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
