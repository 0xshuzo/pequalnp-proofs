import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147457 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11600992260363059455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
