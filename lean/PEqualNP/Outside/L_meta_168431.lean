import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168431 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17325612684111048944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [2, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
