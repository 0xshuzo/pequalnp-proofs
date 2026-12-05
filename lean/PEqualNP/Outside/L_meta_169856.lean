import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169856 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9570149780815872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [4, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
