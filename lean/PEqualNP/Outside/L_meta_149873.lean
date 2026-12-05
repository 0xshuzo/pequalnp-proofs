import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149873 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858894802944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
