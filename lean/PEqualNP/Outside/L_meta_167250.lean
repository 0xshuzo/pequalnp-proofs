import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167250 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17718556905651369376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
