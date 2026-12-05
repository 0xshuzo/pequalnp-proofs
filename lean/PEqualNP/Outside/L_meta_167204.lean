import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167204 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17325612134363623664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [2, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
