import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149962 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445993476601238869 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
