import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147257 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123478959288560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
