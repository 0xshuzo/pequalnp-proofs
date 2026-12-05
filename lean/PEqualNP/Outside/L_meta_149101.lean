import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149101 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (95984431932969301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
