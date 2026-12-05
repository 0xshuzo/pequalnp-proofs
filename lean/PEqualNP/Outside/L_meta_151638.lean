import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151638 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (429255202214053205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
