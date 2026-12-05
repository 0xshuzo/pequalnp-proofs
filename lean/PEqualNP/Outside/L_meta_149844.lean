import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149844 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18100867625682940723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
