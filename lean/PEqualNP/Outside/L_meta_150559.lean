import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150559 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641736492679168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
