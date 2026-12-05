import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (926103347 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
