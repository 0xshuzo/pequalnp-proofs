import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169131 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13524365962245046272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
