import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168604 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072310795424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 5]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
