import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169762 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073675853004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
