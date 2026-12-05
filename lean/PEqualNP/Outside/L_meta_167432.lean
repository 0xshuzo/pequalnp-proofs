import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167432 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640996059742208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 5]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
