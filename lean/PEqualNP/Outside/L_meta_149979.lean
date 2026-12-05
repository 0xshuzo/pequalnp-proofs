import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149979 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229722472914091776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
