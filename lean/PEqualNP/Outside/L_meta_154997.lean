import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154997 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (287953294943256831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
