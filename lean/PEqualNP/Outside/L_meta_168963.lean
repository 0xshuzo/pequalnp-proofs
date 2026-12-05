import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168963 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459584641206723106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
