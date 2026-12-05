import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167536 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1104059240207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
