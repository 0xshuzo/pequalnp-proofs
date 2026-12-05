import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150365 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757414023477645520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
