import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150925 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845575888818364415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
