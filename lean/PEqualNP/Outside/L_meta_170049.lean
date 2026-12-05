import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170049 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (178913280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
