import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170115 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700882463490048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
