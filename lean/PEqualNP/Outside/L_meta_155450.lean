import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155450 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13780943664362588160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
