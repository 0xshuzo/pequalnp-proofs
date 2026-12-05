import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170703 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1273111315663749119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [10, 12]⟩], 13⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
