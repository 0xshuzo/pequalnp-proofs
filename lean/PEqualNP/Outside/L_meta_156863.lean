import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156863 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152921504590135040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
