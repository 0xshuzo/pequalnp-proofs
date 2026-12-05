import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164872 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198712006869763 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
