import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167020 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (228191612489610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
