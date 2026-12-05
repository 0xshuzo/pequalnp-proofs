import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167533 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081144286285712384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
