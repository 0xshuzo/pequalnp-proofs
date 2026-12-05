import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148989 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26740530810388495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
