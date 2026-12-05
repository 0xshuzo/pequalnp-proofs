import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149763 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659524727613598378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 6]⟩, ⟨.or, [9, 0]⟩], 10⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
