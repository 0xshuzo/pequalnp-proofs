import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170766 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3694130663826665540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [0, 3]⟩,
    ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
