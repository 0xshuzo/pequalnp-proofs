import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415777229226176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
