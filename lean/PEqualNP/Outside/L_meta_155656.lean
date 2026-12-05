import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3517578228531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
