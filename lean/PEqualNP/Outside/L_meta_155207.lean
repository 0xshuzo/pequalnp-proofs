import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155207 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56049323225850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
