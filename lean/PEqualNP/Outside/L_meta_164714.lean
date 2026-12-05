import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164714 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689442638302513288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

