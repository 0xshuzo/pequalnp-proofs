import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431262438885752712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [3, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
