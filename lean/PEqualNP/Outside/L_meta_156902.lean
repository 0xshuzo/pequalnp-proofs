import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156902 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868022688849068031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
