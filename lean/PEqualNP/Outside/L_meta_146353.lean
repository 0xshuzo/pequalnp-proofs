import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146353 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899986763323277312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
