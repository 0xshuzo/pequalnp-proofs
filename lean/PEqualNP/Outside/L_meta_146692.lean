import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146692 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709551611 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
