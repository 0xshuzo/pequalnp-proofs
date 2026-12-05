import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156875 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446657976795115953 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
