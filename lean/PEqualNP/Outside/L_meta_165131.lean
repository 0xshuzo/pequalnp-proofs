import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165131 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462601596108970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 10]⟩], 13⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
