import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649517991299072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
