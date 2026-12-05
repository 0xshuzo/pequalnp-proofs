import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153945 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289018729500176110 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 0]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
