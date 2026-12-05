import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167680 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472331606889530115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
