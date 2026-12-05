import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167916 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527611737750110207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
