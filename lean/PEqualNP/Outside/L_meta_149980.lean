import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149980 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410996205946466432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
