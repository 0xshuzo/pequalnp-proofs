import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150059 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297783022023377024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
