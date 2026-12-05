import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171036 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225219749406375116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
