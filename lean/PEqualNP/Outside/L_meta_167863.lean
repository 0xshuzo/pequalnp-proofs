import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167863 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686903399841792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 4]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
