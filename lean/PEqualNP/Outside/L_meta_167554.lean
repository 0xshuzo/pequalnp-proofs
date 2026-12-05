import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167554 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16861734293951531008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
