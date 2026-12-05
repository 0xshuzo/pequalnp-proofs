import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167884 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922337200249503744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
