import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168926 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072510552200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
