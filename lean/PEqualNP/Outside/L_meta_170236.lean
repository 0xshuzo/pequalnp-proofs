import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170236 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508625283168796672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 4]⟩], 12⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

