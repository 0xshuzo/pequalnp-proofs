import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166953 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086455866223820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

