import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164562 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248904472537530368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
