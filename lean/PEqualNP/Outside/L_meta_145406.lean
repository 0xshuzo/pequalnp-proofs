import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145406 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073407561728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
