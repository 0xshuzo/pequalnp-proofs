import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167899 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147507294888285680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
