import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146631 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35872114221216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
