import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170707 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557417694659294015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

