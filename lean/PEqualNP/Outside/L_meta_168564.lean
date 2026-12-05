import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168564 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398705678254691669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

