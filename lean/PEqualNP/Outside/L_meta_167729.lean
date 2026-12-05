import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167729 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442390011957512192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
