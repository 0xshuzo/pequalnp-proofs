import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149752 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922337203685477580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
