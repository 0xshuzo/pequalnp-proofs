import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149755 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086454040887296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [7, 9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
