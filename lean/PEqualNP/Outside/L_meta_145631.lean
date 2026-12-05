import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196803550828263423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
