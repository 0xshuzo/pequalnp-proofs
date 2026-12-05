import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (847737208910643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
