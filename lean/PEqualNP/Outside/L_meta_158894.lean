import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738255033552391423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
