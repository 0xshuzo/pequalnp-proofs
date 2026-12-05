import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152781 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2521941020829006847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
