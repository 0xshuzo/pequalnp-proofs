import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269307520404672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 1]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
