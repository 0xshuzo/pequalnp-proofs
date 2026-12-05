import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230545593870782463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
