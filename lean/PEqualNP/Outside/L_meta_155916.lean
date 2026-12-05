import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242792614430507007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
