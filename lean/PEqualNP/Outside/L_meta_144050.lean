import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925742376451925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
