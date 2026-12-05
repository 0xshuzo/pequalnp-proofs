import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899991437388563520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
