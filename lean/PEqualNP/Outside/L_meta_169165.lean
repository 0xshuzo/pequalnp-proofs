import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787143458301939792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
