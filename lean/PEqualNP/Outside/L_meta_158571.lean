import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158571 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430888731453994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
