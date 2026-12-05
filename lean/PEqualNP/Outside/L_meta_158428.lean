import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214292361437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
