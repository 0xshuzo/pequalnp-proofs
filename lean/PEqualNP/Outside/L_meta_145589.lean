import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10308607608055891968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
