import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165308 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746783780317134847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
