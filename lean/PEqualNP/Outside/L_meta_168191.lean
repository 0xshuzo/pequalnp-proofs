import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957412932859986956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
