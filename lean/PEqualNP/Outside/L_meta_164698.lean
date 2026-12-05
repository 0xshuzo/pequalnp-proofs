import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164698 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573187780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 4]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
