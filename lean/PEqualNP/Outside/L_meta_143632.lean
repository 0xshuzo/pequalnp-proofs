import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966857133225728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
