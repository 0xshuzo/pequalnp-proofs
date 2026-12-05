import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13416276275776991280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
