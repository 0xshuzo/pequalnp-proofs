import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167698 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470695178239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
