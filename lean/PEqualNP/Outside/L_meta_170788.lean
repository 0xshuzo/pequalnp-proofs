import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170788 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574532109296992255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩, ⟨.not, [12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
