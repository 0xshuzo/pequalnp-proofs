import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71870677061206015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩, ⟨.not, [6]⟩, ⟨.or, [13, 12]⟩], 14⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
