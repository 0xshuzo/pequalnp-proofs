import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374742559043957521 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
