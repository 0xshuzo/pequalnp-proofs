import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657617778118400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
