import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472540230529904880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
