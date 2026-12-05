import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143994 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220398269723836416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
