import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6052930262390602752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
