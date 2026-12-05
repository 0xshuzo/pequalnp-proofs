import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168717 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254084373479424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
