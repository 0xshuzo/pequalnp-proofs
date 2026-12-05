import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925740955937450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
