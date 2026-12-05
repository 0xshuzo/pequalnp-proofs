import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3459028397419720944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
