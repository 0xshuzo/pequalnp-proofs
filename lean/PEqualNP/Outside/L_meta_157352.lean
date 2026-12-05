import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157352 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414646015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
