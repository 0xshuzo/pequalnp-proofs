import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169850 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13525360487691452403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [11, 10]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
