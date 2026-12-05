import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146234 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757432787246557866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
