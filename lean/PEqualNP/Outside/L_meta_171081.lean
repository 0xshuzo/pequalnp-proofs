import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_171081 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (12659618552268980223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let witness : Circuit :=
    ⟨[⟨.and, [4, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 5]⟩,
      ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩], 11⟩
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
