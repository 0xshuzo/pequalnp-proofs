import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_159286 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592318832645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let guardedCircuit : Circuit :=
    { gates :=
        [ ⟨.or, [0, 3]⟩
        , ⟨.not, [6]⟩
        , ⟨.or, [7, 5]⟩
        , ⟨.not, [2]⟩
        , ⟨.and, [8, 9]⟩ ]
      output := 10 }
  refine ⟨guardedCircuit, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo, guardedCircuit]
