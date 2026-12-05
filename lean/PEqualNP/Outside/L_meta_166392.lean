import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166392 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782938280858385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [5, 2] },
        { op := .not, inputs := [3] },
        { op := .or, inputs := [7, 6] },
        { op := .and, inputs := [8, 0] },
        { op := .or, inputs := [9, 1] },
        { op := .not, inputs := [10] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel