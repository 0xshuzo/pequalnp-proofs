import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169008 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336634317209600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [3, 2] },
        { op := .and, inputs := [5, 6] },
        { op := .or, inputs := [0, 2] },
        { op := .or, inputs := [7, 8] },
        { op := .and, inputs := [9, 4] },
        { op := .or, inputs := [10, 7] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel