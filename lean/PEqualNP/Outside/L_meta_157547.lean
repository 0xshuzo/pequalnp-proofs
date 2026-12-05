import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157547 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153151098381183624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [4, 2] },
        { op := .not, inputs := [4] },
        { op := .and, inputs := [7, 3] },
        { op := .or, inputs := [6, 1] },
        { op := .or, inputs := [9, 8] },
        { op := .and, inputs := [10, 0] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel