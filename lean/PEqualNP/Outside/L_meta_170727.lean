import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170727 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669010566152320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [1] },
        { op := .or, inputs := [4, 0] },
        { op := .not, inputs := [4] },
        { op := .or, inputs := [7, 6] },
        { op := .and, inputs := [8, 1] },
        { op := .and, inputs := [10, 2] },
        { op := .or, inputs := [11, 5] },
        { op := .and, inputs := [9, 12] }
      ]
      output := 13 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel