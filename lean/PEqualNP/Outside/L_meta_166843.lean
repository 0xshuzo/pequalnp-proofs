import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166843 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297817658643972095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [0, 2] },
        { op := .and, inputs := [2, 3] },
        { op := .and, inputs := [7, 6] },
        { op := .and, inputs := [8, 3] },
        { op := .or, inputs := [9, 4] },
        { op := .and, inputs := [10, 0] },
        { op := .not, inputs := [5] },
        { op := .or, inputs := [11, 12] }
      ]
      output := 13 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel