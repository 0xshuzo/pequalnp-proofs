import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168899 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336703116443648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [0] },
        { op := .and, inputs := [6, 1] },
        { op := .not, inputs := [7] },
        { op := .or, inputs := [8, 3] },
        { op := .and, inputs := [2, 5] },
        { op := .or, inputs := [9, 10] },
        { op := .and, inputs := [11, 4] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel