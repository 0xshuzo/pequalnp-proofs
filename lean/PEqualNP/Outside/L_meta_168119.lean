import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168119 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18764964765471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [4, 1] },
        { op := .or, inputs := [0, 6] },
        { op := .or, inputs := [7, 1] },
        { op := .or, inputs := [2, 5] },
        { op := .and, inputs := [8, 9] },
        { op := .and, inputs := [10, 7] },
        { op := .not, inputs := [11] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel