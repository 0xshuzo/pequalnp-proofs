import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160884 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336681640558506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [4, 1] },
        { op := .not, inputs := [6] },
        { op := .and, inputs := [7, 5] },
        { op := .or, inputs := [8, 2] },
        { op := .and, inputs := [9, 5] },
        { op := .or, inputs := [10, 0] },
        { op := .or, inputs := [11, 3] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel