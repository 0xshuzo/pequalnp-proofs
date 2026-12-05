import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167483 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598733824015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [3, 2] },
        { op := .or, inputs := [6, 5] },
        { op := .or, inputs := [7, 3] },
        { op := .not, inputs := [8] },
        { op := .and, inputs := [5, 4] },
        { op := .or, inputs := [9, 10] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel