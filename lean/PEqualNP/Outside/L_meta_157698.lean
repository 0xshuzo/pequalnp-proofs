import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157698 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35321811042304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [2, 5] },
        { op := .not, inputs := [6] },
        { op := .or, inputs := [4, 7] },
        { op := .or, inputs := [1, 8] },
        { op := .not, inputs := [9] },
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