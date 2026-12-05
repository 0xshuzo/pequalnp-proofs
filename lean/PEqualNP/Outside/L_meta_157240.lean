import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157240 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321571502129349631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [2, 4] },
        { op := .or, inputs := [6, 1] },
        { op := .or, inputs := [7, 2] },
        { op := .and, inputs := [8, 3] },
        { op := .and, inputs := [4, 0] },
        { op := .not, inputs := [9] },
        { op := .or, inputs := [10, 11] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel