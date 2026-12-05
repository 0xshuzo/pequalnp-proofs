import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166915 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510261437107335680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [4, 0] },
        { op := .not, inputs := [1] },
        { op := .and, inputs := [6, 7] },
        { op := .or, inputs := [8, 0] },
        { op := .and, inputs := [7, 9] },
        { op := .or, inputs := [10, 2] },
        { op := .and, inputs := [11, 3] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel