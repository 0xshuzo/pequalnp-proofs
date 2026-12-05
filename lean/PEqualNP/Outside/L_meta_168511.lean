import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168511 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297642316613025928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [1] },
        { op := .or, inputs := [6, 3] },
        { op := .not, inputs := [7] },
        { op := .and, inputs := [4, 5] },
        { op := .and, inputs := [7, 9] },
        { op := .or, inputs := [10, 8] },
        { op := .and, inputs := [11, 0] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel