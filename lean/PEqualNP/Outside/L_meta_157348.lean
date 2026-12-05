import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157348 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727173013237760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [0, 5] },
        { op := .or, inputs := [6, 4] },
        { op := .or, inputs := [2, 4] },
        { op := .or, inputs := [7, 3] },
        { op := .and, inputs := [9, 8] }
      ]
      output := 10 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel