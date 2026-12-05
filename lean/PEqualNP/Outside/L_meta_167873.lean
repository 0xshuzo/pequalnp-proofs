import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167873 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958195945471948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [0, 5] },
        { op := .not, inputs := [6] },
        { op := .and, inputs := [7, 1] },
        { op := .or, inputs := [8, 3] },
        { op := .or, inputs := [0, 9] },
        { op := .or, inputs := [4, 3] },
        { op := .and, inputs := [10, 11] },
        { op := .or, inputs := [12, 9] }
      ]
      output := 13 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel