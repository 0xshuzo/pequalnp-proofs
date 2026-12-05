import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170858 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578729109216034816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [1, 0] },
        { op := .not, inputs := [6] },
        { op := .and, inputs := [4, 7] },
        { op := .or, inputs := [8, 2] },
        { op := .not, inputs := [9] },
        { op := .and, inputs := [10, 5] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel