import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167856 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743707037245600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [3, 4] },
        { op := .or, inputs := [6, 0] },
        { op := .and, inputs := [7, 5] },
        { op := .and, inputs := [2, 0] },
        { op := .or, inputs := [9, 8] }
      ]
      output := 10 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel