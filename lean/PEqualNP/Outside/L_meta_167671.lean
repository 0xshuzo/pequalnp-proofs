import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167671 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56295197458239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [2, 5] },
        { op := .and, inputs := [6, 1] },
        { op := .or, inputs := [7, 4] },
        { op := .and, inputs := [8, 5] },
        { op := .or, inputs := [9, 7] },
        { op := .not, inputs := [10] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel