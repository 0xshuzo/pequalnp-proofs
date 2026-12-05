import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170062 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264569985474720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [5, 3] },
        { op := .or, inputs := [0, 6] },
        { op := .not, inputs := [4] },
        { op := .and, inputs := [8, 4] },
        { op := .or, inputs := [9, 7] },
        { op := .and, inputs := [10, 2] },
        { op := .and, inputs := [8, 11] },
        { op := .and, inputs := [12, 10] }
      ]
      output := 13 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel