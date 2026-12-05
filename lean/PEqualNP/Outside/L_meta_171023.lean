import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171023 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362863843473663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [1, 0] },
        { op := .not, inputs := [6] },
        { op := .and, inputs := [7, 2] },
        { op := .not, inputs := [8] },
        { op := .and, inputs := [9, 7] },
        { op := .or, inputs := [5, 3] },
        { op := .and, inputs := [11, 10] },
        { op := .not, inputs := [12] }
      ]
      output := 13 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel