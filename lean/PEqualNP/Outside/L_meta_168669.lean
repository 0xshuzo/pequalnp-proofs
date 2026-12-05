import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168669 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361888511311545605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [2, 0] },
        { op := .or, inputs := [6, 0] },
        { op := .and, inputs := [0, 5] },
        { op := .not, inputs := [6] },
        { op := .not, inputs := [4] },
        { op := .and, inputs := [8, 10] },
        { op := .and, inputs := [11, 7] },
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