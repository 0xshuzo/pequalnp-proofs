import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168123 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14902073397030551552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [0, 4] },
        { op := .or, inputs := [5, 4] },
        { op := .and, inputs := [7, 1] },
        { op := .not, inputs := [2] },
        { op := .and, inputs := [9, 6] },
        { op := .or, inputs := [8, 10] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel