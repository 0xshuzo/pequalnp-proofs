import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155378 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477111812336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [0, 1] },
        { op := .and, inputs := [6, 2] },
        { op := .or, inputs := [7, 4] },
        { op := .and, inputs := [3, 8] },
        { op := .not, inputs := [9] },
        { op := .or, inputs := [5, 10] },
        { op := .and, inputs := [11, 2] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel
