import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168529 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11596770071271178240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [2, 5] },
        { op := .and, inputs := [6, 0] },
        { op := .not, inputs := [3] },
        { op := .and, inputs := [4, 7] },
        { op := .and, inputs := [8, 6] },
        { op := .or, inputs := [9, 10] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel