import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158276 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659353637523950090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [2] },
        { op := .and, inputs := [0, 4] },
        { op := .or, inputs := [6, 7] },
        { op := .or, inputs := [0, 5] },
        { op := .and, inputs := [8, 9] }
      ]
      output := 10 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel