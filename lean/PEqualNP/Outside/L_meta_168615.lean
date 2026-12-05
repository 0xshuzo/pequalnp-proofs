import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168615 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403879413481472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [4, 3] },
        { op := .and, inputs := [6, 1] },
        { op := .or, inputs := [0, 2] },
        { op := .or, inputs := [8, 7] },
        { op := .and, inputs := [9, 5] }
      ]
      output := 10 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel