import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162277 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744065119617008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [0] },
        { op := .and, inputs := [6, 5] },
        { op := .or, inputs := [1, 7] },
        { op := .and, inputs := [5, 8] },
        { op := .or, inputs := [9, 2] },
        { op := .or, inputs := [10, 3] },
        { op := .or, inputs := [11, 4] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel
