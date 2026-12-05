import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156216 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157513412804145392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [1, 4] },
        { op := .or, inputs := [6, 0] },
        { op := .and, inputs := [7, 5] },
        { op := .and, inputs := [7, 8] },
        { op := .and, inputs := [9, 8] },
        { op := .not, inputs := [10] },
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