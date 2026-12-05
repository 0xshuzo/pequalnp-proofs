import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170102 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6193950687510222165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [4, 3] },
        { op := .and, inputs := [6, 2] },
        { op := .and, inputs := [7, 5] },
        { op := .not, inputs := [8] },
        { op := .or, inputs := [9, 3] },
        { op := .and, inputs := [0, 10] },
        { op := .not, inputs := [11] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel