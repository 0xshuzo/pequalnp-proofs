import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157942 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3435957388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [0, 4] },
        { op := .not, inputs := [2] },
        { op := .or, inputs := [6, 7] },
        { op := .and, inputs := [8, 1] },
        { op := .not, inputs := [9] },
        { op := .or, inputs := [10, 5] },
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