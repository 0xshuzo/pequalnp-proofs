import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166428 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196942091977750015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [5, 4] },
        { op := .not, inputs := [6] },
        { op := .and, inputs := [7, 2] },
        { op := .not, inputs := [8] },
        { op := .and, inputs := [9, 0] },
        { op := .and, inputs := [10, 3] },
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