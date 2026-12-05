import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169195 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16203951463573946368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [0, 1] },
        { op := .not, inputs := [5] },
        { op := .and, inputs := [2, 6] },
        { op := .or, inputs := [8, 7] },
        { op := .and, inputs := [9, 4] }
      ]
      output := 10 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel