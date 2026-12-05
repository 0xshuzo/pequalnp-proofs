import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159640 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086454846205952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [5, 1] },
        { op := .or, inputs := [5, 0] },
        { op := .not, inputs := [6] },
        { op := .or, inputs := [8, 7] },
        { op := .and, inputs := [9, 2] },
        { op := .and, inputs := [10, 3] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel
