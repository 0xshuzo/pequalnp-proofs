import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164874 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (83889301225472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [2, 0] },
        { op := .not, inputs := [6] },
        { op := .not, inputs := [4] },
        { op := .and, inputs := [5, 8] },
        { op := .and, inputs := [9, 1] },
        { op := .and, inputs := [10, 1] },
        { op := .and, inputs := [11, 7] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel