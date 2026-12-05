import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156557 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3092471744127740586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [5, 2] },
        { op := .and, inputs := [6, 1] },
        { op := .and, inputs := [7, 4] },
        { op := .or, inputs := [0, 8] },
        { op := .and, inputs := [3, 8] },
        { op := .not, inputs := [10] },
        { op := .and, inputs := [11, 9] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel