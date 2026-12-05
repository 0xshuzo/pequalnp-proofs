import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168686 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027808051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [5] },
        { op := .not, inputs := [1] },
        { op := .or, inputs := [7, 3] },
        { op := .and, inputs := [8, 6] },
        { op := .or, inputs := [9, 4] }
      ]
      output := 10 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel