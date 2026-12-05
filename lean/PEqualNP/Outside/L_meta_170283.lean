import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170283 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977903961350144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [1] },
        { op := .or, inputs := [6, 5] },
        { op := .and, inputs := [7, 2] },
        { op := .or, inputs := [8, 5] },
        { op := .and, inputs := [3, 9] },
        { op := .and, inputs := [10, 0] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel