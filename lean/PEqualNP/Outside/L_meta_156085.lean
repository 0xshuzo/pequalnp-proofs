import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156085 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229857997095784785 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [2, 5] },
        { op := .not, inputs := [6] },
        { op := .or, inputs := [4, 7] },
        { op := .and, inputs := [1, 8] },
        { op := .or, inputs := [0, 9] },
        { op := .not, inputs := [10] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel
