import PEqualNP.Defs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150987 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (1084258158798241788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 5]⟩,
      ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩
  refine ⟨C, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · change ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (1084258158798241788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    decide +kernel
