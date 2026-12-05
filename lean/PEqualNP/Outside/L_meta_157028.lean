import PEqualNP.Defs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157028 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (3467824627877687296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩
  refine ⟨C, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · change ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (3467824627877687296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    decide +kernel
