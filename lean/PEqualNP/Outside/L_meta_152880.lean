import PEqualNP.Defs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152880 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18446744073693626112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
  refine ⟨C, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · change ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446744073693626112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    decide +kernel
