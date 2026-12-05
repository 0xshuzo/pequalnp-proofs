import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141760 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (983040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩], 9⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (983040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
