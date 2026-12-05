import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157238 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2377655408417251583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (2377655408417251583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
