import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147106 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709550335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.not, [4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [11]⟩], 12⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (18446744073709550335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
