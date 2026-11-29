import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_163 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (857 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((857 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 4]⟩,
      ⟨.and, [8, 2]⟩,
      ⟨.or, [6, 4]⟩,
      ⟨.and, [10, 1]⟩,
      ⟨.or, [9, 11]⟩,
      ⟨.or, [7, 4]⟩,
      ⟨.and, [13, 0]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.or, [5, 2]⟩,
      ⟨.or, [6, 1]⟩,
      ⟨.and, [17, 16]⟩,
      ⟨.or, [18, 0]⟩,
      ⟨.or, [17, 16]⟩,
      ⟨.or, [7, 19]⟩,
      ⟨.and, [21, 20]⟩,
      ⟨.or, [3, 22]⟩], 15⟩
  refine ⟨witness, ?_, by decide, by decide, 23, by decide, by decide +kernel, by decide +kernel⟩
  simp [witness, PEqualNP.MetaComplexity.Monotone2]
