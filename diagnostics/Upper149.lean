import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_149Aux.upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (362 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((362 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [4, 0]⟩,
      ⟨.or, [5, 2]⟩,
      ⟨.or, [9, 6]⟩,
      ⟨.or, [9, 7]⟩,
      ⟨.and, [10, 1]⟩,
      ⟨.and, [11, 8]⟩,
      ⟨.or, [13, 12]⟩,
      ⟨.or, [4, 2]⟩,
      ⟨.or, [6, 1]⟩,
      ⟨.or, [7, 0]⟩,
      ⟨.or, [16, 5]⟩,
      ⟨.or, [16, 15]⟩,
      ⟨.and, [18, 15]⟩,
      ⟨.and, [19, 17]⟩,
      ⟨.or, [20, 3]⟩,
      ⟨.or, [22, 21]⟩], 14⟩
  refine ⟨witness, ?_, by decide, by decide, 23, by decide, by decide +kernel, by decide +kernel⟩
  simp [witness, PEqualNP.MetaComplexity.Monotone2]
