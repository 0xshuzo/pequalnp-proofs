import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_211 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (1981 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((1981 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 0]⟩,
      ⟨.or, [2, 0]⟩,
      ⟨.or, [2, 1]⟩,
      ⟨.and, [5, 10]⟩,
      ⟨.or, [4, 11]⟩,
      ⟨.or, [6, 12]⟩,
      ⟨.and, [13, 9]⟩,
      ⟨.or, [7, 12]⟩,
      ⟨.and, [15, 8]⟩,
      ⟨.or, [14, 16]⟩,
      ⟨.and, [5, 0]⟩,
      ⟨.and, [6, 1]⟩,
      ⟨.or, [19, 18]⟩,
      ⟨.and, [7, 2]⟩,
      ⟨.or, [21, 20]⟩,
      ⟨.or, [3, 22]⟩], 17⟩
  refine ⟨witness, ?_, by decide, by decide, 23, by decide, by decide +kernel, by decide +kernel⟩
  simp [witness, PEqualNP.MetaComplexity.Monotone2]
