import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_209_aux.eighteen : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 18 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4972 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4972 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [4, 1]⟩,
      ⟨.or, [5, 0]⟩,
      ⟨.or, [5, 3]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.or, [11, 7]⟩,
      ⟨.or, [11, 10]⟩,
      ⟨.and, [12, 9]⟩,
      ⟨.and, [13, 8]⟩,
      ⟨.or, [15, 14]⟩,
      ⟨.or, [4, 3]⟩,
      ⟨.or, [5, 1]⟩,
      ⟨.or, [7, 0]⟩,
      ⟨.or, [17, 2]⟩,
      ⟨.or, [19, 6]⟩,
      ⟨.or, [19, 17]⟩,
      ⟨.and, [21, 20]⟩,
      ⟨.and, [22, 18]⟩,
      ⟨.or, [24, 23]⟩], 16⟩
  refine ⟨witness, ?_, by decide, by decide, 25, by decide, by decide +kernel, by decide +kernel⟩
  simp [witness, PEqualNP.MetaComplexity.Monotone2]
