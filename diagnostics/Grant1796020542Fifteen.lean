import PEqualNP.Defs

theorem Fifteen76502 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 829702313 (6 * i.val + j.val)) C := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 11]⟩,
      ⟨.or, [3, 12]⟩,
      ⟨.or, [2, 13]⟩,
      ⟨.or, [4, 8]⟩,
      ⟨.or, [0, 15]⟩,
      ⟨.and, [14, 16]⟩,
      ⟨.or, [0, 3]⟩,
      ⟨.and, [9, 18]⟩,
      ⟨.or, [17, 19]⟩,
      ⟨.and, [1, 7]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.or, [6, 10]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [23, 24]⟩,
      ⟨.or, [22, 25]⟩], 26⟩
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj
    have small : j < 15 := hj
    interval_cases j <;> decide
