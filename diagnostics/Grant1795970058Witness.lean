import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76229 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67970077234 (6 * i.val + j.val)) C := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 10]⟩,
      ⟨.or, [7, 10]⟩,
      ⟨.or, [7, 12]⟩,
      ⟨.or, [8, 12]⟩,
      ⟨.or, [11, 13]⟩,
      ⟨.and, [0, 16]⟩,
      ⟨.and, [1, 9]⟩,
      ⟨.and, [2, 12]⟩,
      ⟨.and, [3, 15]⟩,
      ⟨.and, [4, 14]⟩,
      ⟨.or, [17, 18]⟩,
      ⟨.or, [19, 22]⟩,
      ⟨.or, [20, 23]⟩,
      ⟨.or, [21, 24]⟩,
      ⟨.or, [5, 25]⟩], 26⟩
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj
    have small : j < 15 := hj
    interval_cases j <;> decide
