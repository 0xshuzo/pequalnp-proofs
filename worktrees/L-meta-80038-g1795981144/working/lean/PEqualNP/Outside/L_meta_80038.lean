import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27371577950 (6 * i.val + j.val)) C := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 3]⟩,
      ⟨.or, [6, 9]⟩,
      ⟨.or, [7, 10]⟩,
      ⟨.or, [8, 14]⟩,
      ⟨.or, [9, 15]⟩,
      ⟨.or, [10, 13]⟩,
      ⟨.or, [13, 15]⟩,
      ⟨.and, [12, 16]⟩,
      ⟨.and, [1, 13]⟩,
      ⟨.and, [2, 14]⟩,
      ⟨.and, [4, 18]⟩,
      ⟨.and, [5, 17]⟩,
      ⟨.or, [19, 20]⟩,
      ⟨.or, [21, 24]⟩,
      ⟨.or, [22, 25]⟩,
      ⟨.or, [23, 26]⟩], 27⟩
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj
    have small : j < 16 := hj
    interval_cases j <;> decide
