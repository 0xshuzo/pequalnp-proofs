import PEqualNP.Defs

private def witness69811 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩,⟨.not, [1]⟩,⟨.not, [2]⟩,⟨.and, [7,12]⟩,⟨.or, [6,13]⟩,⟨.and, [14,11]⟩,⟨.or, [5,15]⟩,⟨.and, [16,10]⟩], 17⟩

theorem PEqualNP.Outside.L_meta_69811 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572512 (5 * i.val + j.val)) C := by
  refine ⟨witness69811, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness69811]
  · intro j hj i hi
    change j < 8 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness69811] at hi <;> omega
