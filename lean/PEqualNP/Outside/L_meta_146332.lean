import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146332 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56311316230967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 11]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · intro x
    dsimp only
    rw [show List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] by simp [List.ofFn_succ]]
    rw [show PEqualNP.MetaComplexity.tableIndex x =
        (if x 0 = true then 1 else 0) + (if x 1 = true then 2 else 0) +
        (if x 2 = true then 4 else 0) + (if x 3 = true then 8 else 0) +
        (if x 4 = true then 16 else 0) + (if x 5 = true then 32 else 0) by
      simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]]
    generalize x 0 = b0; generalize x 1 = b1; generalize x 2 = b2
    generalize x 3 = b3; generalize x 4 = b4; generalize x 5 = b5
    revert b0 b1 b2 b3 b4 b5
    decide +kernel
