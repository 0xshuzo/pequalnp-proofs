import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156123 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395256811716608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 1]⟩], 13⟩, ?_, ?_, ?_⟩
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
