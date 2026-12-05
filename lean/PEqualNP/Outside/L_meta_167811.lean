import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167811 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (1152657617772809983 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
